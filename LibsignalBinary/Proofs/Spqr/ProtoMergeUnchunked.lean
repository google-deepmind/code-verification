/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep  -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch  -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine  -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5MergeUnchunked1Decomp
import GeneratedLean.VDec.SpqrV5MergeUnchunked2Decomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 Standalone `unchunked::*` `prost::encoding::message::merge` Proofs (`ProtoMergeUnchunked`)

ProofLib V5 (`MidProg` Tier 0 + `Arm64ProgLinked`) unified `.linear`/`.canon` `0-sorry`
`AbiCallOk` contracts (`depth = 98`, `maxStack = 2`, `deps.stackNeedU 1 5472`) for both standalone
`v1_state::unchunked::*` merge atoms:
- `mergeUnchunkedEkSentCt1ReceivedAtom` (`merge_unchunked_ek_sent_ct1_received_unified_atom_ok`)
- `mergeUnchunkedCt1SentAtom` (`merge_unchunked_ct1_sent_unified_atom_ok`)
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked

open AsmCore (leBytes64 leBytes16)
open AsmCore.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk MachineRegs emp ptsTo ptsToU64
  ptsToUninit Entails sepConj sepConj_assoc sepConj_comm emp_sepConj sepConj_emp
  bupd_intro bupd_mono bupd_frame_r ptsTo_append ptsTo_uninit_of_full ptsToUninit_split
  CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ObjLink (LinkPlacement CodeAtom)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig FnSpecAt)
open ProofLib.V4 (SymId CallConvId BlockId AllocaId VarId Op Val W V4Fn CallConv CallConvTable
  V4CallSpec envGetList wpOps wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg Arm64Loc Arm64AtomHints Arm64AtomCalleeDesc
  Arm64AbiLowerSoundTermNoTpidrWith arm64V4Arch aapcs64CallConv callConvToCallSig?
  FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidFn MidBlockCtx progArch wpProgCall wpBlockTerm_loop_gen)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  arm64NoTpidrWith_mono_stackNeed abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
  aapcs64GprVals wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr2)
open CryptoVerification.LibsignalSpqrV1 (V1State ProtoAuthenticator)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey
  mergeMessage mergeBytes skipField)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep mergeLoopBin mergeMessageBin
  protoPrefixStep_unchunked_ekSentCt1Received_mergeField
  protoPrefixStep_unchunked_ct1Sent_mergeField)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ProtoAuthenticatorOwn vecNoneNicheWord
  extProstDecodeErrorFromSym extProstDecodeErrorPushSym)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn
  prostDecodeVarintSpec prostSkipFieldSpec prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (UnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentPBOwn OptProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (decodeVarintAtom skipFieldAtom bytesMergeAtom
  mergeAuthenticatorAtom mergeUnchunkedEkSentCt1ReceivedAtom mergeUnchunkedCt1SentAtom
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono decodeVarint_suffix decodeKey_suffix drop_compose
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag
  decodeKey_ok_of_checks mergeBytes_suffix mergeMessage_suffix skipField_suffix)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all
  prostSubCursorOwn_forget_slice prostSubCursorOwn_finish_ok mergeMessage_of_bin_none
  subDecodeVarintSpec subSkipFieldSpec prostErrFromUninitSpec prostErrPushWrapSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (err_ptr_ne_zero cap_add_one_ne_zero
  wt_not_lt6 wt_lt6)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs
  merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (unchunkedEkSentCt1ReceivedCallOffs
  unchunkedCt1SentCallOffs)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon msgPhysNeedU
  msgSlotsNeedU LoopBudgetU loopBudgetU_init loopBudgetU_has_step_lin
  loopBudgetU_decode_varint_ok_or_lin loopU_exit_ok loopU_err_of_eof loopU_err_of_dk
  loopU_err_of_field loopU_step_not_canon loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn maybeZeroCapByteVec_of_words
  AuthFlexOwn authFlexOwn_false UcEkSentCt1RecvFlexOwn ucEkSentCt1RecvFlexOwn_to_own
  UcCt1SentFlexOwn ucCt1SentFlexOwn_to_own prostMessageMergeUnifiedSpec
  bytesCostP bytesCostS bytesMergeCanonPhys bytesMergeCanonSlots SpqrProtoCodecDepsU subBytesMergeUnifiedSpec subMessageMergeUnifiedSpec
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok
  sub_bytes_merge_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU
  bytes_step_budget_u bytes_step_ok_loopU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (authStepCanon ucEkSentCt1RecvStepCanon
  ucCt1SentStepCanon need_ge_varint_u loopBudgetU_varint_le entry_err_wt_is_linear
  entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear sub_len_bv_u
  stackNeedU_frame_le stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_sub_le)
open GeneratedLean.VDec.SpqrV5MergeUnchunked1Decomp (spqrMergeUnchunked1_cc
  spqrMergeUnchunked1_ccTable spqrMergeUnchunked1_hints spqrMergeUnchunked1_l2
  spqrMergeUnchunked1_lowerSoundWith)
open GeneratedLean.VDec.SpqrV5MergeUnchunked2Decomp (spqrMergeUnchunked2_cc
  spqrMergeUnchunked2_ccTable spqrMergeUnchunked2_hints spqrMergeUnchunked2_l2
  spqrMergeUnchunked2_lowerSoundWith)
open scoped LibsignalBinary.Proofs.Common.FastSep

/-! ## 1. Shared Pure & Separation-Logic Helpers -/

local instance : Trans Entails Entails Entails := ⟨Entails.trans⟩

private theorem sepConj_mono_left {P1 P2 Q : SepProp} (hp : P1 ⊢ P2) :
    (P1 ∗ Q) ⊢ (P2 ∗ Q) := AtomSep.sepConj_mono_left Q hp

private theorem sepConj_mono_right {P Q1 Q2 : SepProp} (hq : Q1 ⊢ Q2) :
    (P ∗ Q1) ⊢ (P ∗ Q2) := AtomSep.sepConj_mono_right P hq

private theorem sepPure_right {P : Prop} {R Q : SepProp} (hP : P) (h : R ⊢ Q) :
    R ⊢ (⌜P⌝ ∗ Q) := AtomSep.pure_sepConj_intro_left hP h

private theorem sepExists_left {α : Sort _} {Φ : α → SepProp} {Q : SepProp}
    (h : ∀ x, Φ x ⊢ Q) : (∃ₛ x, Φ x) ⊢ Q := AtomSep.sepExists_elim h

private theorem sepExists_right {α : Sort _} {Φ : α → SepProp} {P : SepProp} (x : α)
    (h : P ⊢ Φ x) : P ⊢ (∃ₛ y, Φ y) := h.trans (AtomSep.sepExists_intro Φ x)

private theorem pull_exists {α : Sort _} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (Φ x ∗ F) ⊢ Q) : ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem pull_pure {P : Prop} {R Q : SepProp} (h : P → R ⊢ Q) : (⌜P⌝ ∗ R) ⊢ Q :=
  AtomSep.pure_sepConj_elim_left h

private theorem pull_pure_l {P : Prop} {A F Q : SepProp}
    (h : P → (A ∗ F) ⊢ Q) : ((⌜P⌝ ∗ A) ∗ F) ⊢ Q := by
  rw [sepConj_assoc]; exact AtomSep.pure_sepConj_elim_left h

private theorem elim_bupd_l {A F Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ F) ⊢ Q) : ((|==> A) ∗ F) ⊢ Q :=
  ((bupd_frame_r A F).trans (bupd_mono h)).trans hE.elim_bupd

private theorem uc_close_ret48 {ab : AllocaId → BitVec 64} {P Q : SepProp}
    (hab : (ab 0).toNat + 48 ≤ 2 ^ 64) (h : P ⊢ Q) :
    (ptsToUninit (ab 0) 48 ∗ P) ⊢
      |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic [⟨48, 16⟩] ab ∗ Q) := by
  rw [ProofLib.Core.V5.midAllocaRes_singleton]
  change (ptsToUninit (ab 0) 48 ∗ P) ⊢
    |==> ((⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) ∗ Q)
  simp only [sepConj_emp]
  exact (bupd_intro _).trans (bupd_mono (AtomSep.sepConj_mono (sepPure_right hab Entails.rfl) h))

private theorem uc_open_alloca48 (ab : AllocaId → BitVec 64) :
    ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic [⟨48, 16⟩] ab ⊢
      ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 := by
  rw [ProofLib.Core.V5.midAllocaRes_singleton]
  change (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) ⊢ _
  simp only [sepConj_emp]; exact Entails.rfl

private theorem val_encodeLE_w64 (x : BitVec 64) :
    ProofLib.V4.Val.encodeLE .w64 (.int .w64 x) = leBytes64 x := rfl

private theorem val_encodeLE_w16 (x : BitVec 16) :
    ProofLib.V4.Val.encodeLE .w16 (.int .w16 x) = leBytes16 x := rfl

private theorem val_encodeLE_w8 (x : BitVec 8) :
    ProofLib.V4.Val.encodeLE .w8 (.int .w8 x) = [x] := rfl

private theorem errKind_tail_ok (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8))
    (ht : tailBs.length ≤ 40) :
    let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
    init.length ≤ 48 ∧ 8 ≤ init.length ∧
      ∃ k' < 11, init.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k') := by
  dsimp only
  have hlen : (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)).length = 8 :=
    ProofLib.Core.V5.leBytes64_len _
  refine ⟨by simp [hlen]; omega, by simp [hlen], k, hk, ?_⟩
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem wt_trunc_and (wtVal : BitVec 64) :
    (wtVal.truncate 32 &&& 0xff#32) = (wtVal.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show 255 % 2 ^ 32 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem wt_ne_ld {wt : WireType} {wtVal : BitVec 64}
    (hwt : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hne : (wtVal.truncate 32 &&& 0xff#32) ≠ 2#32) : wt ≠ .lengthDelimited := by
  intro heq; subst heq; apply hne; rw [wt_trunc_and, hwt]; decide

private theorem wt_eq_ld {wt : WireType} {wtVal : BitVec 64}
    (hwt : wtVal.truncate 8 = wt.toU32.truncate 8)
    (heq : (wtVal.truncate 32 &&& 0xff#32) = 2#32) : wt = .lengthDelimited := by
  rw [wt_trunc_and, hwt] at heq
  cases wt <;> first | rfl | (exfalso; revert heq; decide)

private theorem wt_eq_varint {wt : WireType} {kv : BitVec 64}
    (htr : wt.toU32.truncate 8 = (kv &&& 7#64).truncate 8)
    (h0 : (kv &&& 7#64) = 0#64) : wt = .varint := by
  rw [h0] at htr; cases wt <;> first | rfl | (exfalso; revert htr; decide)

private theorem wt_ne_varint {wt : WireType} {kv : BitVec 64}
    (htr : wt.toU32.truncate 8 = (kv &&& 7#64).truncate 8)
    (hne : (kv &&& 7#64) ≠ 0#64) : wt ≠ .varint := by
  intro heq; subst heq; apply hne; apply BitVec.eq_of_toNat_eq
  have hlt : (kv &&& 7#64).toNat < 8 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show 7 % 2 ^ 64 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h0 : (kv &&& 7#64).toNat % 256 = 0 := by
    have := congrArg BitVec.toNat htr.symm
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, WireType.toU32,
      BitVec.toNat_ofNat] at this; exact this
  simp only [BitVec.toNat_ofNat]; omega

private theorem tag_zext_trunc (tag : BitVec 32) :
    (tag.zeroExtend 64).truncate 32 = tag := ProofLib.Core.V5.trunc32_zext64 tag

private theorem leBytes16_insert_ld (b0 : BitVec 8) :
    leBytes16 (ProofLib.V4.bvInsertBits 8 8 (b0.zeroExtend 16) 2#16) = [b0, 2#8] := by
  revert b0; decide +kernel

private theorem ptsTo_merge_err (a w : BitVec 64) (tailBs : List (BitVec 8))
    (ht : tailBs.length ≤ 40) :
    (ptsTo a .full (leBytes64 w) ∗ ptsTo (a + 8#64) .full tailBs) ⊢
      ptsTo a .full (leBytes64 w ++ tailBs) := by
  have hlen : (leBytes64 w).length + tailBs.length ≤ 2 ^ 64 := by
    rw [ProofLib.Core.V5.leBytes64_len]; omega
  rw [ptsTo_append hlen]; simp only [ProofLib.Core.V5.leBytes64_len]; exact Entails.rfl

private theorem ptsTo_join_b8 (a : BitVec 64) (b0 b1 : BitVec 8) :
    (ptsTo (a + 8#64) .full [b0] ∗ ptsTo (a + 9#64) .full [b1]) ⊢
      ptsTo (a + 8#64) .full [b0, b1] := by
  rw [show ([b0, b1] : List (BitVec 8)) = [b0] ++ [b1] from rfl, ptsTo_append (by simp),
    List.length_singleton, show a + 8#64 + BitVec.ofNat 64 1 = a + 9#64 by bv_omega]
  exact Entails.rfl

private theorem uninit_48_split_8_2_38 (a : BitVec 64) :
    ptsToUninit a 48 ⊢ ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 2 ∗ ptsToUninit (a + 10#64) 38 := by
  rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_split a 8 40 (by omega),
    show (40 : Nat) = 2 + 38 from rfl, ptsToUninit_split (a + 8#64) 2 38 (by omega),
    show a + 8#64 + BitVec.ofNat 64 2 = a + 10#64 by bv_omega]; sep_perm

private theorem uninit_48_split_8_1_1_38 (a : BitVec 64) :
    ptsToUninit a 48 ⊢
      ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 1 ∗ ptsToUninit (a + 9#64) 1 ∗
        ptsToUninit (a + 10#64) 38 := by
  rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_split a 8 40 (by omega),
    show (40 : Nat) = 1 + 39 from rfl, ptsToUninit_split (a + 8#64) 1 39 (by omega),
    show a + 8#64 + BitVec.ofNat 64 1 = a + 9#64 by bv_omega,
    show (39 : Nat) = 1 + 38 from rfl, ptsToUninit_split (a + 9#64) 1 38 (by omega),
    show a + 9#64 + BitVec.ofNat 64 1 = a + 10#64 by bv_omega]; sep_perm

private theorem uninit_48_split_8_8_32 (a : BitVec 64) :
    ptsToUninit a 48 ⊢ ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 32 := by
  rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_split a 8 40 (by omega),
    show (40 : Nat) = 8 + 32 from rfl, ptsToUninit_split (a + 8#64) 8 32 (by omega),
    show a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 by bv_omega]; sep_perm

private theorem uninit_48_split_8_40 (a : BitVec 64) :
    ptsToUninit a 48 ⊢ ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 40 := by
  rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_split a 8 40 (by omega)]; exact Entails.rfl

private theorem ptsToU64_40_to_uninit48 (a w : BitVec 64) :
    (ptsToU64 a .full w ∗ ptsToUninit (a + 8#64) 40) ⊢ |==> ptsToUninit a 48 :=
  ((sepConj_mono_left (AtomSep.ptsToU64_to_uninit a w)).trans (bupd_frame_r _ _)).trans
    (bupd_mono (by rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_split a 8 40 (by omega)]; exact Entails.rfl))

private theorem ptsTo_nil_uninit40 (a : BitVec 64) :
    ptsToUninit (a + 8#64) 40 ⊢
      ptsTo (a + 8#64) .full [] ∗
        ptsToUninit (a + BitVec.ofNat 64 (8 + ([] : List (BitVec 8)).length))
          (40 - ([] : List (BitVec 8)).length) := by
  simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, AtomSep.ptsTo_nil, emp_sepConj]
  exact Entails.rfl

private theorem open_subCursor (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ⊢
      ⌜(cur.length ≤ bs.length ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          cur = bs.drop (bs.length - cur.length)) ∧
        (bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
          (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64)⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) := by
  simp only [ProstSubCursorOwn, ProstBufCursorOwn]
  exact pull_pure fun h1 => pull_pure fun h2 => sepPure_right ⟨h1, h2⟩ Entails.rfl

private theorem close_subCursor (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs cur : List (BitVec 8))
    (h1 : cur.length ≤ bs.length ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      cur = bs.drop (bs.length - cur.length))
    (h2 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur := by
  simp only [ProstSubCursorOwn, ProstBufCursorOwn]
  exact sepPure_right h1 (sepPure_right h2 Entails.rfl)

private theorem optAuth_none_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    OptProtoAuthenticatorOwn block p .full none ⊢
      ∃ₛ t1 t2 t3 t4 : List (BitVec 8),
        ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ t1.length = 8 ∧ t2.length = 16 ∧ t3.length = 8 ∧ t4.length = 8⌝ ∗
        ptsToU64 p .full vecNoneNicheWord ∗
        ptsTo (p + 8#64) .full t1 ∗ ptsTo (p + 16#64) .full t2 ∗
        ptsTo (p + 32#64) .full t3 ∗ ptsTo (p + 40#64) .full t4 := by
  simp only [OptProtoAuthenticatorOwn]
  refine sepExists_left fun tail => pull_pure fun ⟨hb, ht⟩ => ?_
  let t1 := tail.take 8; let r1 := tail.drop 8
  let t2 := r1.take 16; let r2 := r1.drop 16
  let t3 := r2.take 8; let t4 := r2.drop 8
  have ht1 : t1.length = 8 := by simp [t1, ht]
  have hr1 : r1.length = 32 := by simp [r1, ht]
  have ht2 : t2.length = 16 := by simp [t2, hr1]
  have hr2 : r2.length = 16 := by simp [r2, hr1]
  have ht3 : t3.length = 8 := by simp [t3, hr2]
  have ht4 : t4.length = 8 := by simp [t4, hr2]
  have hjoin : tail = t1 ++ t2 ++ t3 ++ t4 := by
    dsimp only [t1, t2, t3, t4, r1, r2]
    rw [List.append_assoc, List.append_assoc, List.take_append_drop, List.take_append_drop,
      List.take_append_drop]
  refine sepExists_right t1 (sepExists_right t2 (sepExists_right t3 (sepExists_right t4
    (sepPure_right ⟨hb, ht1, ht2, ht3, ht4⟩ (AtomSep.sepConj_mono Entails.rfl ?_)))))
  rw [hjoin, List.append_assoc, List.append_assoc,
    ptsTo_append (by simp [ht1, ht2, ht3, ht4]), ht1,
    show p + 8#64 + BitVec.ofNat 64 8 = p + 16#64 by bv_omega,
    ptsTo_append (by simp [ht2, ht3, ht4]), ht2,
    show p + 16#64 + BitVec.ofNat 64 16 = p + 32#64 by bv_omega,
    ptsTo_append (by simp [ht3, ht4]), ht3,
    show p + 32#64 + BitVec.ofNat 64 8 = p + 40#64 by bv_omega]
  exact Entails.rfl

private theorem auth_flex_default_of_stores (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hb : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
      ptsTo (p + 16#64) .full (AsmCore.leBytes128 0#128) ∗
      ptsTo (p + 32#64) .full (leBytes64 1#64) ∗ ptsTo (p + 40#64) .full (leBytes64 0#64)) ⊢
      AuthFlexOwn (true, true) block p default := by
  have h128 : AsmCore.leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide
  rw [h128, ptsTo_append (by simp), ProofLib.Core.V5.leBytes64_len,
    show p + 16#64 + BitVec.ofNat 64 8 = p + 24#64 by bv_omega]
  change _ ⊢ AuthFlexOwn (true, true) block p ⟨[], []⟩
  simp only [AuthFlexOwn]
  have hp1 : p.toNat + 24 ≤ 2 ^ 64 := by omega
  have hp2 : (p + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hv1 := maybeZeroCapByteVec_of_words true block p 1#64 hp1 (by decide)
  have hv2 := maybeZeroCapByteVec_of_words true block (p + 24#64) 1#64 hp2 (by decide)
  simp only [AtomSep.ptsToU64] at hv1 hv2
  rw [show p + 24#64 + 8#64 = p + 32#64 by bv_omega,
    show p + 24#64 + 16#64 = p + 40#64 by bv_omega] at hv2
  refine sepPure_right hb ((by sep_perm : _ ⊢ _).trans (AtomSep.sepConj_mono hv1 hv2))

private theorem optAuth_some_open_w0 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (a : ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block p .full (some a) ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ R) ⊢
          AuthFlexOwn (false, false) block p a)⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ R := by
  simp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
  apply pull_pure; intro h48
  refine (sepConj_mono_left (by simp only [SpqrByteVecOwn]; exact Entails.rfl)).trans ?_
  refine pull_exists fun cap => pull_exists fun bufPtr => ?_
  rw [sepConj_assoc]; refine pull_pure fun hvec => ?_
  refine sepExists_right cap (sepExists_right (ptsToU64 (p + 8#64) .full bufPtr ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full a.rootKey ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 a.rootKey.length) (cap - a.rootKey.length) ∗
      block bufPtr cap) ∗
    SpqrByteVecOwn block (p + 24#64) .full a.macKey) ?_)
  refine sepPure_right ⟨hvec.2.2.1, ?_⟩ (by sep_perm)
  rw [authFlexOwn_false]; simp only [ProtoAuthenticatorOwn]
  refine sepPure_right h48 ?_
  refine (by sep_perm : _ ⊢ (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (p + 8#64) .full bufPtr ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full a.rootKey ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 a.rootKey.length) (cap - a.rootKey.length) ∗
      block bufPtr cap)) ∗ SpqrByteVecOwn block (p + 24#64) .full a.macKey).trans ?_
  refine sepConj_mono_left ?_
  simp only [SpqrByteVecOwn]
  exact sepExists_right cap (sepExists_right bufPtr (sepPure_right hvec Entails.rfl))

/-! ## 2. Shared External V4 Call Specs & Polymorphic Linking -/

private def dvV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (pa sa vp vs : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 2
    (fun xs => ⌜xs = [bufPtrPtr] ∧ vp ≤ pa ∧ vs ≤ sa⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
    (fun _ rs => match rs with
      | [r0, r1] => match decodeVarint cur with
        | .ok (v, cur') => ⌜r0 = 0#64 ∧ r1 = v⌝ ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur' ∗ ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ => ∃ₛ pa' sa', ⌜r0 = 1#64 ∧ pa - vp ≤ pa' ∧ sa - vs ≤ sa'⌝ ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r1 0 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def errFromV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (maxStack pa sa : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs => ⌜xs = [kindPtr] ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧
      initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      (∃ k < 11, initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧
      prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
      ptsTo kindPtr .full initBytes ∗
      ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa)
    (fun _ rs => match rs with
      | [r0] => ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block r0 maxStack ∗
          heap (pa - prostErrStepPhys) (sa - prostErrStepSlots)
      | _ => ⌜False⌝)

private def skipV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt_f : WireType) (tag : BitVec 32) (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs rest : List (BitVec 8)) (pa sa sp ss : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 4 1
    (fun xs => match xs with
      | [x0, x1, x2, x3] => ⌜x0.truncate 8 = wt_f.toU32.truncate 8 ∧ x1.truncate 32 = tag ∧
          x2 = bufPtrPtr ∧ x3.truncate 32 = 97#32 ∧ sp ≤ pa ∧ ss ≤ sa⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => match skipField wt_f tag rest 97 with
        | .ok cur' => ⌜r0 = 0#64⌝ ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur' ∗ ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ => ∃ₛ pa' sa', ⌜pa - sp ≤ pa' ∧ sa - ss ≤ sa'⌝ ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 0 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def bytesV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (fresh : Bool) (wt_f : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs rest : List (BitVec 8)) (pa sa bp bss : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs => match xs with
      | [x0, x1, x2] => ⌜x0.truncate 8 = wt_f.toU32.truncate 8 ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧
          rest.length < 2 ^ 62 ∧ bp ≤ pa ∧ bss ≤ sa⌝ ∗
          MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => match mergeBytes wt_f rest with
        | .ok (newBs, cur') => ∃ₛ pa' sa', ⌜r0 = 0#64 ∧ pa - bp ≤ pa' ∧ sa - bss ≤ sa'⌝ ∗
            SpqrByteVecOwn block vecPtr .full newBs ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa'
        | .error _ => ∃ₛ pa' sa', ⌜pa - bp ≤ pa' ∧ sa - bss ≤ sa'⌝ ∗
            SpqrByteVecOwn block vecPtr .full oldBs ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 0 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def authV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (frAuth : Bool × Bool) (wt_f : WireType) (authPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (auth0 : ProtoAuthenticator) (bs rest : List (BitVec 8))
    (pa sa ap as_ : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs => match xs with
      | [x0, x1, x2] => ⌜x0.truncate 8 = wt_f.toU32.truncate 8 ∧ x1 = authPtr ∧ x2 = bufPtrPtr ∧
          rest.length < 2 ^ 62 ∧ ap ≤ pa ∧ as_ ≤ sa⌝ ∗
          AuthFlexOwn frAuth block authPtr auth0 ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => match mergeMessage ProtoAuthenticator.mergeField wt_f auth0 rest 97 with
        | .ok (a', cur') => ∃ₛ pa' sa', ⌜r0 = 0#64 ∧ pa - ap ≤ pa' ∧ sa - as_ ≤ sa'⌝ ∗
            ProtoAuthenticatorOwn block authPtr .full a' ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa'
        | .error _ => ∃ₛ aErr pa' sa', ⌜pa - ap ≤ pa' ∧ sa - as_ ≤ sa'⌝ ∗
            ProtoAuthenticatorOwn block authPtr .full aErr ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 1 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def errPushV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 5 0
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4] => ⌜x0 = selfPtr ∧ x1 = entry.msgPtr ∧ x2 = entry.msgLen ∧
          x3 = entry.fieldPtr ∧ x4 = entry.fieldLen ∧ k ≤ 5 ∧
          prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => ∃ₛ pa' sa', ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
      ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa')

private structure UcCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (ext : Arm64EnvCtx) (symAuth symBytes symPush : SymId)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : Prop where
  dv : ∀ cur pa sa, cur.length ≤ deps.maxWireLen →
    (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) →
    ext.calls 0 1 (dvV4Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa
      deps.varintPhys deps.varintSlots)
  errFrom : ∀ kindPtr initBytes maxStack pa sa, mode = .linear →
    ext.calls 1 2 (errFromV4Spec heap block kindPtr initBytes maxStack pa sa)
  skip : ∀ wt_f tag rest pa sa, mode = .linear → rest.length ≤ deps.maxWireLen →
    ext.calls 4 4 (skipV4Spec heap block wt_f tag bufPtrPtr slicePtr dataPtr dq bs rest pa sa
      deps.skipPhys deps.skipSlots)
  bytes : ∀ fresh wt_f vecPtr oldBs rest pa sa, rest.length ≤ deps.maxWireLen →
    (mode = .canon → fresh = true ∧ ∃ nb cur', mergeBytes wt_f rest = .ok (nb, cur')) →
    ext.calls symBytes 3 (bytesV4Spec heap block fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq
      oldBs bs rest pa sa (bytesCostP mode deps.bytesPhys wt_f rest)
      (bytesCostS mode deps.bytesSlots wt_f rest))
  auth : ∀ frAuth wt_f authPtr auth0 rest pa sa, rest.length ≤ deps.maxWireLen →
    (mode = .canon → (mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_f
      frAuth auth0 rest 97).isSome = true) →
    ext.calls symAuth 3 (authV4Spec heap block frAuth wt_f authPtr bufPtrPtr slicePtr dataPtr dq
      auth0 bs rest pa sa
      (msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys
        1 wt_f frAuth auth0 rest 97)
      (msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots
        1 wt_f frAuth auth0 rest 97))
  errPush : ∀ selfPtr boxPtr entry k pa sa, mode = .linear →
    ext.calls symPush 5 (errPushV4Spec heap block selfPtr boxPtr entry k pa sa)

private def ucProg (selfSym : SymId) (fn : V4Fn) : MidProg :=
  MidProg.add MidProg.empty selfSym { fn := fn, cc := 0, abPred := fun _ => True }

private def ucSymAddr (pl : LinkPlacement) (hints : Arm64AtomHints)
    (symAuth symBytes symPush selfSym : SymId) (selfAtom : CodeAtom) (s : SymId) : BitVec 64 :=
  if s = 0 then pl.atomAddr decodeVarintAtom.id
  else if s = 1 then pl.symAddr extProstDecodeErrorFromSym
  else if s = symAuth then pl.atomAddr mergeAuthenticatorAtom.id
  else if s = symBytes then pl.atomAddr bytesMergeAtom.id
  else if s = 4 then pl.atomAddr skipFieldAtom.id
  else if s = symPush then pl.symAddr extProstDecodeErrorPushSym
  else if s = selfSym then pl.atomAddr selfAtom.id
  else match hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64

private def ucStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (symAuth symBytes symPush selfSym : SymId) (s : SymId) : Nat :=
  if s = 0 then deps.varintStack
  else if s = 1 then if mode = .linear then 32 + deps.allocStack else 0
  else if s = symAuth then deps.stackNeedU 0 5360
  else if s = symBytes then deps.bytesStack
  else if s = 4 then if mode = .linear then deps.skipStack else 0
  else if s = symPush then if mode = .linear then 176 + Nat.max deps.allocStack deps.reallocStack else 0
  else if s = selfSym then deps.stackNeedU 1 5472
  else 0

private def ucExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints)
    (symAuth symBytes symPush selfSym : SymId) (selfAtom : CodeAtom)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    Arm64EnvCtx where
  symAddr := ucSymAddr pl hints symAuth symBytes symPush selfSym selfAtom
  callConvs := ccTable
  calls s cc sp :=
    (s = 0 ∧ cc = 1 ∧ ∃ cur pa sa, cur.length ≤ deps.maxWireLen ∧
      (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) ∧
      sp = dvV4Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa
        deps.varintPhys deps.varintSlots) ∨
    (s = 1 ∧ cc = 2 ∧ mode = .linear ∧ ∃ kindPtr initBytes maxStack pa sa,
      sp = errFromV4Spec heap block kindPtr initBytes maxStack pa sa) ∨
    (s = symAuth ∧ cc = 3 ∧ ∃ frAuth wt_f authPtr auth0 rest pa sa,
      rest.length ≤ deps.maxWireLen ∧
      (mode = .canon → (mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_f
        frAuth auth0 rest 97).isSome = true) ∧
      sp = authV4Spec heap block frAuth wt_f authPtr bufPtrPtr slicePtr dataPtr dq
        auth0 bs rest pa sa
        (msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys
          1 wt_f frAuth auth0 rest 97)
        (msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots
          1 wt_f frAuth auth0 rest 97)) ∨
    (s = symBytes ∧ cc = 3 ∧ ∃ fresh wt_f vecPtr oldBs rest pa sa,
      rest.length ≤ deps.maxWireLen ∧
      (mode = .canon → fresh = true ∧ ∃ nb cur', mergeBytes wt_f rest = .ok (nb, cur')) ∧
      sp = bytesV4Spec heap block fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq
        oldBs bs rest pa sa (bytesCostP mode deps.bytesPhys wt_f rest)
        (bytesCostS mode deps.bytesSlots wt_f rest)) ∨
    (s = 4 ∧ cc = 4 ∧ mode = .linear ∧ ∃ wt_f tag rest pa sa,
      rest.length ≤ deps.maxWireLen ∧
      sp = skipV4Spec heap block wt_f tag bufPtrPtr slicePtr dataPtr dq bs rest pa sa
        deps.skipPhys deps.skipSlots) ∨
    (s = symPush ∧ cc = 5 ∧ mode = .linear ∧ ∃ selfPtr boxPtr entry k pa sa,
      sp = errPushV4Spec heap block selfPtr boxPtr entry k pa sa)
  callsInd _ _ _ := False

private theorem uc_calls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints)
    (symAuth symBytes symPush selfSym : SymId) (selfAtom : CodeAtom)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    UcCalls deps (ucExt deps ccTable hints symAuth symBytes symPush selfSym selfAtom
      bufPtrPtr slicePtr dataPtr dq bs) symAuth symBytes symPush
      bufPtrPtr slicePtr dataPtr dq bs where
  dv cur pa sa h1 h2 := Or.inl ⟨rfl, rfl, cur, pa, sa, h1, h2, rfl⟩
  errFrom kindPtr initBytes maxStack pa sa hlin :=
    Or.inr <| Or.inl ⟨rfl, rfl, hlin, kindPtr, initBytes, maxStack, pa, sa, rfl⟩
  auth frAuth wt_f authPtr auth0 rest pa sa h1 h2 :=
    Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, frAuth, wt_f, authPtr, auth0, rest, pa, sa, h1, h2, rfl⟩
  bytes fresh wt_f vecPtr oldBs rest pa sa h1 h2 :=
    Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨rfl, rfl, fresh, wt_f, vecPtr, oldBs, rest, pa, sa, h1, h2, rfl⟩
  skip wt_f tag rest pa sa hlin h1 :=
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, hlin, wt_f, tag, rest, pa, sa, h1, rfl⟩
  errPush selfPtr boxPtr entry k pa sa hlin :=
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨rfl, rfl, hlin, selfPtr, boxPtr, entry, k, pa, sa, rfl⟩

private abbrev UcSymsDisj (symAuth symBytes symPush selfSym : SymId) : Prop :=
  symAuth ≠ 0 ∧ symAuth ≠ 1 ∧ symAuth ≠ 4 ∧
  symBytes ≠ 0 ∧ symBytes ≠ 1 ∧ symBytes ≠ 4 ∧ symBytes ≠ symAuth ∧
  symPush ≠ 0 ∧ symPush ≠ 1 ∧ symPush ≠ 4 ∧ symPush ≠ symAuth ∧ symPush ≠ symBytes ∧
  selfSym ≠ 0 ∧ selfSym ≠ 1 ∧ selfSym ≠ 4 ∧ selfSym ≠ symAuth ∧ selfSym ≠ symBytes ∧
  selfSym ≠ symPush

private abbrev UcCcTableOk (ccTable : CallConvTable Arm64Loc) : Prop :=
  ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0) ∧
  ccTable.lookup 1 = some (aapcs64CallConv 1 2 0 0) ∧
  ccTable.lookup 2 = some (aapcs64CallConv 1 1 0 0) ∧
  ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0) ∧
  ccTable.lookup 4 = some (aapcs64CallConv 4 1 0 0) ∧
  ccTable.lookup 5 = some (aapcs64CallConv 5 0 0 0)

private theorem uc_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints)
    (symAuth symBytes symPush selfSym : SymId) (selfAtom : CodeAtom)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hCc : UcCcTableOk ccTable) (hDisj : UcSymsDisj symAuth symBytes symPush selfSym)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    Arm64ExtSound onExit ctx
      (ucExt deps ccTable hints symAuth symBytes symPush selfSym selfAtom
        bufPtrPtr slicePtr dataPtr dq bs)
      (ucStackOf deps symAuth symBytes symPush selfSym) .sysv := by
  rcases hCc with ⟨_, hCc1, hCc2, hCc3, hCc4, hCc5⟩
  rcases hDisj with ⟨ha0, ha1, ha4, hb0, hb1, hb4, hba, hp0, hp1, hp4, hpa, hpb, _⟩
  intro s cId c sig sp hCall hLk hSig
  rcases hCall with
    ⟨rfl, rfl, cur, pa, sa, hcur, hok, rfl⟩ |
    ⟨rfl, rfl, hlin, kindPtr, initBytes, maxStack, pa, sa, rfl⟩ |
    ⟨rfl, rfl, frAuth, wt_f, authPtr, auth0, rest, pa, sa, hrest, hcan, rfl⟩ |
    ⟨rfl, rfl, fresh, wt_f, vecPtr, oldBs, rest, pa, sa, hrest, hcan, rfl⟩ |
    ⟨rfl, rfl, hlin, wt_f, tag, rest, pa, sa, hrest, rfl⟩ |
    ⟨rfl, rfl, hlin, selfPtr, boxPtr, entry, k, pa, sa, rfl⟩
  · have hc := Option.some.inj (hLk.symm.trans hCc1); subst hc
    have hsig : sig = CallSig.c 1 2 deps.varintStack := by
      simp only [ucStackOf, ↓reduceIte] at hSig; exact Option.some.inj hSig.symm
    subst hsig
    simp only [ucExt, ucSymAddr, ↓reduceIte]
    exact fnSpecAt_of_abiCallOk_gpr (le_refl _)
      (fun _ => by simp only [subDecodeVarintSpec, aapcs64GprVals, List.cons.injEq, and_true]; exact Entails.rfl)
      (fun _ _ => by simp only [subDecodeVarintSpec, aapcs64GprVals]; cases decodeVarint cur <;> exact Entails.rfl)
      (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur pa sa hcur hok)
  · have hc := Option.some.inj (hLk.symm.trans hCc2); subst hc
    have hsig : sig = CallSig.c 1 1 (32 + deps.allocStack) := by
      simp only [ucStackOf, hlin, ↓reduceIte, show (1 : SymId) ≠ 0 by decide] at hSig
      exact Option.some.inj hSig.symm
    subst hsig
    simp only [ucExt, ucSymAddr, show (1 : SymId) ≠ 0 by decide, ↓reduceIte]
    exact fnSpecAt_of_abiCallOk_gpr (le_refl _)
      (fun _ => by simp only [prostErrFromUninitSpec, aapcs64GprVals, List.cons.injEq, and_true]; exact Entails.rfl)
      (fun _ _ => by simp only [prostErrFromUninitSpec, aapcs64GprVals]; exact Entails.rfl)
      (err_from_uninit_u_ok deps hlin kindPtr initBytes maxStack pa sa)
  · have hc := Option.some.inj (hLk.symm.trans hCc3); subst hc
    have hsig : sig = CallSig.c 3 1 (deps.stackNeedU 0 5360) := by
      simp only [ucStackOf, ha0, ha1, ↓reduceIte] at hSig; exact Option.some.inj hSig.symm
    subst hsig
    simp only [ucExt, ucSymAddr, ha0, ha1, ↓reduceIte]
    exact fnSpecAt_of_abiCallOk_gpr (le_refl _)
      (fun _ => by
        simp only [subMessageMergeUnifiedSpec, aapcs64GprVals]
        exact pull_pure fun ⟨h1, h2, h3, h4, h5, h6⟩ => sepPure_right ⟨h1, h2, h3, by decide, h4, h5, h6⟩ Entails.rfl)
      (fun _ _ => by
        simp only [subMessageMergeUnifiedSpec, aapcs64GprVals]
        cases mergeMessage ProtoAuthenticator.mergeField wt_f auth0 rest 97 <;> exact Entails.rfl)
      (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps authPtr bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq frAuth auth0 rest pa sa wt_f
        hrest hcan hcode_auth h_ro_cst8_48 hven_auth))
  · have hc := Option.some.inj (hLk.symm.trans hCc3); subst hc
    have hsig : sig = CallSig.c 3 1 deps.bytesStack := by
      simp only [ucStackOf, hb0, hb1, hba, ↓reduceIte] at hSig; exact Option.some.inj hSig.symm
    subst hsig
    simp only [ucExt, ucSymAddr, hb0, hb1, hba, ↓reduceIte]
    exact fnSpecAt_of_abiCallOk_gpr (le_refl _)
      (fun _ => by simp only [subBytesMergeUnifiedSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by simp only [subBytesMergeUnifiedSpec, aapcs64GprVals]; cases mergeBytes wt_f rest <;> exact Entails.rfl)
      (sub_bytes_merge_u_ok deps fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest pa sa hrest hcan)
  · have hc := Option.some.inj (hLk.symm.trans hCc4); subst hc
    have hsig : sig = CallSig.c 4 1 deps.skipStack := by
      simp only [ucStackOf, hlin, ha4.symm, hb4.symm, show (4 : SymId) ≠ 0 by decide,
        show (4 : SymId) ≠ 1 by decide, ↓reduceIte] at hSig
      exact Option.some.inj hSig.symm
    subst hsig
    simp only [ucExt, ucSymAddr, ha4.symm, hb4.symm, show (4 : SymId) ≠ 0 by decide,
      show (4 : SymId) ≠ 1 by decide, ↓reduceIte]
    exact fnSpecAt_of_abiCallOk_gpr (le_refl _)
      (fun _ => by
        simp only [subSkipFieldSpec, aapcs64GprVals]
        exact pull_pure fun ⟨h1, h2, h3, h4, h5, h6⟩ => sepPure_right ⟨h1, h2, h3, h4, by omega, h5, h6⟩ Entails.rfl)
      (fun _ _ => by simp only [subSkipFieldSpec, aapcs64GprVals]; cases skipField wt_f tag rest 97 <;> exact Entails.rfl)
      (sub_skip_field_u_ok deps hlin wt_f tag 97 bufPtrPtr slicePtr dataPtr dq bs rest pa sa hrest)
  · have hc := Option.some.inj (hLk.symm.trans hCc5); subst hc
    have hsig : sig = CallSig.c 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) := by
      simp only [ucStackOf, hlin, hp0, hp1, hp4, hpa, hpb, ↓reduceIte] at hSig
      exact Option.some.inj hSig.symm
    subst hsig
    simp only [ucExt, ucSymAddr, hp0, hp1, hp4, hpa, hpb, ↓reduceIte]
    exact fnSpecAt_of_abiCallOk_gpr (le_refl _)
      (fun _ => by simp only [prostErrPushWrapSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by simp only [prostErrPushWrapSpec]; exact Entails.rfl)
      (err_push_wrap_u_ok deps hlin selfPtr boxPtr entry k pa sa)

private theorem uc_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (symAuth symBytes symPush selfSym : SymId) (selfAtom : CodeAtom) (callOffs : List Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hCc : UcCcTableOk ccTable) (hDisj : UcSymsDisj symAuth symBytes symPush selfSym)
    (hFrame112 : hints.frameSize = 112)
    (hRelocs : ∀ r ∈ selfAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ callOffs)
    (hCallees : ∀ d ∈ hints.callees,
      (d.sym = 0 ∧ d.target = .atom decodeVarintAtom.id 0 ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 1 ∧ d.target = .sym extProstDecodeErrorFromSym false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = symAuth ∧ d.target = .atom mergeAuthenticatorAtom.id 0 ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = symBytes ∧ d.target = .atom bytesMergeAtom.id 0 ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 4 ∧ d.target = .atom skipFieldAtom.id 0 ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = symPush ∧ d.target = .sym extProstDecodeErrorPushSym false ∧ d.addend = 0 ∧ d.flavor = .sysv))
    (hSyms : ∀ d ∈ hints.syms, d.sym ≠ 0 ∧ d.sym ≠ 1 ∧ d.sym ≠ symAuth ∧ d.sym ≠ symBytes ∧
      d.sym ≠ 4 ∧ d.sym ≠ symPush ∧ d.sym ≠ selfSym ∧
      hints.syms.find? (fun x => x.sym == d.sym) = some d)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl selfAtom.id callOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs)
    (hLower : ∀ (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat),
      ctx ⊢ AtomVeneersLoaded selfAtom pl →
      (∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack) →
      (∀ desc calleeCc sig spec, desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) →
      (∀ desc ∈ hints.syms, envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr selfAtom.id) ctx envCtx
        (aapcs64CallConv 3 1 0 0) (hints.frameSize + maxCalleeStack) .sysv
        (FrameChunksAbLayout hints.frameSize hints.chunks) fn) :
    Arm64ProgLinked onExit ctx (ucProg selfSym fn)
      (ucExt deps ccTable hints symAuth symBytes symPush selfSym selfAtom
        bufPtrPtr slicePtr dataPtr dq bs)
      (ucStackOf deps symAuth symBytes symPush selfSym) .sysv := by
  have hExt := uc_extSound deps ccTable hints symAuth symBytes symPush selfSym selfAtom
    bufPtrPtr slicePtr dataPtr dq bs hCc hDisj hcode_auth h_ro_cst8_48 hven_auth
  rcases hDisj with ⟨ha0, ha1, ha4, hb0, hb1, hb4, hba, hp0, hp1, hp4, hpa, hpb,
    hs0, hs1, hs4, hsa, hsb, hsp⟩
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := aapcs64CallConv 3 1 0 0) hCc.1 ?_
  intro envCtx hSym _ _ hCalls
  have hVenCtx : ctx ⊢ AtomVeneersLoaded selfAtom pl :=
    ((by sep_perm : ctx ⊢ emp ∗ ctx).trans (AtomSep.sepConj_elim_left _ _)).trans
      (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => veneerAt_of_all hven (hRelocs r hr hk))
  have hFrameLe : 112 ≤ deps.stackNeedU 1 5472 :=
    stackNeedU_frame_le deps 1 5472 112 (by omega) (by omega)
  have hStackLe : ∀ d ∈ hints.callees,
      ucStackOf deps symAuth symBytes symPush selfSym d.sym ≤ deps.stackNeedU 1 5472 - 112 := by
    intro d hd
    have hbc := deps.baseCalleeStack_bounds
    have hvar := stackNeedU_varint_le deps 1 5472 112 (by omega) (by omega)
    have hbyt := stackNeedU_bytes_le deps 1 5472 112 (by omega) (by omega)
    have hsub := stackNeedU_sub_le deps 0 1 5360 5472 112 (by omega) (by omega) (by omega)
    rcases hCallees d hd with
      ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · simp only [ucStackOf, ↓reduceIte]; exact hvar
    · simp only [ucStackOf, show (1 : SymId) ≠ 0 by decide, ↓reduceIte]
      split_ifs with hlin
      · subst hlin; simp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      · omega
    · simp only [ucStackOf, ha0, ha1, ↓reduceIte]; exact hsub
    · simp only [ucStackOf, hb0, hb1, hba, ↓reduceIte]; exact hbyt
    · simp only [ucStackOf, ha4.symm, hb4.symm, show (4 : SymId) ≠ 0 by decide,
        show (4 : SymId) ≠ 1 by decide, ↓reduceIte]
      split_ifs with hlin
      · subst hlin; simp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      · omega
    · simp only [ucStackOf, hp0, hp1, hp4, hpa, hpb, ↓reduceIte]
      split_ifs with hlin
      · subst hlin; simp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      · omega
  have hL := hLower envCtx (deps.stackNeedU 1 5472 - 112)
    (fun d => ucStackOf deps symAuth symBytes symPush selfSym d.sym) hVenCtx hStackLe
    (fun desc calleeCc sig spec hmem hcc hsig hc => by
      have hTgt : pl.resolveTarget desc.target desc.addend =
          ucSymAddr pl hints symAuth symBytes symPush selfSym selfAtom desc.sym ∧
          pl.isUndefWeakTarget desc.target = false ∧ desc.flavor = .sysv := by
        rcases hCallees desc hmem with
          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · rw [h1, h2, h3, h4]; exact ⟨by simp [ucSymAddr], rfl, rfl⟩
        · rw [h1, h2, h3, h4]; exact ⟨by simp [ucSymAddr], rfl, rfl⟩
        · rw [h1, h2, h3, h4]; exact ⟨by simp [ucSymAddr, ha0, ha1], rfl, rfl⟩
        · rw [h1, h2, h3, h4]; exact ⟨by simp [ucSymAddr, hb0, hb1, hba], rfl, rfl⟩
        · rw [h1, h2, h3, h4]; exact ⟨by simp [ucSymAddr, ha4.symm, hb4.symm], rfl, rfl⟩
        · rw [h1, h2, h3, h4]; exact ⟨by simp [ucSymAddr, hp0, hp1, hp4, hpa, hpb], rfl, rfl⟩
      rw [hTgt.1, hTgt.2.1]; rw [hTgt.2.2] at hsig
      exact ⟨rfl, hCalls desc.sym desc.ccId calleeCc sig spec hcc hsig hc⟩)
    (fun desc hmem => by
      rw [hSym]; dsimp only [ucExt, ucSymAddr]
      rcases hSyms desc hmem with ⟨h0, h1, ha, hb, h4, hp, hs, hfind⟩
      simp only [h0, h1, ha, hb, h4, hp, hs, ↓reduceIte, hfind])
  have hWith := ProofLib.Arm64.V5.arm64NoTpidr_to_with hL.forget
  have hEq : hints.frameSize + (deps.stackNeedU 1 5472 - 112) =
      ucStackOf deps symAuth symBytes symPush selfSym selfSym := by
    simp only [hFrame112, ucStackOf, hs0, hs1, hs4, hsa, hsb, hsp, ↓reduceIte]; omega
  have hSelfAddr : pl.atomAddr selfAtom.id =
      (ucExt deps ccTable hints symAuth symBytes symPush selfSym selfAtom
        bufPtrPtr slicePtr dataPtr dq bs).symAddr selfSym := by
    simp only [ucExt, ucSymAddr, hs0, hs1, hs4, hsa, hsb, hsp, ↓reduceIte]
  rw [hSelfAddr] at hWith
  exact arm64NoTpidrWith_mono_stackNeed (le_of_eq hEq) hWith

/-! ## 3. Polymorphic `UcMeta` & Shared V5 Call/Return/Top Combinators -/

private structure UcMeta (M F : Type) where
  flexOwn : F → (BitVec 64 → Nat → SepProp) → BitVec 64 → M → SepProp
  pbOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp
  toOwn : ∀ f block p m, flexOwn f block p m ⊢ pbOwn block p .full m
  mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))
  sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)
  hmf : ∀ m tag wt depth, ProtoPrefixStep (fun bs => mf m tag wt bs depth)

section UcShared

variable {M F : Type} (U : UcMeta M F)
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (fr0 : F) (msg : M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private abbrev ucPhysNeed (wt : WireType) : Nat :=
  msgPhysNeedU mode U.mf U.sc deps.stepPhys deps.errPhys 2 wt fr0 msg bs 98

private abbrev ucSlotsNeed (wt : WireType) : Nat :=
  msgSlotsNeedU mode U.mf U.sc deps.stepSlots deps.errSlots 2 wt fr0 msg bs 98

private def ucRetPost (wt : WireType) : List Val → SepProp
  | [.int .w64 r0] =>
    match mergeMessage U.mf wt msg bs 98 with
    | .ok (m', bs') =>
      ∃ₛ pa sa, ⌜r0 = 0#64 ∧ physAvail - ucPhysNeed U deps fr0 msg bs wt ≤ pa ∧
        slotsAvail - ucSlotsNeed U deps fr0 msg bs wt ≤ sa⌝ ∗
        U.pbOwn block msgPtr .full m' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap pa sa
    | .error _ =>
      ∃ₛ mErr pa sa, ⌜physAvail - ucPhysNeed U deps fr0 msg bs wt ≤ pa ∧
        slotsAvail - ucSlotsNeed U deps fr0 msg bs wt ≤ sa⌝ ∗
        U.pbOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 2 ∗ heap pa sa
  | _ => ⌜False⌝

private abbrev ucCtx (fn : V4Fn) (ab : AllocaId → BitVec 64) (wt : WireType) :
    MidBlockCtx arm64V4Arch .erased where
  prog := prog
  ext := ext
  cfg := cfg
  onExit := fun o _ => onExit o
  fn := fn
  ab := ab
  post := fun rets => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
    ucRetPost U deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rets)

private theorem uc_ret_ok (fn : V4Fn) (hall : fn.allocas = [⟨48, 16⟩])
    (ab : AllocaId → BitVec 64) (wt : WireType)
    (mOk : M) (rem : List (BitVec 8)) (pa sa : Nat) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage U.mf wt msg bs 98 = .ok (mOk, rem))
    (hpa : physAvail - ucPhysNeed U deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - ucSlotsNeed U deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ U.pbOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
      (ucCtx U deps prog ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
        physAvail slotsAvail fn ab wt).post [.int .w64 0#64] := by
  dsimp only [ucCtx, ucRetPost]; rw [hall, hmm]
  exact uc_close_ret48 hab0 (sepExists_right pa (sepExists_right sa
    (sepPure_right ⟨rfl, hpa, hsa⟩ (by sep_perm))))

private theorem uc_ret_err (fn : V4Fn) (hall : fn.allocas = [⟨48, 16⟩])
    (ab : AllocaId → BitVec 64) (wt : WireType)
    (mErr : M) (boxPtr : BitVec 64) (k pa sa : Nat) (e : DecodeErr) (hk : k ≤ 2)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage U.mf wt msg bs 98 = .error e)
    (hpa : physAvail - ucPhysNeed U deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - ucSlotsNeed U deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ U.pbOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
      (ucCtx U deps prog ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
        physAvail slotsAvail fn ab wt).post [.int .w64 boxPtr] := by
  dsimp only [ucCtx, ucRetPost]; rw [hall, hmm]
  refine uc_close_ret48 hab0 (sepExists_right mErr (sepExists_right pa (sepExists_right sa
    (sepPure_right ⟨hpa, hsa⟩ ?_))))
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (prostDecodeErrOwn_mono block boxPtr hk)))))

private theorem uc_err6_call {symAuth symBytes symPush : SymId}
    (hCalls : UcCalls deps ext symAuth symBytes symPush bufPtrPtr slicePtr dataPtr dq bs)
    (hNone : prog.fns 1 = none) (ab : AllocaId → BitVec 64) (hlin : mode = .linear)
    (mErr : M) (cur : List (BitVec 8)) (k : Nat) (hk : k < 11)
    (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) (pa sa : Nat)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    {argVars : List VarId} {restOps : List Op} {env : List Val} {kCont : List Val → SepProp}
    (hArgs : envGetList env argVars = [.int .w64 (ab 0)])
    (hCont : ∀ boxPtr : BitVec 64,
      (ptsToUninit (ab 0) 48 ∗ U.pbOwn block msgPtr .full mErr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 2 ∗ heap (pa - prostErrStepPhys) (sa - prostErrStepSlots)) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) restOps (.int .w64 boxPtr :: env) kCont) :
    (ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      U.pbOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
      (fun o _ => onExit o) (.call 1 2 argVars :: restOps) env kCont := by
  have heP := deps.errPhys_bounds.1; have heS := deps.errSlots_bounds.1
  have hkt := errKind_tail_ok k hk tailBs ht
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hinitLen : init.length = 8 + tailBs.length := by simp [init]
  refine wpProgOps_call_ext_gpr1 (hNone := hNone)
    (hExt := hCalls.errFrom (ab 0) init 2 pa sa hlin) (xs := [ab 0])
    (hArgs := hArgs) (hLen := rfl)
    (F := U.pbOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs) ?_ ?_
  · refine (by rw [hinitLen, show 48 - (8 + tailBs.length) = 40 - tailBs.length by omega]; sep_perm :
      _ ⊢ ((ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
        ptsTo (ab 0 + 8#64) .full tailBs) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 init.length) (48 - init.length) ∗ heap pa sa) ∗
        (U.pbOwn block msgPtr .full mErr ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs)).trans ?_
    refine sepConj_mono_left ((sepConj_mono_left (ptsTo_merge_err _ _ _ ht)).trans
      (sepPure_right ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ Entails.rfl))
  · intro boxPtr; dsimp only
    exact (by sep_perm : _ ⊢ _).trans (hCont boxPtr)

private theorem uc_push_call {symAuth symBytes symPush : SymId}
    (hCalls : UcCalls deps ext symAuth symBytes symPush bufPtrPtr slicePtr dataPtr dq bs)
    (hNone : prog.fns symPush = none) (ab : AllocaId → BitVec 64) (hlin : mode = .linear)
    (mErr : M) (boxPtr mStr mLen fStr fLen : BitVec 64) (k pa sa : Nat) (hk : k ≤ 1)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa) {C : SepProp}
    {argVars : List VarId} {restOps : List Op} {env : List Val} {kCont : List Val → SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (ab 0), .int .w64 mStr, .int .w64 mLen, .int .w64 fStr, .int .w64 fLen])
    (hCont : ∀ pa' sa' : Nat, pa - prostErrStepPhys ≤ pa' → sa - prostErrStepSlots ≤ sa' →
      (ptsToU64 (ab 0) .full boxPtr ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
        U.pbOwn block msgPtr .full mErr ∗ C ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa') ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) restOps env kCont) :
    (ptsToU64 (ab 0) .full boxPtr ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      U.pbOwn block msgPtr .full mErr ∗ C ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
    wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
      (fun o _ => onExit o) (.call symPush 5 argVars :: restOps) env kCont := by
  let entry : ProstStackEntry := ⟨mStr, mLen, fStr, fLen⟩
  refine wpProgOps_call_ext_gpr0 (hNone := hNone)
    (hExt := hCalls.errPush (ab 0) boxPtr entry k pa sa hlin)
    (xs := [ab 0, mStr, mLen, fStr, fLen]) (hArgs := hArgs) (hLen := rfl)
    (F := ptsToUninit (ab 0 + 8#64) 40 ∗ U.pbOwn block msgPtr .full mErr ∗ C ∗ ptsTo dataPtr dq bs)
    ((by sep_perm : _ ⊢ (ptsToU64 (ab 0) .full boxPtr ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ∗ _).trans
      (sepConj_mono_left (sepPure_right ⟨rfl, rfl, rfl, rfl, rfl, by omega, hp_s, hs_s⟩ Entails.rfl))) ?_
  exact pull_exists fun pa' => pull_exists fun sa' => pull_pure_l fun ⟨h1, h2⟩ =>
    (by sep_perm : _ ⊢ _).trans (hCont pa' sa' h1 h2)

private theorem uc_u64_badwt_call {symAuth symBytes symPush : SymId}
    (hCalls : UcCalls deps ext symAuth symBytes symPush bufPtrPtr slicePtr dataPtr dq bs)
    (hNone : prog.fns 1 = none) (ab : AllocaId → BitVec 64)
    (rest0 : List (BitVec 8)) (len : BitVec 64) (curF : F) (curM : M)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) {tag : BitVec 32} (wt_f : WireType)
    (curPhys curSlots : Nat) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_err : U.mf curM tag wt_f rest 97 = .error (.unexpectedWireType .varint wt_f))
    (hloop_eq : mergeLoopBin U.mf (rest0.length - (rest0.length - len.toNat)) msg rest0
        (rest0.length - len.toNat) 97 =
      mergeLoopBin U.mf (cur.length - (rest0.length - len.toNat)) curM cur
        (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode U.mf U.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 2
      physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    {argVars : List VarId} {restOps : List Op} {env : List Val} {kCont : List Val → SepProp}
    (hArgs : envGetList env argVars = [.int .w64 (ab 0)])
    (hCont : ∀ (_ : mode = .linear) (e : DecodeErr) (boxPtr : BitVec 64),
      mergeMessage U.mf .lengthDelimited msg bs 98 = .error e →
      prostErrStepPhys ≤ curPhys - prostErrStepPhys →
      prostErrStepSlots ≤ curSlots - prostErrStepSlots →
      physAvail - ucPhysNeed U deps fr0 msg bs .lengthDelimited ≤
        (curPhys - prostErrStepPhys) - prostErrStepPhys →
      slotsAvail - ucSlotsNeed U deps fr0 msg bs .lengthDelimited ≤
        (curSlots - prostErrStepSlots) - prostErrStepSlots →
      (ptsToUninit (ab 0) 48 ∗ U.pbOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 0 ∗
        heap (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots)) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) restOps (.int .w64 boxPtr :: env) kCont) :
    (ptsTo (ab 0) .full (leBytes64 9223372036854775814#64) ∗
      ptsTo (ab 0 + 8#64) .full [(keyVal &&& 7#64).truncate 8] ∗
      ptsTo (ab 0 + 9#64) .full [0#8] ∗ ptsToUninit (ab 0 + 10#64) 38 ∗
      U.pbOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
      heap curPhys curSlots) ⊢
    wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
      (fun o _ => onExit o) (.call 1 2 argVars :: restOps) env kCont := by
  have ⟨hlin, e, hmm, hpa_f, hsa_f⟩ := loopU_err_of_field U.hmf hdv0 hlen_le hgt hdk hmf_err hloop_eq hb
  have heP := deps.errPhys_bounds.1; have heS := deps.errSlots_bounds.1
  let tail2 : List (BitVec 8) := [(keyVal &&& 7#64).truncate 8, 0#8]
  let init10 := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ tail2
  have hkt := errKind_tail_ok 6 (by decide) tail2 (by simp [tail2])
  rw [show (9223372036854775814#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 6 from rfl]
  refine wpProgOps_call_ext_gpr1 (hNone := hNone)
    (hExt := hCalls.errFrom (ab 0) init10 0 curPhys curSlots hlin) (xs := [ab 0])
    (hArgs := hArgs) (hLen := rfl)
    (F := U.pbOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs) ?_ ?_
  · have hlen10 : init10.length = 10 := by simp [init10, tail2]
    refine (by rw [hlen10]; sep_perm :
      _ ⊢ ((ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6)) ∗
        (ptsTo (ab 0 + 8#64) .full [(keyVal &&& 7#64).truncate 8] ∗ ptsTo (ab 0 + 9#64) .full [0#8])) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 init10.length) (48 - init10.length) ∗
        heap curPhys curSlots) ∗
        (U.pbOwn block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs)).trans ?_
    refine sepConj_mono_left ((sepConj_mono_left ((sepConj_mono_right (ptsTo_join_b8 (ab 0) _ _)).trans
      (ptsTo_merge_err (ab 0) _ _ (by simp)))).trans
      (sepPure_right ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ Entails.rfl))
  · intro boxPtr; dsimp only
    exact (by sep_perm : _ ⊢ _).trans (hCont hlin e boxPtr hmm (by omega) (by omega)
      (by dsimp only [ucPhysNeed]; omega) (by dsimp only [ucSlotsNeed]; omega))

private theorem uc_bytes_call {symAuth symBytes symPush : SymId}
    (hCalls : UcCalls deps ext symAuth symBytes symPush bufPtrPtr slicePtr dataPtr dq bs)
    (hNone : prog.fns symBytes = none) (ab : AllocaId → BitVec 64)
    (rest0 : List (BitVec 8)) (len : BitVec 64)
    (curF nextF : F) (curM : M) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) {tag : BitVec 32} (wt_f : WireType) (curPhys curSlots : Nat)
    (vecPtr : BitVec 64) (fresh : Bool) (oldBs : List (BitVec 8)) (setM : List (BitVec 8) → M)
    (R : SepProp)
    (hcloseF : ∀ nb, (SpqrByteVecOwn block vecPtr .full nb ∗ R) ⊢ U.flexOwn nextF block msgPtr (setM nb))
    (hcloseO : (SpqrByteVecOwn block vecPtr .full oldBs ∗ R) ⊢ U.pbOwn block msgPtr .full curM)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hrest_max : rest.length ≤ deps.maxWireLen) (hrest62 : rest.length < 2 ^ 62)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hsc_eq : U.sc curF curM tag wt_f rest =
      if fresh && (mergeBytes wt_f rest).toOption.isSome then
        some (nextF, bytesMergeCanonPhys wt_f rest, bytesMergeCanonSlots wt_f rest)
      else none)
    (hmf_err : ∀ e_b, mergeBytes wt_f rest = .error e_b → U.mf curM tag wt_f rest 97 = .error e_b)
    (hmf_ok : ∀ nb rest', mergeBytes wt_f rest = .ok (nb, rest') → U.mf curM tag wt_f rest 97 = .ok (setM nb, rest'))
    (hloop_eq : mergeLoopBin U.mf (rest0.length - (rest0.length - len.toNat)) msg rest0
        (rest0.length - len.toNat) 97 =
      mergeLoopBin U.mf (cur.length - (rest0.length - len.toNat)) curM cur
        (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode U.mf U.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 2
      physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    {argVars : List VarId} {restOps : List Op} {env : List Val} {kCont : List Val → SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (keyVal &&& 7#64), .int .w64 vecPtr, .int .w64 bufPtrPtr])
    (hErr : ∀ (r0 : BitVec 64) (pa' sa' : Nat) (e : DecodeErr),
      mode = .linear → r0 ≠ 0#64 →
      mergeMessage U.mf .lengthDelimited msg bs 98 = .error e →
      prostErrStepPhys ≤ pa' → prostErrStepSlots ≤ sa' →
      physAvail - ucPhysNeed U deps fr0 msg bs .lengthDelimited ≤ pa' - prostErrStepPhys →
      slotsAvail - ucSlotsNeed U deps fr0 msg bs .lengthDelimited ≤ sa' - prostErrStepSlots →
      (ptsToUninit (ab 0) 48 ∗ U.pbOwn block msgPtr .full curM ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 0 ∗ heap pa' sa') ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) restOps (.int .w64 r0 :: env) kCont)
    (hOk : ∀ (nb rest' : List (BitVec 8)) (pa' sa' : Nat),
      rest'.length < cur.length →
      mergeLoopBin U.mf (rest0.length - (rest0.length - len.toNat)) msg rest0
          (rest0.length - len.toNat) 97 =
        mergeLoopBin U.mf (rest'.length - (rest0.length - len.toNat)) (setM nb) rest'
          (rest0.length - len.toNat) 97 →
      LoopBudgetU mode U.mf U.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 2
        physAvail slotsAvail fr0 msg bs 98 nextF (setM nb) rest'
        (rest0.length - len.toNat) 97 pa' sa' →
      (ptsToUninit (ab 0) 48 ∗ U.flexOwn nextF block msgPtr (setM nb) ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa') ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) restOps (.int .w64 0#64 :: env) kCont) :
    (ptsToUninit (ab 0) 48 ∗ MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗ R ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
      heap curPhys curSlots) ⊢
    wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
      (fun o _ => onExit o) (.call symBytes 3 argVars :: restOps) env kCont := by
  have ⟨hbp, hbs_, hcanB, hscB⟩ := bytes_step_budget_u deps fresh (nextF := nextF) hgt hdk hsc_eq hb
  refine wpProgOps_call_ext_gpr1 (hNone := hNone)
    (hExt := hCalls.bytes fresh wt_f vecPtr oldBs rest curPhys curSlots hrest_max hcanB)
    (xs := [keyVal &&& 7#64, vecPtr, bufPtrPtr]) (hArgs := hArgs) (hLen := rfl)
    (F := ptsToUninit (ab 0) 48 ∗ R)
    ((by sep_perm : _ ⊢ (MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
        ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ∗ _).trans
      (sepConj_mono_left (sepPure_right ⟨hwt_tr8.symm, rfl, rfl, hrest62, hbp, hbs_⟩ Entails.rfl))) ?_
  intro r0; dsimp only
  rcases hmb : mergeBytes wt_f rest with e_b | ⟨nb, rest'⟩
  · refine pull_exists fun pa' => pull_exists fun sa' => pull_pure_l fun ⟨hpa1, hsa1⟩ => ?_
    have ⟨hlin, e, hmm, hpa_f, hsa_f⟩ :=
      loopU_err_of_field U.hmf hdv0 hlen_le hgt hdk (hmf_err e_b hmb) hloop_eq hb
    subst hlin
    have hsp := deps.stepPhys_bounds.2.1; have hss := deps.stepSlots_bounds.2.1
    have heP := deps.errPhys_bounds.1; have heS := deps.errSlots_bounds.1
    change curPhys - deps.bytesPhys ≤ pa' at hpa1
    change curSlots - deps.bytesSlots ≤ sa' at hsa1
    refine (by sep_perm : _ ⊢ ProstDecodeErrOwn block r0 0 ∗ _).trans ?_
    refine (sepConj_mono_left err_ptr_ne_zero).trans (pull_pure_l fun hne0 => ?_)
    refine (by sep_perm : _ ⊢ (SpqrByteVecOwn block vecPtr .full oldBs ∗ R) ∗ _).trans ?_
    refine (sepConj_mono_left hcloseO).trans ?_
    exact (by sep_perm : _ ⊢ _).trans (hErr r0 pa' sa' e rfl hne0 hmm (by omega) (by omega)
      (by dsimp only [ucPhysNeed]; omega) (by dsimp only [ucSlotsNeed]; omega))
  · refine pull_exists fun pa' => pull_exists fun sa' => pull_pure_l fun ⟨hr0, hpa1, hsa1⟩ => ?_
    subst hr0
    have ⟨hlt_b, _⟩ := mergeBytes_suffix hmb
    have ⟨hloop', hb'⟩ := bytes_step_ok_loopU deps U.hmf hgt hlt_dv (Nat.le_of_lt hlt_b) hdk
      (hmf_ok nb rest' hmb) hscB hpa1 hsa1 hloop_eq hb
    refine (by sep_perm : _ ⊢ (SpqrByteVecOwn block vecPtr .full nb ∗ R) ∗ _).trans ?_
    refine (sepConj_mono_left (hcloseF nb)).trans ?_
    exact (by sep_perm : _ ⊢ _).trans (hOk nb rest' pa' sa' (by omega) hloop' hb')

private theorem uc_auth_call {symAuth symBytes symPush : SymId}
    (hCalls : UcCalls deps ext symAuth symBytes symPush bufPtrPtr slicePtr dataPtr dq bs)
    (hNone : prog.fns symAuth = none) (ab : AllocaId → BitVec 64)
    (rest0 : List (BitVec 8)) (len : BitVec 64) (curF : F) (curM : M)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) {tag : BitVec 32} (wt_f : WireType)
    (curPhys curSlots : Nat) (authPtr : BitVec 64) (frAuth : Bool × Bool) (auth0 : ProtoAuthenticator)
    (setAuth : ProtoAuthenticator → M) (R : SepProp)
    (hcloseF : ∀ a, (ProtoAuthenticatorOwn block authPtr .full a ∗ R) ⊢ U.flexOwn curF block msgPtr (setAuth a))
    (hcloseO : ∀ a, (ProtoAuthenticatorOwn block authPtr .full a ∗ R) ⊢ U.pbOwn block msgPtr .full (setAuth a))
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hrest_max : rest.length ≤ deps.maxWireLen) (hrest62 : rest.length < 2 ^ 62)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_err : ∀ e_a, mergeMessage ProtoAuthenticator.mergeField wt_f auth0 rest 97 = .error e_a →
      U.mf curM tag wt_f rest 97 = .error e_a)
    (hmf_ok : ∀ s' rest', mergeMessage ProtoAuthenticator.mergeField wt_f auth0 rest 97 = .ok (s', rest') →
      U.mf curM tag wt_f rest 97 = .ok (setAuth s', rest'))
    (hsc_auth : mode = .canon → ∀ f' p s,
      U.sc curF curM tag wt_f rest = some (f', p, s) →
      f' = curF ∧ ∃ rf, mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_f frAuth auth0 rest 97 =
        some (rf, p, s))
    (hloop_eq : mergeLoopBin U.mf (rest0.length - (rest0.length - len.toNat)) msg rest0
        (rest0.length - len.toNat) 97 =
      mergeLoopBin U.mf (cur.length - (rest0.length - len.toNat)) curM cur
        (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode U.mf U.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 2
      physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    {argVars : List VarId} {restOps : List Op} {env : List Val} {kCont : List Val → SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (keyVal &&& 7#64), .int .w64 authPtr, .int .w64 bufPtrPtr])
    (hErr : ∀ (r0 : BitVec 64) (aErr : ProtoAuthenticator) (pa' sa' : Nat) (e : DecodeErr),
      mode = .linear → r0 ≠ 0#64 →
      mergeMessage U.mf .lengthDelimited msg bs 98 = .error e →
      prostErrStepPhys ≤ pa' → prostErrStepSlots ≤ sa' →
      physAvail - ucPhysNeed U deps fr0 msg bs .lengthDelimited ≤ pa' - prostErrStepPhys →
      slotsAvail - ucSlotsNeed U deps fr0 msg bs .lengthDelimited ≤ sa' - prostErrStepSlots →
      (ptsToUninit (ab 0) 48 ∗ U.pbOwn block msgPtr .full (setAuth aErr) ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 1 ∗ heap pa' sa') ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) restOps (.int .w64 r0 :: env) kCont)
    (hOk : ∀ (a' : ProtoAuthenticator) (rest' : List (BitVec 8)) (pa' sa' : Nat),
      rest'.length < cur.length →
      mergeLoopBin U.mf (rest0.length - (rest0.length - len.toNat)) msg rest0
          (rest0.length - len.toNat) 97 =
        mergeLoopBin U.mf (rest'.length - (rest0.length - len.toNat)) (setAuth a') rest'
          (rest0.length - len.toNat) 97 →
      LoopBudgetU mode U.mf U.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 2
        physAvail slotsAvail fr0 msg bs 98 curF (setAuth a') rest'
        (rest0.length - len.toNat) 97 pa' sa' →
      (ptsToUninit (ab 0) 48 ∗ U.flexOwn curF block msgPtr (setAuth a') ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa') ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) restOps (.int .w64 0#64 :: env) kCont) :
    (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn frAuth block authPtr auth0 ∗ R ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
      heap curPhys curSlots) ⊢
    wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
      (fun o _ => onExit o) (.call symAuth 3 argVars :: restOps) env kCont := by
  have ⟨hap, has_, hcanA, hscA⟩ := sub_msg_need_le_u
    (M := M) (F := F) (SubM := ProtoAuthenticator) (SubF := Bool × Bool)
    (mf := U.mf) (sc := U.sc) (subMf := ProtoAuthenticator.mergeField) (subSc := authStepCanon)
    (k_sub := 1) (k_par := 2) (nextF := curF) (subF0 := frAuth) (subInit := auth0)
    (by omega) hgt hlt_dv hdk hmf_err (fun s' rest' h => ⟨setAuth s', hmf_ok s' rest' h⟩) hsc_auth hb
  refine wpProgOps_call_ext_gpr1 (hNone := hNone)
    (hExt := hCalls.auth frAuth wt_f authPtr auth0 rest curPhys curSlots hrest_max hcanA)
    (xs := [keyVal &&& 7#64, authPtr, bufPtrPtr]) (hArgs := hArgs) (hLen := rfl)
    (F := ptsToUninit (ab 0) 48 ∗ R)
    ((by sep_perm : _ ⊢ (AuthFlexOwn frAuth block authPtr auth0 ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
        ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ∗ _).trans
      (sepConj_mono_left (sepPure_right ⟨hwt_tr8.symm, rfl, rfl, hrest62, hap, has_⟩ Entails.rfl))) ?_
  intro r0; dsimp only
  rcases hma_res : mergeMessage ProtoAuthenticator.mergeField wt_f auth0 rest 97 with e_a | ⟨a', rest'⟩
  · refine pull_exists fun aErr => pull_exists fun pa' => pull_exists fun sa' =>
      pull_pure_l fun ⟨hpa1, hsa1⟩ => ?_
    have ⟨hlin, e, hmm, hpa_f, hsa_f⟩ :=
      loopU_err_of_field U.hmf hdv0 hlen_le hgt hdk (hmf_err e_a hma_res) hloop_eq hb
    have hsub_le_p : msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon
        deps.stepPhys deps.errPhys 1 wt_f frAuth auth0 rest 97 ≤
        deps.stepPhys * rest.length + 2 * deps.errPhys := by
      subst hlin; exact ProtoMergeBase.mergePhysNeed_le_linear _ _ _ 1 _ _ _ 97
    have hsub_le_s : msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon
        deps.stepSlots deps.errSlots 1 wt_f frAuth auth0 rest 97 ≤
        deps.stepSlots * rest.length + 2 * deps.errSlots := by
      subst hlin; exact ProtoMergeBase.mergePhysNeed_le_linear _ _ _ 1 _ _ _ 97
    have heP := deps.errPhys_bounds.1; have heS := deps.errSlots_bounds.1
    refine (by sep_perm : _ ⊢ ProstDecodeErrOwn block r0 1 ∗ _).trans ?_
    refine (sepConj_mono_left err_ptr_ne_zero).trans (pull_pure_l fun hne0 => ?_)
    refine (by sep_perm : _ ⊢ (ProtoAuthenticatorOwn block authPtr .full aErr ∗ R) ∗ _).trans ?_
    refine (sepConj_mono_left (hcloseO aErr)).trans ?_
    exact (by sep_perm : _ ⊢ _).trans (hErr r0 aErr pa' sa' e hlin hne0 hmm (by omega) (by omega)
      (by dsimp only [ucPhysNeed]; omega) (by dsimp only [ucSlotsNeed]; omega))
  · refine pull_exists fun pa' => pull_exists fun sa' => pull_pure_l fun ⟨hr0, hpa1, hsa1⟩ => ?_
    subst hr0
    have ⟨hlt_a, _⟩ := mergeMessage_suffix hma_res
    have ⟨hloop', hb'⟩ := sub_msg_ok_loopU U.hmf hgt hlt_dv hdk hma_res
      (hmf_ok a' rest' hma_res) hscA hpa1 hsa1 hloop_eq hb
    refine (by sep_perm : _ ⊢ (ProtoAuthenticatorOwn block authPtr .full a' ∗ R) ∗ _).trans ?_
    refine (sepConj_mono_left (hcloseF a')).trans ?_
    exact (by sep_perm : _ ⊢ _).trans (hOk a' rest' pa' sa' (by omega) hloop' hb')

private theorem uc_skip_call {symAuth symBytes symPush : SymId}
    (hCalls : UcCalls deps ext symAuth symBytes symPush bufPtrPtr slicePtr dataPtr dq bs)
    (hNone : prog.fns 4 = none) (ab : AllocaId → BitVec 64)
    (rest0 : List (BitVec 8)) (len : BitVec 64) (curF : F) (curM : M)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) {tag : BitVec 32} (wt_f : WireType)
    (curPhys curSlots : Nat) (hlin : mode = .linear) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hlen_le : len.toNat ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
    (hlt_dv : rest.length < cur.length) (hrest_max : rest.length ≤ deps.maxWireLen)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_err : ∀ e_s, skipField wt_f tag rest 97 = .error e_s → U.mf curM tag wt_f rest 97 = .error e_s)
    (hmf_ok : ∀ rest', skipField wt_f tag rest 97 = .ok rest' → U.mf curM tag wt_f rest 97 = .ok (curM, rest'))
    (hloop_eq : mergeLoopBin U.mf (rest0.length - (rest0.length - len.toNat)) msg rest0
        (rest0.length - len.toNat) 97 =
      mergeLoopBin U.mf (cur.length - (rest0.length - len.toNat)) curM cur
        (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode U.mf U.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 2
      physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    {argVars : List VarId} {restOps : List Op} {env : List Val} {kCont : List Val → SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (keyVal &&& 7#64), .int .w64 (tag.zeroExtend 64),
        .int .w64 bufPtrPtr, .int .w64 97#64])
    (hErr : ∀ (r0 : BitVec 64) (pa' sa' : Nat) (e : DecodeErr),
      r0 ≠ 0#64 → mergeMessage U.mf .lengthDelimited msg bs 98 = .error e →
      physAvail - ucPhysNeed U deps fr0 msg bs .lengthDelimited ≤ pa' →
      slotsAvail - ucSlotsNeed U deps fr0 msg bs .lengthDelimited ≤ sa' →
      (ptsToUninit (ab 0) 48 ∗ U.pbOwn block msgPtr .full curM ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 0 ∗ heap pa' sa') ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) restOps (.int .w64 r0 :: env) kCont)
    (hOk : ∀ (rest' : List (BitVec 8)),
      rest'.length < cur.length →
      mergeLoopBin U.mf (rest0.length - (rest0.length - len.toNat)) msg rest0
          (rest0.length - len.toNat) 97 =
        mergeLoopBin U.mf (rest'.length - (rest0.length - len.toNat)) curM rest'
          (rest0.length - len.toNat) 97 →
      LoopBudgetU mode U.mf U.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 2
        physAvail slotsAvail fr0 msg bs 98 curF curM rest'
        (rest0.length - len.toNat) 97 curPhys curSlots →
      (ptsToUninit (ab 0) 48 ∗ U.flexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) restOps (.int .w64 0#64 :: env) kCont) :
    (ptsToUninit (ab 0) 48 ∗ U.flexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
      heap curPhys curSlots) ⊢
    wpOps (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg ab
      (fun o _ => onExit o) (.call 4 4 argVars :: restOps) env kCont := by
  have ⟨hsp_s, hss_s⟩ := loopBudgetU_has_step_lin hgt hlin hb
  have hsp1 := deps.stepPhys_bounds.1; have hss1 := deps.stepSlots_bounds.1
  have hep2 := deps.errPhys_bounds.2.2; have hes2 := deps.errSlots_bounds.2.2
  refine wpProgOps_call_ext_gpr1 (hNone := hNone)
    (hExt := hCalls.skip wt_f tag rest curPhys curSlots hlin hrest_max)
    (xs := [keyVal &&& 7#64, tag.zeroExtend 64, bufPtrPtr, 97#64])
    (hArgs := hArgs) (hLen := rfl)
    (F := ptsToUninit (ab 0) 48 ∗ U.flexOwn curF block msgPtr curM)
    ((by sep_perm : _ ⊢ (ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
        ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ∗ _).trans
      (sepConj_mono_left (sepPure_right ⟨hwt_tr8.symm, tag_zext_trunc _, rfl, by decide,
        by omega, by omega⟩ Entails.rfl))) ?_
  intro r0; dsimp only
  rcases hsk : skipField wt_f tag rest 97 with e_s | rest'
  · refine pull_exists fun pa' => pull_exists fun sa' => pull_pure_l fun ⟨hpa1, hsa1⟩ => ?_
    have ⟨_, e, hmm, hpa_f, hsa_f⟩ :=
      loopU_err_of_field U.hmf hdv0 hlen_le hgt hdk (hmf_err e_s hsk) hloop_eq hb
    refine (by sep_perm : _ ⊢ ProstDecodeErrOwn block r0 0 ∗ _).trans ?_
    refine (sepConj_mono_left err_ptr_ne_zero).trans (pull_pure_l fun hne0 => ?_)
    refine (by sep_perm : _ ⊢ U.flexOwn curF block msgPtr curM ∗ _).trans ?_
    refine (sepConj_mono_left (U.toOwn curF block msgPtr curM)).trans ?_
    exact (by sep_perm : _ ⊢ _).trans (hErr r0 pa' sa' e hne0 hmm
      (by dsimp only [ucPhysNeed]; omega) (by dsimp only [ucSlotsNeed]; omega))
  · refine pull_pure_l fun hr0 => ?_; subst hr0
    have ⟨hle_s, _⟩ := skipField_suffix hsk
    have ⟨hloop', hb'⟩ := loopU_ok_of_field U.hmf hgt hdk (hmf_ok rest' hsk)
      (costP := 0) (costS := 0) (nextF := curF) (nextPhys := curPhys) (nextSlots := curSlots)
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun hc => by rw [hlin] at hc; cases hc)
      (by omega) (by omega) hloop_eq hb
    exact (by sep_perm : _ ⊢ _).trans (hOk rest' (by omega) hloop' hb')

private theorem uc_top_abiCallOk [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (symAuth symBytes symPush selfSym : SymId) (selfAtom : CodeAtom)
    (hAlloc : fn.allocas = [⟨48, 16⟩]) (hEntry0 : fn.entry = 0)
    (hCc0 : ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0))
    (hDisj : UcSymsDisj symAuth symBytes symPush selfSym)
    (wt : WireType)
    (hLinked : Arm64ProgLinked onExit ctx (ucProg selfSym fn)
      (ucExt deps ccTable hints symAuth symBytes symPush selfSym selfAtom
        bufPtrPtr slicePtr dataPtr dq bs)
      (ucStackOf deps symAuth symBytes symPush selfSym) .sysv)
    (hEntry : ∀ (ab : AllocaId → BitVec 64) (wtVal : BitVec 64),
      (ab 0).toNat + 48 ≤ 2 ^ 64 →
      wtVal.truncate 8 = wt.toU32.truncate 8 →
      bs.length < 2 ^ 62 →
      ucPhysNeed U deps fr0 msg bs wt ≤ physAvail →
      ucSlotsNeed U deps fr0 msg bs wt ≤ slotsAvail →
      (ptsToUninit (ab 0) 48 ∗ U.flexOwn fr0 block msgPtr msg ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
      (ucCtx U deps (ucProg selfSym fn)
        (ucExt deps ccTable hints symAuth symBytes symPush selfSym selfAtom
          bufPtrPtr slicePtr dataPtr dq bs)
        { tlsBase := 0#64 } msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
        physAvail slotsAvail fn ab wt).wpBlk 0
        [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr]) :
    AbiCallOk onExit (pl.atomAddr selfAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ u => U.flexOwn fr0 b p u) U.pbOwn U.mf
        heap block wt 98 2 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (ucPhysNeed U deps fr0 msg bs wt) (ucSlotsNeed U deps fr0 msg bs wt)
        (deps.stackNeedU 1 5472)) := by
  rcases hDisj with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hs0, hs1, hs4, hsa, hsb, hsp⟩
  have hAddr : pl.atomAddr selfAtom.id =
      (ucExt deps ccTable hints symAuth symBytes symPush selfSym selfAtom
        bufPtrPtr slicePtr dataPtr dq bs).symAddr selfSym := by
    simp only [ucExt, ucSymAddr, hs0, hs1, hs4, hsa, hsb, hsp, ↓reduceIte]
  have hStk : ucStackOf deps symAuth symBytes symPush selfSym selfSym ≤ deps.stackNeedU 1 5472 := by
    simp only [ucStackOf, hs0, hs1, hs4, hsa, hsb, hsp, ↓reduceIte]; exact le_refl _
  rw [hAddr]
  let postFn : List (BitVec 64) → SepProp := fun rs => match rs with
    | [r0] => ucRetPost U deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
        physAvail slotsAvail wt [.int .w64 r0]
    | _ => ⌜False⌝
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := selfSym) hLinked
    (ccId := 0) (nArgs := 3) (nRets := 1) hCc0 hStk
    (preFn := fun xs => match xs with
      | [wtVal, x1, x2] =>
        ⌜wtVal.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
          bs.length < 2 ^ 62 ∧ ucPhysNeed U deps fr0 msg bs wt ≤ physAvail ∧
          ucSlotsNeed U deps fr0 msg bs wt ≤ slotsAvail⌝ ∗
          U.flexOwn fr0 block msgPtr msg ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (postFn := fun _ => postFn)
    (fun rb => by
      simp only [prostMessageMergeUnifiedSpec, aapcs64GprVals]
      exact pull_pure fun ⟨h1, h2, h3, _, h5, h6, h7⟩ =>
        sepPure_right ⟨h1, h2, h3, h5, h6, h7⟩ Entails.rfl)
    (fun rb rb' => by
      simp only [prostMessageMergeUnifiedSpec, aapcs64GprVals, ucRetPost, postFn]
      cases mergeMessage U.mf wt msg bs 98 <;> exact Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨wtVal, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> cases hlen
  dsimp only
  refine (AtomSep.sepConj_elim_right _ _).trans ?_
  refine pull_pure fun ⟨hwt_tr, hx1, hx2, hbs62, hphys, hslots⟩ => ?_
  subst x1; subst x2
  dsimp only [ucProg]
  refine ProofLib.Core.V5.wpProgCall_enter
    (A := arm64V4Arch) (lm := .erased)
    (P := MidProg.add MidProg.empty selfSym { fn := fn, cc := 0, abPred := fun _ => True })
    (hLookup := ProofLib.Core.V5.MidProg.lookup_add_eq _ _ _) (hCc := rfl) fun ab _ => ?_
  dsimp only [List.map, ProofLib.V4.wpFnTerm]
  rw [hEntry0, hAlloc]
  refine (sepConj_mono_right (uc_open_alloca48 ab)).trans ?_
  refine (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ _).trans (pull_pure fun hab0 => ?_)
  have hM : ∀ rets, matchGprList 1 rets postFn =
      ucRetPost U deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rets := by
    intro rets
    rcases rets with _ | ⟨v0, _ | _⟩
    · rfl
    · cases v0 with | int w _ => cases w <;> rfl | v128 _ => rfl | bool _ => rfl
    · cases v0 with | int w _ => cases w <;> rfl | v128 _ => rfl | bool _ => rfl
  simp only [hM, ← hAlloc]
  exact (by sep_perm : _ ⊢ _).trans (hEntry ab wtVal hab0 hwt_tr hbs62 hphys hslots)

end UcShared

/-! ## 4. `Unchunked.EkSentCt1Received` (`uc1`) -/

private def uc1Meta : UcMeta V1State.Unchunked.EkSentCt1Received (Bool × Bool) where
  flexOwn := UcEkSentCt1RecvFlexOwn
  pbOwn := UnchunkedEkSentCt1ReceivedPBOwn
  toOwn := ucEkSentCt1RecvFlexOwn_to_own
  mf := V1State.Unchunked.EkSentCt1Received.mergeField
  sc := ucEkSentCt1RecvStepCanon
  hmf := protoPrefixStep_unchunked_ekSentCt1Received_mergeField

private theorem uc1_open_epoch (f : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.EkSentCt1Received) :
    UcEkSentCt1RecvFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜∀ v, (ptsToU64 (p + 0x60#64) .full v ∗ R) ⊢
          UcEkSentCt1RecvFlexOwn f block p { m with epoch := v }⌝ ∗
        ptsToU64 (p + 0x60#64) .full m.epoch ∗ R := by
  simp only [UcEkSentCt1RecvFlexOwn]
  refine pull_pure fun hb => sepExists_right (MaybeZeroCapByteVecOwn f.1 block p m.dk ∗
    MaybeZeroCapByteVecOwn f.2 block (p + 24#64) m.ct1 ∗
    OptProtoAuthenticatorOwn block (p + 48#64) .full m.auth)
    (sepPure_right (fun _ => sepPure_right hb (by sep_perm)) (by sep_perm))

private theorem uc1_open_auth (f : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.EkSentCt1Received) :
    UcEkSentCt1RecvFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ a, (ProtoAuthenticatorOwn block (p + 0x30#64) .full a ∗ R) ⊢
          UcEkSentCt1RecvFlexOwn f block p { m with auth := some a }) ∧
         (∀ a, (ProtoAuthenticatorOwn block (p + 0x30#64) .full a ∗ R) ⊢
          UnchunkedEkSentCt1ReceivedPBOwn block p .full { m with auth := some a })⌝ ∗
        OptProtoAuthenticatorOwn block (p + 0x30#64) .full m.auth ∗ R := by
  simp only [UcEkSentCt1RecvFlexOwn]
  refine pull_pure fun hb => sepExists_right (MaybeZeroCapByteVecOwn f.1 block p m.dk ∗
    MaybeZeroCapByteVecOwn f.2 block (p + 24#64) m.ct1 ∗ ptsToU64 (p + 96#64) .full m.epoch)
    (sepPure_right ⟨fun _ => by simp only [OptProtoAuthenticatorOwn]; exact sepPure_right hb (by sep_perm),
      fun a => by
        simp only [UnchunkedEkSentCt1ReceivedPBOwn, OptProtoAuthenticatorOwn]
        refine sepPure_right hb ?_
        refine (by sep_perm : _ ⊢ MaybeZeroCapByteVecOwn f.1 block p m.dk ∗
          MaybeZeroCapByteVecOwn f.2 block (p + 24#64) m.ct1 ∗
          ProtoAuthenticatorOwn block (p + 48#64) .full a ∗
          ptsToU64 (p + 96#64) .full m.epoch).trans ?_
        exact AtomSep.sepConj_mono (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)
          (sepConj_mono_left (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _))⟩ (by sep_perm))

private theorem uc1_open_dk (f : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.EkSentCt1Received) :
    UcEkSentCt1RecvFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ nb, (SpqrByteVecOwn block p .full nb ∗ R) ⊢
          UcEkSentCt1RecvFlexOwn (false, f.2) block p { m with dk := nb }) ∧
         ((SpqrByteVecOwn block p .full m.dk ∗ R) ⊢
          UnchunkedEkSentCt1ReceivedPBOwn block p .full m)⌝ ∗
        MaybeZeroCapByteVecOwn f.1 block p m.dk ∗ R := by
  simp only [UcEkSentCt1RecvFlexOwn]
  refine pull_pure fun hb => sepExists_right (MaybeZeroCapByteVecOwn f.2 block (p + 24#64) m.ct1 ∗
    OptProtoAuthenticatorOwn block (p + 48#64) .full m.auth ∗ ptsToU64 (p + 96#64) .full m.epoch)
    (sepPure_right ⟨fun _ => by simp only [MaybeZeroCapByteVecOwn]; exact sepPure_right hb Entails.rfl,
      by simp only [UnchunkedEkSentCt1ReceivedPBOwn]
         exact sepPure_right hb (sepConj_mono_right (sepConj_mono_left
           (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)))⟩ (by sep_perm))

private theorem uc1_open_ct1 (f : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.EkSentCt1Received) :
    UcEkSentCt1RecvFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ nb, (SpqrByteVecOwn block (p + 0x18#64) .full nb ∗ R) ⊢
          UcEkSentCt1RecvFlexOwn (f.1, false) block p { m with ct1 := nb }) ∧
         ((SpqrByteVecOwn block (p + 0x18#64) .full m.ct1 ∗ R) ⊢
          UnchunkedEkSentCt1ReceivedPBOwn block p .full m)⌝ ∗
        MaybeZeroCapByteVecOwn f.2 block (p + 0x18#64) m.ct1 ∗ R := by
  simp only [UcEkSentCt1RecvFlexOwn]
  refine pull_pure fun hb => sepExists_right (MaybeZeroCapByteVecOwn f.1 block p m.dk ∗
    OptProtoAuthenticatorOwn block (p + 48#64) .full m.auth ∗ ptsToU64 (p + 96#64) .full m.epoch)
    (sepPure_right ⟨fun _ => by
        simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
        exact sepPure_right hb (by sep_perm),
      by simp only [UnchunkedEkSentCt1ReceivedPBOwn]
         refine sepPure_right hb ?_
         refine (by sep_perm : _ ⊢ MaybeZeroCapByteVecOwn f.1 block p m.dk ∗
           SpqrByteVecOwn block (p + 24#64) .full m.ct1 ∗
           OptProtoAuthenticatorOwn block (p + 48#64) .full m.auth ∗
           ptsToU64 (p + 96#64) .full m.epoch).trans ?_
         exact sepConj_mono_left (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)⟩ (by sep_perm))

section Uc1Proofs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (fr0 : Bool × Bool) (msg : V1State.Unchunked.EkSentCt1Received) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat)

private abbrev uc1P : MidProg := ucProg 11 spqrMergeUnchunked1_l2
private abbrev uc1C (ab : AllocaId → BitVec 64) (wt : WireType) :=
  ucCtx uc1Meta deps uc1P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
    physAvail slotsAvail spqrMergeUnchunked1_l2 ab wt

private theorem wp_uc1_7_ok (ab : AllocaId → BitVec 64) (wt : WireType)
    (mOk : V1State.Unchunked.EkSentCt1Received) (rem : List (BitVec 8)) (pa sa : Nat)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc1Meta.mf wt msg bs 98 = .ok (mOk, rem))
    (hpa : physAvail - ucPhysNeed uc1Meta deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - ucSlotsNeed uc1Meta deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 7
      [.int .w64 0#64] := by
  prog_steps_block
  exact uc_ret_ok uc1Meta deps uc1P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
    physAvail slotsAvail spqrMergeUnchunked1_l2 rfl ab wt mOk rem pa sa hab0 hmm hpa hsa

private theorem wp_uc1_7_err (ab : AllocaId → BitVec 64) (wt : WireType)
    (mErr : V1State.Unchunked.EkSentCt1Received) (boxPtr : BitVec 64) (k pa sa : Nat)
    (e : DecodeErr) (hk : k ≤ 2) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc1Meta.mf wt msg bs 98 = .error e)
    (hpa : physAvail - ucPhysNeed uc1Meta deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - ucSlotsNeed uc1Meta deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
    (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 7
      [.int .w64 boxPtr] := by
  prog_steps_block
  exact uc_ret_err uc1Meta deps uc1P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
    physAvail slotsAvail spqrMergeUnchunked1_l2 rfl ab wt mErr boxPtr k pa sa e hk hab0 hmm hpa hsa

private theorem wp_uc1_6_sub (hCalls : UcCalls deps ext 2 3 10 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.EkSentCt1Received) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc1Meta.mf wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - ucPhysNeed uc1Meta deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - ucSlotsNeed uc1Meta deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 6 [] := by
  have heP := deps.errPhys_bounds.1; have heS := deps.errSlots_bounds.1
  prog_steps_block
  refine uc_err6_call uc1Meta deps uc1P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq bs hCalls rfl
    ab hlin mErr cur k hk tailBs ht pa sa hab0 hp_e hs_e rfl fun boxPtr => ?_
  prog_steps_block; prog_steps_block
  refine (by sep_perm : _ ⊢ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ _).trans ?_
  refine (sepConj_mono_left (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs cur)).trans
    (elim_bupd_l ?_)
  exact (by sep_perm : _ ⊢ _).trans (uc_ret_err uc1Meta deps uc1P ext cfg msgPtr bufPtrPtr slicePtr
    dataPtr dq fr0 msg bs physAvail slotsAvail spqrMergeUnchunked1_l2 rfl ab wt mErr boxPtr 2
    (pa - prostErrStepPhys) (sa - prostErrStepSlots) e (le_refl _) hab0 hmm (by omega) (by omega))

private theorem wp_uc1_4_sub (hCalls : UcCalls deps ext 2 3 10 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.EkSentCt1Received) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc1Meta.mf wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - ucPhysNeed uc1Meta deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - ucSlotsNeed uc1Meta deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 4
      [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  prog_steps_block
  exact (by sep_perm : _ ⊢ _).trans (wp_uc1_6_sub deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
    fr0 msg bs physAvail slotsAvail hCalls ab hlin wt mErr cur k hk tailBs ht pa sa e hab0 hmm
    hp_e hs_e hpa' hsa')

private theorem wp_uc1_4_nil (hCalls : UcCalls deps ext 2 3 10 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.EkSentCt1Received) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc1Meta.mf wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - ucPhysNeed uc1Meta deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - ucSlotsNeed uc1Meta deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsToUninit (ab 0) 48 ∗ UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 4
      [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] :=
  ((sepConj_mono_left ((uninit_48_split_8_40 (ab 0)).trans (sepConj_mono_right (ptsTo_nil_uninit40 (ab 0))))).trans
    (by sep_perm : _ ⊢ _)).trans (wp_uc1_4_sub deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
      fr0 msg bs physAvail slotsAvail hCalls ab hlin wt mErr cur k hk [] (by decide) pa sa e hab0
      hmm hp_e hs_e hpa' hsa')

private theorem wp_uc1_push (hCalls : UcCalls deps ext 2 3 10 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.EkSentCt1Received) (boxPtr : BitVec 64) (k pa sa : Nat)
    (e : DecodeErr) (hk : k ≤ 1) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc1Meta.mf wt msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - ucPhysNeed uc1Meta deps fr0 msg bs wt ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - ucSlotsNeed uc1Meta deps fr0 msg bs wt ≤ sa - prostErrStepSlots)
    {C : SepProp} (hCurs : C ⊢ |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16))
    (bid : BlockId) (hbid : bid = 40 ∨ bid = 42 ∨ bid = 43 ∨ bid = 44) :
    (ptsToUninit (ab 0) 48 ∗ UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full mErr ∗
      C ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
    (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk bid
      [.int .w64 boxPtr] := by
  refine (sepConj_mono_left (uninit_48_split_8_40 (ab 0))).trans ?_
  rcases hbid with rfl | rfl | rfl | rfl <;> (
    prog_steps_block; prog_steps_block
    rw [val_encodeLE_w64]
    change (ptsToU64 (ab 0) .full boxPtr ∗ _) ⊢ _
    refine uc_push_call uc1Meta deps uc1P ext cfg msgPtr bufPtrPtr
      slicePtr dataPtr dq bs hCalls rfl ab hlin mErr boxPtr _ _ _ _ k pa sa hk hp_s hs_s rfl
      fun pa' sa' hpa1 hsa1 => ?_
    prog_steps_block; prog_steps_block
    refine (by sep_perm : _ ⊢ (ptsToU64 (ab 0) .full boxPtr ∗ ptsToUninit (ab 0 + 8#64) 40) ∗ _).trans ?_
    refine (sepConj_mono_left (ptsToU64_40_to_uninit48 (ab 0) boxPtr)).trans (elim_bupd_l ?_)
    refine (by sep_perm : _ ⊢ C ∗ _).trans ((sepConj_mono_left hCurs).trans (elim_bupd_l ?_))
    exact (by sep_perm : _ ⊢ _).trans (uc_ret_err uc1Meta deps uc1P ext cfg msgPtr bufPtrPtr slicePtr
      dataPtr dq fr0 msg bs physAvail slotsAvail spqrMergeUnchunked1_l2 rfl ab wt mErr boxPtr
      (k + 1) pa' sa' e (by omega) hab0 hmm (le_trans hpa' (by omega)) (le_trans hsa' (by omega))))

private theorem wp_uc1_loop (hCalls : UcCalls deps ext 2 3 10 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hbs62 : bs.length < 2 ^ 62) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curF : Bool × Bool) (curM : V1State.Unchunked.EkSentCt1Received)
      (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length →
      mergeLoopBin uc1Meta.mf (rest0.length - (rest0.length - len.toNat)) msg rest0
          (rest0.length - len.toNat) 97 =
        mergeLoopBin uc1Meta.mf (cur.length - (rest0.length - len.toNat)) curM cur
          (rest0.length - len.toNat) 97 →
      LoopBudgetU mode uc1Meta.mf uc1Meta.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
        2 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97
        curPhys curSlots →
      (ptsToUninit (ab 0) 48 ∗ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗
        heap curPhys curSlots) ⊢
      (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
        .lengthDelimited).wpBlk 9
        [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64] := by
  let limit := rest0.length - len.toNat
  have hlim64 : limit < 2 ^ 64 := by omega
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ curF curM cur curPhys curSlots,
      ⌜args = [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 limit), .int .w64 1#64] ∧
        cur.length ≤ fuel ∧ cur.length ≤ rest0.length ∧
        mergeLoopBin uc1Meta.mf (rest0.length - limit) msg rest0 limit 97 =
          mergeLoopBin uc1Meta.mf (cur.length - limit) curM cur limit 97 ∧
        LoopBudgetU mode uc1Meta.mf uc1Meta.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          2 physAvail slotsAvail fr0 msg bs 98 curF curM cur limit 97 curPhys curSlots⌝ ∗
      ptsToUninit (ab 0) 48 ∗ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots
  have hLoop : ∀ fuel args, inv fuel args ⊢
      (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
        .lengthDelimited).wpBlk 9 args := by
    dsimp only [MidBlockCtx.wpBlk]
    refine wpBlockTerm_loop_gen
      (A := progArch arm64V4Arch .erased uc1P ext cfg (fun o _ => onExit o)) 9 inv fun fuel args ih => ?_
    dsimp only [inv]
    refine sepExists_left fun curF => sepExists_left fun curM => sepExists_left fun cur =>
      sepExists_left fun curPhys => sepExists_left fun curSlots =>
      pull_pure fun ⟨hargs, hfuel, hcur_le, hloop_eq, hb⟩ => ?_
    subst hargs
    have hcur_bs : cur.length ≤ bs.length := le_trans hcur_le hr0_le
    have hcur_max : cur.length ≤ deps.maxWireLen := le_trans hcur_bs hbs_max
    have hcur64 : cur.length < 2 ^ 64 := by omega
    have mkInv : ∀ nF nM (nc : List (BitVec 8)) np ns, nc.length < cur.length →
        mergeLoopBin uc1Meta.mf (rest0.length - limit) msg rest0 limit 97 =
          mergeLoopBin uc1Meta.mf (nc.length - limit) nM nc limit 97 →
        LoopBudgetU mode uc1Meta.mf uc1Meta.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          2 physAvail slotsAvail fr0 msg bs 98 nF nM nc limit 97 np ns →
        (ptsToUninit (ab 0) 48 ∗ UcEkSentCt1RecvFlexOwn nF block msgPtr nM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nc ∗ ptsTo dataPtr dq bs ∗ heap np ns) ⊢
        (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          .lengthDelimited).wpBlk 9 [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
            .int .w64 (BitVec.ofNat 64 limit), .int .w64 1#64] :=
      fun nF nM nc np ns hlt hl' hb' =>
        (sepExists_right nF (sepExists_right nM (sepExists_right nc (sepExists_right np
          (sepExists_right ns (sepPure_right ⟨rfl, le_refl _, by omega, hl', hb'⟩ (by sep_perm))))))).trans
          (ih nc.length _ (by omega))
    refine (by sep_perm : _ ⊢ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ _).trans ?_
    refine (sepConj_mono_left (open_subCursor bufPtrPtr slicePtr dataPtr bs cur)).trans
      (pull_pure_l fun ⟨hsub1, hsub2⟩ => ?_)
    prog_steps_block
    refine (sepConj_mono_left (close_subCursor bufPtrPtr slicePtr dataPtr bs cur hsub1 hsub2)).trans ?_
    prog_branch
    · rename_i hle_bv
      have hle_lim : cur.length ≤ limit := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64,
          Nat.mod_eq_of_lt hlim64, decide_eq_true_eq] at hle_bv; omega
      prog_steps_block; prog_branch
      · rename_i heq_bv
        have heq_lim : cur.length = limit := by
          simp only [beq_iff_eq] at heq_bv
          have := congrArg BitVec.toNat heq_bv
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hlim64] at this
          exact this
        have ⟨hmm, hpa, hsa⟩ := loopU_exit_ok uc1Meta.hmf hdv0 hlen_le heq_lim hloop_eq hb
        prog_steps_block
        refine (sepConj_mono_left (prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0
          cur len.toNat hr0_sub hr0_le hlen_le heq_lim)).trans (pull_pure_l fun _ => ?_)
        refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans ?_
        refine (sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM)).trans ?_
        exact (by sep_perm : _ ⊢ _).trans (wp_uc1_7_ok deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr
          dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited curM (rest0.drop len.toNat)
          curPhys curSlots hab0 hmm hpa hsa)
      · rename_i hne_bv
        have hne_lim : cur.length ≠ limit := by
          simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at hne_bv
          intro heq; apply hne_bv; congr 1
        have ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
          loopU_err_of_eof uc1Meta.hmf hdv0 hlen_le hle_lim hne_lim hloop_eq hb
        prog_steps_block
        refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans ?_
        refine (sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM)).trans ?_
        exact (by sep_perm : _ ⊢ _).trans (wp_uc1_4_nil deps ext cfg msgPtr bufPtrPtr slicePtr
          dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin .lengthDelimited curM cur 8
          (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
    · rename_i hgt_bv
      have hgt : limit < cur.length := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64,
          Nat.mod_eq_of_lt hlim64, Bool.not_eq_true, decide_eq_false_iff_not] at hgt_bv; omega
      have ⟨hvp, hvs⟩ := loopBudgetU_varint_le deps hgt hb
      prog_steps_block
      refine wpProgOps_call_ext_gpr2 (hNone := rfl)
        (hExt := hCalls.dv cur curPhys curSlots hcur_max (loopBudgetU_decode_varint_ok_or_lin hgt hb))
        (xs := [bufPtrPtr]) (hArgs := rfl) (hLen := rfl)
        (F := ptsToUninit (ab 0) 48 ∗ UcEkSentCt1RecvFlexOwn curF block msgPtr curM)
        ((by sep_perm : _ ⊢ (ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
            ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ∗ _).trans
          (sepConj_mono_left (sepPure_right ⟨rfl, hvp, hvs⟩ Entails.rfl))) ?_
      intro r0 r1
      rcases hdv : decodeVarint cur with e_dv | ⟨keyVal, rest⟩
      · simp only []
        refine pull_exists fun pa' => pull_exists fun sa' => pull_pure_l fun ⟨hr0, hpa1, hsa1⟩ => ?_
        subst hr0
        have hdk_err : (decodeKey cur).toOption = none := by
          simp only [decodeKey, Bind.bind, Except.bind, hdv, Except.toOption]
        have ⟨_, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
          loopU_err_of_dk uc1Meta.hmf hdv0 hlen_le hgt hdk_err hloop_eq hb
        have hveP := deps.errPhys_bounds.2.1; have hveS := deps.errSlots_bounds.2.1
        prog_steps_block
        refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans ?_
        refine (sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM)).trans ?_
        exact (by sep_perm : _ ⊢ _).trans (wp_uc1_7_err deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr
          dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited curM r1 0 pa' sa' e (by decide)
          hab0 hmm (le_trans hpa' (by omega)) (le_trans hsa' (by omega)))
      · simp only []
        refine pull_pure_l fun ⟨hr0, hr1⟩ => ?_; subst hr0; subst r1
        have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv
        have hrest_max : rest.length ≤ deps.maxWireLen := by omega
        have hrest62 : rest.length < 2 ^ 62 := by omega
        prog_steps_block; prog_steps_block; prog_branch
        · rename_i hhi_ne; simp only [bne_iff_ne, ne_eq] at hhi_ne
          have ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
            loopU_err_of_dk uc1Meta.hmf hdv0 hlen_le hgt (decodeKey_err_of_hi32 hdv hhi_ne) hloop_eq hb
          refine (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗ _).trans
            ((sepConj_mono_left (uninit_48_split_8_8_32 (ab 0))).trans ?_)
          refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans
            ((sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM)).trans ?_)
          prog_steps_block; simp only [val_encodeLE_w64]
          have ht8 : (leBytes64 keyVal).length ≤ 40 := by rw [ProofLib.Core.V5.leBytes64_len]; omega
          have hoff : ab 0 + 16#64 = ab 0 + BitVec.ofNat 64 (8 + (leBytes64 keyVal).length) ∧
              32 = 40 - (leBytes64 keyVal).length := by
            rw [ProofLib.Core.V5.leBytes64_len]; exact ⟨by bv_omega, rfl⟩
          rw [hoff.1, hoff.2]
          exact (by sep_perm : _ ⊢ _).trans (wp_uc1_4_sub deps ext cfg msgPtr bufPtrPtr slicePtr
            dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin .lengthDelimited curM rest 4
            (by decide) (leBytes64 keyVal) ht8 curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
        · rename_i hhi_eq; simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hhi_eq
          prog_steps_block; prog_branch
          · rename_i hwt_ge6
            have ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
              loopU_err_of_dk uc1Meta.hmf hdv0 hlen_le hgt
                (decodeKey_err_of_wt_ge6 hdv hhi_eq (wt_not_lt6 (BitVec.ule_iff_le.mp hwt_ge6)))
                hloop_eq hb
            refine (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗ _).trans
              ((sepConj_mono_left (uninit_48_split_8_8_32 (ab 0))).trans ?_)
            refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans
              ((sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM)).trans ?_)
            prog_steps_block; simp only [val_encodeLE_w64]
            have ht8 : (leBytes64 (keyVal &&& 7#64)).length ≤ 40 := by
              rw [ProofLib.Core.V5.leBytes64_len]; omega
            have hoff : ab 0 + 16#64 = ab 0 + BitVec.ofNat 64 (8 + (leBytes64 (keyVal &&& 7#64)).length) ∧
                32 = 40 - (leBytes64 (keyVal &&& 7#64)).length := by
              rw [ProofLib.Core.V5.leBytes64_len]; exact ⟨by bv_omega, rfl⟩
            rw [hoff.1, hoff.2]
            exact (by sep_perm : _ ⊢ _).trans (wp_uc1_4_sub deps ext cfg msgPtr bufPtrPtr slicePtr
              dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin .lengthDelimited curM rest 3
              (by decide) (leBytes64 (keyVal &&& 7#64)) ht8 curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
          · rename_i hwt_lt6_bv
            have hwt_lt6 : (keyVal &&& 7#64).toNat < 6 :=
              wt_lt6 (by rw [← BitVec.ule_iff_le]; exact hwt_lt6_bv)
            prog_steps_block; prog_branch
            · rename_i htag0; simp only [beq_iff_eq] at htag0
              have ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
                loopU_err_of_dk uc1Meta.hmf hdv0 hlen_le hgt
                  (decodeKey_err_of_zero_tag hdv hhi_eq hwt_lt6 htag0) hloop_eq hb
              prog_steps_block
              refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans
                ((sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM)).trans ?_)
              exact (by sep_perm : _ ⊢ _).trans (wp_uc1_4_nil deps ext cfg msgPtr bufPtrPtr slicePtr
                dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin .lengthDelimited curM rest 5
                (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
            · rename_i htag_ne0; simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at htag_ne0
              have ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv hhi_eq hwt_lt6 htag_ne0
              set tag := keyVal.truncate 32 >>> 3
              by_cases ht1 : tag = 1#32
              · prog_steps_block; prog_branch_false by rw [ht1]; decide
                prog_steps_block; prog_branch_true by rw [ht1]; decide
                prog_steps_block; prog_branch
                · rename_i hwt_ne0; simp only [bne_iff_ne, ne_eq] at hwt_ne0
                  refine (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗ _).trans
                    ((sepConj_mono_left (uninit_48_split_8_1_1_38 (ab 0))).trans ?_)
                  refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans
                    ((sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM)).trans ?_)
                  prog_steps_block; simp only [val_encodeLE_w64, val_encodeLE_w8]
                  refine (by sep_perm : _ ⊢ ptsTo (ab 0) .full (leBytes64 9223372036854775814#64) ∗
                    ptsTo (ab 0 + 8#64) .full [(keyVal &&& 7#64).truncate 8] ∗
                    ptsTo (ab 0 + 9#64) .full [0#8] ∗ ptsToUninit (ab 0 + 10#64) 38 ∗
                    UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full curM ∗
                    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
                    ptsTo dataPtr dq bs ∗ heap curPhys curSlots).trans ?_
                  refine uc_u64_badwt_call uc1Meta deps uc1P ext cfg
                    msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls rfl ab
                    rest0 len curF curM cur rest keyVal wt_f curPhys curSlots hab0 hdv0 hlen_le hgt
                    hdk (by rw [ht1]; simp [uc1Meta, V1State.Unchunked.EkSentCt1Received.mergeField,
                      Bind.bind, Except.bind, mergeUint64_ne rest (wt_ne_varint hwt_tr8 hwt_ne0)])
                    hloop_eq hb rfl fun hlin e boxPtr hmm hp_s hs_s hpa' hsa' => ?_
                  prog_steps_block; dsimp only [uc1Meta]
                  exact (by sep_perm : _ ⊢ _).trans (wp_uc1_push deps ext cfg msgPtr bufPtrPtr
                    slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                    .lengthDelimited curM boxPtr 0 (curPhys - prostErrStepPhys)
                    (curSlots - prostErrStepSlots) e (by omega) hab0 hmm hp_s hs_s hpa' hsa'
                    (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest) 42
                    (Or.inr (Or.inl rfl)))
                · rename_i hwt_eq0; simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hwt_eq0
                  have hwt_v := wt_eq_varint hwt_tr8 hwt_eq0
                  have hdv2_ok : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
                    cases hmode : mode
                    · exact Or.inl rfl
                    · right; subst hmode
                      have ⟨_, _, _, _, _, _, hstep, _, _⟩ :=
                        AutoArm64W1S3Base.loopU_step_canon_info hgt hdk hb
                      rw [ht1, hwt_v] at hstep
                      simp only [uc1Meta, V1State.Unchunked.EkSentCt1Received.mergeField,
                        beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hstep
                      rcases hdv_e : decodeVarint rest with _ | ⟨v, r⟩
                      · simp [mergeUint64_err hdv_e] at hstep
                      · exact ⟨v, r, rfl⟩
                  prog_steps_block
                  refine wpProgOps_call_ext_gpr2 (hNone := rfl)
                    (hExt := hCalls.dv rest curPhys curSlots hrest_max hdv2_ok)
                    (xs := [bufPtrPtr]) (hArgs := rfl) (hLen := rfl)
                    (F := ptsToUninit (ab 0) 48 ∗ UcEkSentCt1RecvFlexOwn curF block msgPtr curM)
                    ((by sep_perm : _ ⊢ (ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
                        ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ∗ _).trans
                      (sepConj_mono_left (sepPure_right ⟨rfl, hvp, hvs⟩ Entails.rfl))) ?_
                  intro r0 r1
                  rcases hdv_e : decodeVarint rest with e_dv | ⟨epVal, rest'⟩
                  · simp only []
                    refine pull_exists fun pa' => pull_exists fun sa' =>
                      pull_pure_l fun ⟨hr0, hpa1, hsa1⟩ => ?_; subst hr0
                    have ⟨hlin, e, hmm, hpa_f, hsa_f⟩ := loopU_err_of_field uc1Meta.hmf hdv0 hlen_le
                      hgt hdk (by rw [ht1, hwt_v]; simp [uc1Meta,
                        V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind,
                        mergeUint64_err hdv_e]; rfl) hloop_eq hb
                    have heP := deps.errPhys_bounds; have heS := deps.errSlots_bounds
                    prog_steps_block; prog_steps_block
                    refine (by sep_perm : _ ⊢ ProstDecodeErrOwn block r1 0 ∗ _).trans
                      ((sepConj_mono_left err_ptr_ne_zero).trans (pull_pure_l fun hne0 => ?_))
                    prog_branch_true by simpa using hne0
                    refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans
                      ((sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM)).trans ?_)
                    exact (by sep_perm : _ ⊢ _).trans (wp_uc1_push deps ext cfg msgPtr bufPtrPtr
                      slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                      .lengthDelimited curM r1 0 pa' sa' e (by omega) hab0 hmm (by omega) (by omega)
                      (by dsimp only [ucPhysNeed]; omega) (by dsimp only [ucSlotsNeed]; omega)
                      (bupd_intro _) 42 (Or.inr (Or.inl rfl)))
                  · simp only []
                    refine pull_pure_l fun ⟨hr0, hr1⟩ => ?_; subst hr0; subst r1
                    have ⟨hlt_e, _⟩ := decodeVarint_suffix hdv_e
                    have hok_ep : uc1Meta.mf curM tag wt_f rest 97 =
                        .ok ({ curM with epoch := epVal }, rest') := by
                      rw [ht1, hwt_v]; simp [uc1Meta,
                        V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind,
                        mergeUint64_ok hdv_e]
                    have ⟨hloop', hb'⟩ := loopU_ok_of_field uc1Meta.hmf hgt hdk hok_ep
                      (costP := 0) (costS := 0) (nextF := curF) (nextPhys := curPhys)
                      (nextSlots := curSlots) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
                      (fun _ => by rw [ht1, hwt_v]; simp [uc1Meta, ucEkSentCt1RecvStepCanon])
                      (by omega) (by omega) hloop_eq hb
                    prog_steps_block
                    refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans
                      ((sepConj_mono_left (uc1_open_epoch curF block msgPtr curM)).trans
                        (pull_exists fun R => pull_pure_l fun hclose => ?_))
                    prog_steps_block
                    refine (by sep_perm : _ ⊢ (ptsToU64 (msgPtr + 0x60#64) .full epVal ∗ R) ∗ _).trans
                      ((sepConj_mono_left (hclose epVal)).trans ?_)
                    exact (by sep_perm : _ ⊢ _).trans (mkInv curF { curM with epoch := epVal } rest'
                      curPhys curSlots (by omega) hloop' hb')
              · by_cases ht2 : tag = 2#32
                · prog_steps_block; prog_branch_false by rw [ht2]; decide
                  prog_steps_block; prog_branch_false by rw [ht2]; decide
                  prog_steps_block; prog_branch_false by rw [ht2]; decide
                  refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans
                    ((sepConj_mono_left (uc1_open_auth curF block msgPtr curM)).trans
                      (pull_exists fun R => pull_pure_l fun ⟨hcloseF, hcloseO⟩ => ?_))
                  have hBlk19 : ∀ (frAuth : Bool × Bool) (auth0 : ProtoAuthenticator),
                      (curM.auth = none → frAuth = (true, true) ∧ auth0 = default) →
                      (∀ a, curM.auth = some a → frAuth = (false, false) ∧ auth0 = a ∧ mode = .linear) →
                      (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn frAuth block (msgPtr + 0x30#64) auth0 ∗ R ∗
                        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
                        heap curPhys curSlots) ⊢
                      (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail
                        slotsAvail ab .lengthDelimited).wpBlk 19
                        [.int .w64 (keyVal &&& 7#64), .int .w64 bufPtrPtr, .int .w64 msgPtr,
                          .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 limit), .int .w64 1#64] := by
                    intro frAuth auth0 hNoneC hSomeC
                    have hAuth0Eq : curM.auth.getD default = auth0 := by
                      cases hma : curM.auth with
                      | none => exact (hNoneC hma).2.symm
                      | some a => exact (hSomeC a hma).2.1.symm
                    prog_steps_block
                    refine uc_auth_call uc1Meta deps uc1P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
                      fr0 msg bs physAvail slotsAvail hCalls rfl ab rest0 len curF curM cur rest keyVal
                      wt_f curPhys curSlots (msgPtr + 0x30#64) frAuth auth0
                      (fun a => { curM with auth := some a }) R hcloseF hcloseO hdv0 hlen_le hgt
                      hlt_dv hrest_max hrest62 hwt_tr8 hdk
                      (fun e_a herr => by rw [ht2]; simp [uc1Meta,
                        V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind,
                        mergeOptMessage_err (by rw [hAuth0Eq]; exact herr)])
                      (fun s' rest' hok => by rw [ht2]; simp [uc1Meta,
                        V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind,
                        mergeOptMessage_ok (by rw [hAuth0Eq]; exact hok)])
                      (fun hcan f' p s hsc => by
                        rw [ht2] at hsc
                        simp only [uc1Meta, ucEkSentCt1RecvStepCanon,
                          show (2#32 == 1#32) = false by decide, beq_self_eq_true, ↓reduceIte] at hsc
                        cases hma : curM.auth with
                        | some a => exfalso; have := (hSomeC a hma).2.2; rw [hcan] at this; cases this
                        | none =>
                          have ⟨hfr, ha0⟩ := hNoneC hma
                          rw [hma] at hsc; simp only [Option.isNone_none, ↓reduceIte] at hsc
                          cases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_f
                              (true, true) default rest 97 with
                          | none => rw [hmc] at hsc; cases hsc
                          | some v =>
                            rcases v with ⟨rf, p0, s0⟩; rw [hmc] at hsc; simp only at hsc
                            rcases hsc with ⟨rfl, rfl, rfl⟩; rw [hfr, ha0]; exact ⟨rfl, rf, hmc⟩)
                      hloop_eq hb rfl
                      (fun r0 aErr pa' sa' e hlin hne0 hmm hp_s hs_s hpa' hsa' => by
                        prog_steps_block; prog_branch_true by simpa using hne0
                        dsimp only [uc1Meta]
                        exact (by sep_perm : _ ⊢ _).trans (wp_uc1_push deps ext cfg msgPtr bufPtrPtr
                          slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                          .lengthDelimited { curM with auth := some aErr } r0 1 pa' sa' e (le_refl _)
                          hab0 hmm hp_s hs_s hpa' hsa' (bupd_intro _) 43 (Or.inr (Or.inr (Or.inl rfl)))))
                      (fun a' rest' pa' sa' hlt hloop' hb' => by
                        prog_steps_block; prog_steps_block
                        exact mkInv curF { curM with auth := some a' } rest' pa' sa' hlt hloop' hb')
                  rw [sepConj_assoc]
                  cases hma : curM.auth with
                  | none =>
                    refine (sepConj_mono_left (optAuth_none_open block (msgPtr + 0x30#64))).trans
                      (pull_exists fun t1 => pull_exists fun t2 => pull_exists fun t3 =>
                        pull_exists fun t4 => pull_pure_l fun ⟨h48, _, _, _, _⟩ => ?_)
                    prog_steps_block
                    prog_branch_false by decide
                    have hadd1 : msgPtr + 0x40#64 = msgPtr + 0x30#64 + 16#64 := by bv_omega
                    have hadd2 : msgPtr + 0x50#64 = msgPtr + 0x30#64 + 32#64 := by bv_omega
                    rw [← hadd1, ← hadd2]; prog_steps_block; rw [hadd1, hadd2]
                    refine (by sep_perm : _ ⊢ (ptsTo (msgPtr + 0x30#64) .full (leBytes64 0#64) ∗
                        ptsTo (msgPtr + 0x30#64 + 8#64) .full (leBytes64 1#64) ∗
                        ptsTo (msgPtr + 0x30#64 + 16#64) .full (AsmCore.leBytes128 0#128) ∗
                        ptsTo (msgPtr + 0x30#64 + 32#64) .full (leBytes64 1#64) ∗
                        ptsTo (msgPtr + 0x30#64 + 40#64) .full (leBytes64 0#64)) ∗ _).trans ?_
                    refine (sepConj_mono_left (auth_flex_default_of_stores block (msgPtr + 0x30#64) h48)).trans ?_
                    exact (by sep_perm : _ ⊢ _).trans (hBlk19 (true, true) default
                      (fun _ => ⟨rfl, rfl⟩) (fun _ h => by rw [hma] at h; cases h))
                  | some a =>
                    have hlin_a : mode = .linear :=
                      loopU_step_not_canon hgt hdk (by rw [ht2]; simp [uc1Meta, ucEkSentCt1RecvStepCanon, hma]) hb
                    refine (sepConj_mono_left (optAuth_some_open_w0 block (msgPtr + 0x30#64) a)).trans
                      (pull_exists fun cap => pull_exists fun Ra => pull_pure_l fun ⟨hcap63, hcloseA⟩ => ?_)
                    prog_steps_block
                    prog_branch_true by simpa using cap_add_one_ne_zero hcap63
                    refine (by sep_perm : _ ⊢ (ptsToU64 (msgPtr + 0x30#64) .full _ ∗ Ra) ∗ _).trans
                      ((sepConj_mono_left hcloseA).trans ?_)
                    exact (by sep_perm : _ ⊢ _).trans (hBlk19 (false, false) a
                      (fun h => by rw [hma] at h; cases h)
                      (fun _ h => by rw [hma] at h; cases h; exact ⟨rfl, rfl, hlin_a⟩))
                · by_cases ht3 : tag = 3#32
                  · prog_steps_block; prog_branch_true by rw [ht3]; decide
                    prog_steps_block; prog_branch_true by rw [ht3]; decide
                    refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans
                      ((sepConj_mono_left (uc1_open_dk curF block msgPtr curM)).trans
                        (pull_exists fun R => pull_pure_l fun ⟨hcloseF, hcloseO⟩ => ?_))
                    prog_steps_block
                    refine (by sep_perm : _ ⊢ _).trans (uc_bytes_call uc1Meta deps uc1P ext cfg
                      msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls
                      rfl ab rest0 len curF (false, curF.2) curM cur rest keyVal wt_f curPhys
                      curSlots msgPtr curF.1 curM.dk (fun nb => { curM with dk := nb }) R hcloseF
                      hcloseO hdv0 hlen_le hgt hlt_dv hrest_max hrest62 hwt_tr8 hdk
                      (by rw [ht3]; simp [uc1Meta, ucEkSentCt1RecvStepCanon])
                      (fun _ hmb => by rw [ht3]; simp [uc1Meta,
                        V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind, hmb])
                      (fun _ _ hmb => by rw [ht3]; simp [uc1Meta,
                        V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind, hmb])
                      hloop_eq hb rfl
                      (fun r0 pa' sa' e hlin hne0 hmm hp_s hs_s hpa' hsa' => by
                        prog_steps_block; prog_branch_true by simpa using hne0
                        dsimp only [uc1Meta]
                        exact (by sep_perm : _ ⊢ _).trans (wp_uc1_push deps ext cfg msgPtr bufPtrPtr
                          slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                          .lengthDelimited curM r0 0 pa' sa' e (by omega) hab0 hmm hp_s hs_s hpa'
                          hsa' (bupd_intro _) 44 (Or.inr (Or.inr (Or.inr rfl)))))
                      (fun nb rest' pa' sa' hlt hloop' hb' => by
                        prog_steps_block; prog_steps_block
                        exact mkInv (false, curF.2) { curM with dk := nb } rest' pa' sa' hlt hloop' hb'))
                  · by_cases ht4 : tag = 4#32
                    · prog_steps_block; prog_branch_true by rw [ht4]; decide
                      prog_steps_block; prog_branch_false by rw [ht4]; decide
                      prog_steps_block; prog_branch_false by rw [ht4]; decide
                      refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗ _).trans
                        ((sepConj_mono_left (uc1_open_ct1 curF block msgPtr curM)).trans
                          (pull_exists fun R => pull_pure_l fun ⟨hcloseF, hcloseO⟩ => ?_))
                      prog_steps_block
                      refine (by sep_perm : _ ⊢ _).trans (uc_bytes_call uc1Meta deps uc1P ext cfg
                        msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls
                        rfl ab rest0 len curF (curF.1, false) curM cur rest keyVal wt_f curPhys
                        curSlots (msgPtr + 0x18#64) curF.2 curM.ct1 (fun nb => { curM with ct1 := nb })
                        R hcloseF hcloseO hdv0 hlen_le hgt hlt_dv hrest_max hrest62 hwt_tr8 hdk
                        (by rw [ht4]; simp [uc1Meta, ucEkSentCt1RecvStepCanon])
                        (fun _ hmb => by rw [ht4]; simp [uc1Meta,
                          V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind, hmb])
                        (fun _ _ hmb => by rw [ht4]; simp [uc1Meta,
                          V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind, hmb])
                        hloop_eq hb rfl
                        (fun r0 pa' sa' e hlin hne0 hmm hp_s hs_s hpa' hsa' => by
                          prog_steps_block; prog_branch_true by simpa using hne0
                          dsimp only [uc1Meta]
                          exact (by sep_perm : _ ⊢ _).trans (wp_uc1_push deps ext cfg msgPtr bufPtrPtr
                            slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                            .lengthDelimited curM r0 0 pa' sa' e (by omega) hab0 hmm hp_s hs_s hpa'
                            hsa' (bupd_intro _) 40 (Or.inl rfl)))
                        (fun nb rest' pa' sa' hlt hloop' hb' => by
                          prog_steps_block; prog_steps_block
                          exact mkInv (curF.1, false) { curM with ct1 := nb } rest' pa' sa' hlt hloop' hb'))
                    · have hlin_s : mode = .linear :=
                        loopU_step_not_canon hgt hdk
                          (by simp [uc1Meta, ucEkSentCt1RecvStepCanon, ht1, ht2, ht3, ht4]) hb
                      have hSkip25 : (ptsToUninit (ab 0) 48 ∗ UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗
                          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
                          heap curPhys curSlots) ⊢
                        (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail
                          slotsAvail ab .lengthDelimited).wpBlk 25
                          [.int .w64 (keyVal &&& 7#64), .int .w64 (tag.zeroExtend 64),
                            .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
                            .int .w64 (BitVec.ofNat 64 limit), .int .w64 1#64] := by
                        prog_steps_block
                        refine uc_skip_call uc1Meta deps uc1P ext cfg msgPtr bufPtrPtr slicePtr
                          dataPtr dq fr0 msg bs physAvail slotsAvail hCalls rfl ab rest0 len curF
                          curM cur rest keyVal wt_f curPhys curSlots hlin_s hdv0 hlen_le hgt hlt_dv
                          hrest_max hwt_tr8 hdk
                          (fun _ hsk => by simp [uc1Meta,
                            V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind,
                            ht1, ht2, ht3, ht4, hsk])
                          (fun _ hsk => by simp [uc1Meta,
                            V1State.Unchunked.EkSentCt1Received.mergeField, Bind.bind, Except.bind,
                            ht1, ht2, ht3, ht4, hsk])
                          hloop_eq hb rfl
                          (fun r0 pa' sa' e hne0 hmm hpa' hsa' => by
                            prog_steps_block; prog_branch_false by simpa using hne0
                            prog_steps_block; dsimp only [uc1Meta]
                            exact wp_uc1_7_err deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
                              fr0 msg bs physAvail slotsAvail ab .lengthDelimited curM r0 0 pa' sa'
                              e (by decide) hab0 hmm hpa' hsa')
                          (fun rest' hlt hloop' hb' => by
                            prog_steps_block; exact mkInv curF curM rest' curPhys curSlots hlt hloop' hb')
                      prog_steps_block; prog_branch
                      prog_steps_block; prog_branch_false by simp [ht3]
                      prog_steps_block; prog_branch_true by simp [ht4]
                      exact (by sep_perm : _ ⊢ _).trans hSkip25
  intro fuel curF curM cur curPhys curSlots hfuel hcur_le hloop_eq hb
  exact (sepExists_right curF (sepExists_right curM (sepExists_right cur (sepExists_right curPhys
    (sepExists_right curSlots (sepPure_right ⟨rfl, hfuel, hcur_le, hloop_eq, hb⟩ Entails.rfl)))))).trans
    (hLoop fuel _)

private theorem wp_uc1_entry (hCalls : UcCalls deps ext 2 3 10 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (wt : WireType) (wtVal : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hwt_tr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hbs62 : bs.length < 2 ^ 62)
    (hcan : mode = .canon → (mergeMsgCanon uc1Meta.mf uc1Meta.sc wt fr0 msg bs 98).isSome = true)
    (hphys : ucPhysNeed uc1Meta deps fr0 msg bs wt ≤ physAvail)
    (hslots : ucSlotsNeed uc1Meta deps fr0 msg bs wt ≤ slotsAvail) :
    (ptsToUninit (ab 0) 48 ∗ UcEkSentCt1RecvFlexOwn fr0 block msgPtr msg ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail) ⊢
    (uc1C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 0
      [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr] := by
  refine (by sep_perm : _ ⊢ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ _).trans
    ((sepConj_mono_left (prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs)).trans ?_)
  prog_steps_block; prog_branch
  · rename_i hwt_ne; simp only [bne_iff_ne, ne_eq] at hwt_ne
    have hne_ld := wt_ne_ld hwt_tr hwt_ne
    have hlin := entry_err_wt_is_linear (depth' := 97) hne_ld hcan; subst hlin
    have ⟨e, hmm⟩ := mergeMessage_of_bin_none (m := msg) (bs := bs) (wt := wt) (depth' := 97)
      uc1Meta.hmf (by cases wt <;> simp_all [mergeMessageBin])
    have hneedP : deps.errPhys ≤ ucPhysNeed uc1Meta deps fr0 msg bs wt := by
      simp [ucPhysNeed, msgPhysNeedU, ProtoMergeBase.mergePhysNeed, hmm]; omega
    have hneedS : deps.errSlots ≤ ucSlotsNeed uc1Meta deps fr0 msg bs wt := by
      simp [ucSlotsNeed, msgSlotsNeedU, ProtoMergeBase.mergeSlotsNeed, ProtoMergeBase.mergePhysNeed, hmm]; omega
    refine (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗ _).trans
      ((sepConj_mono_left (uninit_48_split_8_2_38 (ab 0))).trans ?_)
    refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn fr0 block msgPtr msg ∗ _).trans
      ((sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own fr0 block msgPtr msg)).trans ?_)
    prog_steps_block; rw [val_encodeLE_w64, val_encodeLE_w16, leBytes16_insert_ld]
    have ht2 : ([wtVal.truncate 8, 2#8] : List (BitVec 8)).length ≤ 40 := by simp
    have hoff : ab 0 + 10#64 = ab 0 + BitVec.ofNat 64 (8 + ([wtVal.truncate 8, 2#8] : List (BitVec 8)).length) ∧
        38 = 40 - ([wtVal.truncate 8, 2#8] : List (BitVec 8)).length := ⟨by simp, rfl⟩
    rw [hoff.1, hoff.2]
    exact (by sep_perm : _ ⊢ _).trans (wp_uc1_6_sub deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr
      dq fr0 msg bs physAvail slotsAvail hCalls ab rfl wt msg bs 6 (by decide)
      [wtVal.truncate 8, 2#8] ht2 physAvail slotsAvail e hab0 hmm (le_trans hneedP hphys)
      (le_trans hneedS hslots) (Nat.sub_le_sub_left hneedP physAvail)
      (Nat.sub_le_sub_left hneedS slotsAvail))
  · rename_i hwt_eq; simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hwt_eq
    have hld := wt_eq_ld hwt_tr hwt_eq; subst hld
    have ⟨hvp, hvs⟩ := need_ge_varint_u deps (by omega) hphys hslots
    prog_steps_block
    refine wpProgOps_call_ext_gpr2 (hNone := rfl)
      (hExt := hCalls.dv bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin (depth' := 97) hcan))
      (xs := [bufPtrPtr]) (hArgs := rfl) (hLen := rfl)
      (F := ptsToUninit (ab 0) 48 ∗ UcEkSentCt1RecvFlexOwn fr0 block msgPtr msg)
      ((by sep_perm : _ ⊢ (ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs bs ∗
          ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ∗ _).trans
        (sepConj_mono_left (sepPure_right ⟨rfl, hvp, hvs⟩ Entails.rfl))) ?_
    intro r0 r1
    rcases hdv0 : decodeVarint bs with e_dv | ⟨len, rest0⟩
    · simp only []
      refine pull_exists fun pa' => pull_exists fun sa' => pull_pure_l fun ⟨hr0, hpa1, hsa1⟩ => ?_
      subst hr0
      have hlin := entry_err_dv_is_linear (depth' := 97) hdv0 hcan; subst hlin
      have ⟨e, hmm⟩ := mergeMessage_of_bin_none (m := msg) (bs := bs) (wt := .lengthDelimited)
        (depth' := 97) uc1Meta.hmf (by unfold mergeMessageBin; simp [hdv0, Except.toOption])
      have hveP := deps.errPhys_bounds.2.1; have hveS := deps.errSlots_bounds.2.1
      have hneedP : deps.errPhys ≤ ucPhysNeed uc1Meta deps fr0 msg bs .lengthDelimited := by
        simp [ucPhysNeed, msgPhysNeedU, ProtoMergeBase.mergePhysNeed, hmm]; omega
      have hneedS : deps.errSlots ≤ ucSlotsNeed uc1Meta deps fr0 msg bs .lengthDelimited := by
        simp [ucSlotsNeed, msgSlotsNeedU, ProtoMergeBase.mergeSlotsNeed, ProtoMergeBase.mergePhysNeed, hmm]; omega
      prog_steps_block
      refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn fr0 block msgPtr msg ∗ _).trans
        ((sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own fr0 block msgPtr msg)).trans ?_)
      exact (by sep_perm : _ ⊢ _).trans (wp_uc1_7_err deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr
        dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited msg r1 0 pa' sa' e (by decide) hab0
        hmm (le_trans (Nat.sub_le_sub_left (le_trans hveP hneedP) physAvail) hpa1)
        (le_trans (Nat.sub_le_sub_left (le_trans hveS hneedS) slotsAvail) hsa1))
    · simp only []
      refine pull_pure_l fun ⟨hr0, hr1⟩ => ?_; subst hr0; subst r1
      have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_le : rest0.length ≤ bs.length := Nat.le_of_lt hlt0
      have hr0_64 : rest0.length < 2 ^ 64 := by omega
      prog_steps_block
      refine (by sep_perm : _ ⊢ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 ∗ _).trans
        ((sepConj_mono_left (open_subCursor bufPtrPtr slicePtr dataPtr bs rest0)).trans
          (pull_pure_l fun ⟨hsub1, hsub2⟩ => ?_))
      prog_steps_block
      refine (sepConj_mono_left (close_subCursor bufPtrPtr slicePtr dataPtr bs rest0 hsub1 hsub2)).trans ?_
      prog_branch
      · rename_i hlen_bv
        have hlen_le : len.toNat ≤ rest0.length := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_64, decide_eq_true_eq] at hlen_bv; omega
        have hb0 := loopBudgetU_init uc1Meta.hmf hdv0 hlen_le hcan hphys hslots
        prog_steps_block; rw [sub_len_bv_u hr0_64 hlen_le]
        exact (by sep_perm : _ ⊢ _).trans (wp_uc1_loop deps ext cfg msgPtr bufPtrPtr slicePtr
          dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab rest0 len hab0 hbs_max hbs62 hdv0
          hr0_sub hr0_le hlen_le rest0.length fr0 msg rest0 physAvail slotsAvail (le_refl _)
          (le_refl _) rfl hb0)
      · rename_i hlen_gt_bv
        have hlen_gt : rest0.length < len.toNat := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_64,
            Bool.not_eq_true, decide_eq_false_iff_not] at hlen_gt_bv; omega
        have hlin := entry_err_len_is_linear (depth' := 97) hdv0 hlen_gt hcan; subst hlin
        have ⟨e, hmm⟩ := mergeMessage_of_bin_none (m := msg) (bs := bs) (wt := .lengthDelimited)
          (depth' := 97) uc1Meta.hmf (by unfold mergeMessageBin; simp [hdv0, Except.toOption, hlen_gt])
        have hneedP : deps.errPhys ≤ ucPhysNeed uc1Meta deps fr0 msg bs .lengthDelimited := by
          simp [ucPhysNeed, msgPhysNeedU, ProtoMergeBase.mergePhysNeed, hmm]; omega
        have hneedS : deps.errSlots ≤ ucSlotsNeed uc1Meta deps fr0 msg bs .lengthDelimited := by
          simp [ucSlotsNeed, msgSlotsNeedU, ProtoMergeBase.mergeSlotsNeed, ProtoMergeBase.mergePhysNeed, hmm]; omega
        prog_steps_block
        refine (by sep_perm : _ ⊢ UcEkSentCt1RecvFlexOwn fr0 block msgPtr msg ∗ _).trans
          ((sepConj_mono_left (ucEkSentCt1RecvFlexOwn_to_own fr0 block msgPtr msg)).trans ?_)
        exact (by sep_perm : _ ⊢ _).trans (wp_uc1_4_nil deps ext cfg msgPtr bufPtrPtr slicePtr
          dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab rfl .lengthDelimited msg rest0 7
          (by decide) physAvail slotsAvail e hab0 hmm (le_trans hneedP hphys)
          (le_trans hneedS hslots) (Nat.sub_le_sub_left hneedP physAvail)
          (Nat.sub_le_sub_left hneedS slotsAvail))

end Uc1Proofs

public theorem merge_unchunked_ek_sent_ct1_received_unified_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (fr0 : Bool × Bool) (msg : V1State.Unchunked.EkSentCt1Received) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon →
      (mergeMsgCanon V1State.Unchunked.EkSentCt1Received.mergeField ucEkSentCt1RecvStepCanon
        wt fr0 msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeUnchunkedEkSentCt1ReceivedAtom.id
      unchunkedEkSentCt1ReceivedCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeUnchunkedEkSentCt1ReceivedAtom.id) ctx
      (prostMessageMergeUnifiedSpec
        (fun b p _ u => UcEkSentCt1RecvFlexOwn fr0 b p u) UnchunkedEkSentCt1ReceivedPBOwn
        V1State.Unchunked.EkSentCt1Received.mergeField heap block wt 98 2
        msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.Unchunked.EkSentCt1Received.mergeField ucEkSentCt1RecvStepCanon
          deps.stepPhys deps.errPhys 2 wt fr0 msg bs 98)
        (msgSlotsNeedU mode V1State.Unchunked.EkSentCt1Received.mergeField ucEkSentCt1RecvStepCanon
          deps.stepSlots deps.errSlots 2 wt fr0 msg bs 98)
        (deps.stackNeedU 1 5472)) := by
  have hCc : UcCcTableOk spqrMergeUnchunked1_ccTable := by decide +kernel
  have hDisj : UcSymsDisj 2 3 10 11 := by decide
  have hLinked := uc_progLinked deps spqrMergeUnchunked1_ccTable spqrMergeUnchunked1_hints
    spqrMergeUnchunked1_l2 2 3 10 11 mergeUnchunkedEkSentCt1ReceivedAtom
    unchunkedEkSentCt1ReceivedCallOffs bufPtrPtr slicePtr dataPtr dq bs hCc hDisj rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hcode_auth h_ro_cst8_48 hven hven_auth
    (fun envCtx mcs cs hVen hSL hCa hSy =>
      spqrMergeUnchunked1_lowerSoundWith onExit pl ctx envCtx mcs cs hcode hVen hSL hCa hSy)
  exact uc_top_abiCallOk uc1Meta deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
    physAvail slotsAvail spqrMergeUnchunked1_ccTable spqrMergeUnchunked1_hints
    spqrMergeUnchunked1_l2 2 3 10 11 mergeUnchunkedEkSentCt1ReceivedAtom rfl rfl hCc.1 hDisj wt hLinked
    (fun ab wtVal hab0 hwt_tr hbs62 hphys hslots =>
      wp_uc1_entry deps _ { tlsBase := 0#64 } msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
        physAvail slotsAvail (uc_calls deps spqrMergeUnchunked1_ccTable spqrMergeUnchunked1_hints
          2 3 10 11 mergeUnchunkedEkSentCt1ReceivedAtom bufPtrPtr slicePtr dataPtr dq bs)
        ab wt wtVal hab0 hwt_tr hbs_max hbs62 hcan hphys hslots)

/-! ## 5. `Unchunked.Ct1Sent` (`uc2`) -/

private def uc2Meta : UcMeta V1State.Unchunked.Ct1Sent (Bool × Bool × Bool) where
  flexOwn := UcCt1SentFlexOwn
  pbOwn := UnchunkedCt1SentPBOwn
  toOwn := ucCt1SentFlexOwn_to_own
  mf := V1State.Unchunked.Ct1Sent.mergeField
  sc := ucCt1SentStepCanon
  hmf := protoPrefixStep_unchunked_ct1Sent_mergeField

private theorem uc2_open_epoch (f : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜∀ v, (ptsToU64 (p + 0x78#64) .full v ∗ R) ⊢
          UcCt1SentFlexOwn f block p { m with epoch := v }⌝ ∗
        ptsToU64 (p + 0x78#64) .full m.epoch ∗ R := by
  simp only [UcCt1SentFlexOwn]
  refine pull_pure fun hb => sepExists_right (MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
    MaybeZeroCapByteVecOwn f.2.1 block (p + 24#64) m.es ∗
    MaybeZeroCapByteVecOwn f.2.2 block (p + 48#64) m.ct1 ∗
    OptProtoAuthenticatorOwn block (p + 72#64) .full m.auth)
    (sepPure_right (fun _ => sepPure_right hb (by sep_perm)) (by sep_perm))

private theorem uc2_open_auth (f : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ a, (ProtoAuthenticatorOwn block (p + 0x48#64) .full a ∗ R) ⊢
          UcCt1SentFlexOwn f block p { m with auth := some a }) ∧
         (∀ a, (ProtoAuthenticatorOwn block (p + 0x48#64) .full a ∗ R) ⊢
          UnchunkedCt1SentPBOwn block p .full { m with auth := some a })⌝ ∗
        OptProtoAuthenticatorOwn block (p + 0x48#64) .full m.auth ∗ R := by
  simp only [UcCt1SentFlexOwn]
  refine pull_pure fun hb => sepExists_right (MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
    MaybeZeroCapByteVecOwn f.2.1 block (p + 24#64) m.es ∗
    MaybeZeroCapByteVecOwn f.2.2 block (p + 48#64) m.ct1 ∗ ptsToU64 (p + 120#64) .full m.epoch)
    (sepPure_right ⟨fun _ => by simp only [OptProtoAuthenticatorOwn]; exact sepPure_right hb (by sep_perm),
      fun a => by
        simp only [UnchunkedCt1SentPBOwn, OptProtoAuthenticatorOwn]
        refine sepPure_right hb ?_
        refine (by sep_perm : _ ⊢ MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
          MaybeZeroCapByteVecOwn f.2.1 block (p + 24#64) m.es ∗
          MaybeZeroCapByteVecOwn f.2.2 block (p + 48#64) m.ct1 ∗
          ProtoAuthenticatorOwn block (p + 72#64) .full a ∗
          ptsToU64 (p + 120#64) .full m.epoch).trans ?_
        exact AtomSep.sepConj_mono (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)
          (AtomSep.sepConj_mono (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)
            (sepConj_mono_left (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)))⟩ (by sep_perm))

private theorem uc2_open_hdr (f : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ nb, (SpqrByteVecOwn block p .full nb ∗ R) ⊢
          UcCt1SentFlexOwn (false, f.2.1, f.2.2) block p { m with hdr := nb }) ∧
         ((SpqrByteVecOwn block p .full m.hdr ∗ R) ⊢ UnchunkedCt1SentPBOwn block p .full m)⌝ ∗
        MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗ R := by
  simp only [UcCt1SentFlexOwn]
  refine pull_pure fun hb => sepExists_right (MaybeZeroCapByteVecOwn f.2.1 block (p + 24#64) m.es ∗
    MaybeZeroCapByteVecOwn f.2.2 block (p + 48#64) m.ct1 ∗
    OptProtoAuthenticatorOwn block (p + 72#64) .full m.auth ∗ ptsToU64 (p + 120#64) .full m.epoch)
    (sepPure_right ⟨fun _ => by simp only [MaybeZeroCapByteVecOwn]; exact sepPure_right hb Entails.rfl,
      by simp only [UnchunkedCt1SentPBOwn]
         exact sepPure_right hb (sepConj_mono_right (AtomSep.sepConj_mono
           (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)
           (sepConj_mono_left (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _))))⟩ (by sep_perm))

private theorem uc2_open_es (f : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ nb, (SpqrByteVecOwn block (p + 0x18#64) .full nb ∗ R) ⊢
          UcCt1SentFlexOwn (f.1, false, f.2.2) block p { m with es := nb }) ∧
         ((SpqrByteVecOwn block (p + 0x18#64) .full m.es ∗ R) ⊢ UnchunkedCt1SentPBOwn block p .full m)⌝ ∗
        MaybeZeroCapByteVecOwn f.2.1 block (p + 0x18#64) m.es ∗ R := by
  simp only [UcCt1SentFlexOwn]
  refine pull_pure fun hb => sepExists_right (MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
    MaybeZeroCapByteVecOwn f.2.2 block (p + 48#64) m.ct1 ∗
    OptProtoAuthenticatorOwn block (p + 72#64) .full m.auth ∗ ptsToU64 (p + 120#64) .full m.epoch)
    (sepPure_right ⟨fun _ => by
        simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
        exact sepPure_right hb (by sep_perm),
      by simp only [UnchunkedCt1SentPBOwn]
         refine sepPure_right hb ?_
         refine (by sep_perm : _ ⊢ MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
           SpqrByteVecOwn block (p + 24#64) .full m.es ∗
           MaybeZeroCapByteVecOwn f.2.2 block (p + 48#64) m.ct1 ∗
           OptProtoAuthenticatorOwn block (p + 72#64) .full m.auth ∗
           ptsToU64 (p + 120#64) .full m.epoch).trans ?_
         exact AtomSep.sepConj_mono (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)
           (sepConj_mono_right (sepConj_mono_left (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)))⟩
      (by sep_perm))

private theorem uc2_open_ct1 (f : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ nb, (SpqrByteVecOwn block (p + 0x30#64) .full nb ∗ R) ⊢
          UcCt1SentFlexOwn (f.1, f.2.1, false) block p { m with ct1 := nb }) ∧
         ((SpqrByteVecOwn block (p + 0x30#64) .full m.ct1 ∗ R) ⊢ UnchunkedCt1SentPBOwn block p .full m)⌝ ∗
        MaybeZeroCapByteVecOwn f.2.2 block (p + 0x30#64) m.ct1 ∗ R := by
  simp only [UcCt1SentFlexOwn]
  refine pull_pure fun hb => sepExists_right (MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
    MaybeZeroCapByteVecOwn f.2.1 block (p + 24#64) m.es ∗
    OptProtoAuthenticatorOwn block (p + 72#64) .full m.auth ∗ ptsToU64 (p + 120#64) .full m.epoch)
    (sepPure_right ⟨fun _ => by
        simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
        exact sepPure_right hb (by sep_perm),
      by simp only [UnchunkedCt1SentPBOwn]
         refine sepPure_right hb ?_
         refine (by sep_perm : _ ⊢ MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
           MaybeZeroCapByteVecOwn f.2.1 block (p + 24#64) m.es ∗
           SpqrByteVecOwn block (p + 48#64) .full m.ct1 ∗
           OptProtoAuthenticatorOwn block (p + 72#64) .full m.auth ∗
           ptsToU64 (p + 120#64) .full m.epoch).trans ?_
         exact AtomSep.sepConj_mono (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _)
           (sepConj_mono_left (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _))⟩ (by sep_perm))

section Uc2Proofs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (fr0 : Bool × Bool × Bool) (msg : V1State.Unchunked.Ct1Sent) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat)

private abbrev uc2P : MidProg := ucProg 12 spqrMergeUnchunked2_l2
private abbrev uc2C (ab : AllocaId → BitVec 64) (wt : WireType) :=
  ucCtx uc2Meta deps uc2P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
    physAvail slotsAvail spqrMergeUnchunked2_l2 ab wt

private theorem wp_uc2_7_ok (ab : AllocaId → BitVec 64) (wt : WireType)
    (mOk : V1State.Unchunked.Ct1Sent) (rem : List (BitVec 8)) (pa sa : Nat)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc2Meta.mf wt msg bs 98 = .ok (mOk, rem))
    (hpa : physAvail - ucPhysNeed uc2Meta deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - ucSlotsNeed uc2Meta deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ UnchunkedCt1SentPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 7
      [.int .w64 0#64] := by
  prog_steps_block
  exact uc_ret_ok uc2Meta deps uc2P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
    physAvail slotsAvail spqrMergeUnchunked2_l2 rfl ab wt mOk rem pa sa hab0 hmm hpa hsa

private theorem wp_uc2_7_err (ab : AllocaId → BitVec 64) (wt : WireType)
    (mErr : V1State.Unchunked.Ct1Sent) (boxPtr : BitVec 64) (k pa sa : Nat)
    (e : DecodeErr) (hk : k ≤ 2) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc2Meta.mf wt msg bs 98 = .error e)
    (hpa : physAvail - ucPhysNeed uc2Meta deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - ucSlotsNeed uc2Meta deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ UnchunkedCt1SentPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
    (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 7
      [.int .w64 boxPtr] := by
  prog_steps_block
  exact uc_ret_err uc2Meta deps uc2P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
    physAvail slotsAvail spqrMergeUnchunked2_l2 rfl ab wt mErr boxPtr k pa sa e hk hab0 hmm hpa hsa

private theorem wp_uc2_6_sub (hCalls : UcCalls deps ext 3 2 11 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.Ct1Sent) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc2Meta.mf wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - ucPhysNeed uc2Meta deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - ucSlotsNeed uc2Meta deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      UnchunkedCt1SentPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 6 [] := by
  have heP := deps.errPhys_bounds.1; have heS := deps.errSlots_bounds.1
  prog_steps_block
  refine uc_err6_call uc2Meta deps uc2P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq bs hCalls rfl
    ab hlin mErr cur k hk tailBs ht pa sa hab0 hp_e hs_e rfl fun boxPtr => ?_
  prog_steps_block; prog_steps_block
  refine (by sep_perm : _ ⊢ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ _).trans ?_
  refine (sepConj_mono_left (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs cur)).trans
    (elim_bupd_l ?_)
  exact (by sep_perm : _ ⊢ _).trans (uc_ret_err uc2Meta deps uc2P ext cfg msgPtr bufPtrPtr slicePtr
    dataPtr dq fr0 msg bs physAvail slotsAvail spqrMergeUnchunked2_l2 rfl ab wt mErr boxPtr 2
    (pa - prostErrStepPhys) (sa - prostErrStepSlots) e (le_refl _) hab0 hmm (by omega) (by omega))

private theorem wp_uc2_4_sub (hCalls : UcCalls deps ext 3 2 11 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.Ct1Sent) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc2Meta.mf wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - ucPhysNeed uc2Meta deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - ucSlotsNeed uc2Meta deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      UnchunkedCt1SentPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 4
      [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  prog_steps_block
  exact (by sep_perm : _ ⊢ _).trans (wp_uc2_6_sub deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
    fr0 msg bs physAvail slotsAvail hCalls ab hlin wt mErr cur k hk tailBs ht pa sa e hab0 hmm
    hp_e hs_e hpa' hsa')

private theorem wp_uc2_4_nil (hCalls : UcCalls deps ext 3 2 11 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.Ct1Sent) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc2Meta.mf wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - ucPhysNeed uc2Meta deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - ucSlotsNeed uc2Meta deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsToUninit (ab 0) 48 ∗ UnchunkedCt1SentPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 4
      [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] :=
  ((sepConj_mono_left ((uninit_48_split_8_40 (ab 0)).trans (sepConj_mono_right (ptsTo_nil_uninit40 (ab 0))))).trans
    (by sep_perm : _ ⊢ _)).trans (wp_uc2_4_sub deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
      fr0 msg bs physAvail slotsAvail hCalls ab hlin wt mErr cur k hk [] (by decide) pa sa e hab0
      hmm hp_e hs_e hpa' hsa')

private theorem wp_uc2_50 (hCalls : UcCalls deps ext 3 2 11 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.Ct1Sent) (boxPtr mStr mLen fStr fLen : BitVec 64) (k pa sa : Nat)
    (e : DecodeErr) (hk : k ≤ 1) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc2Meta.mf wt msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - ucPhysNeed uc2Meta deps fr0 msg bs wt ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - ucSlotsNeed uc2Meta deps fr0 msg bs wt ≤ sa - prostErrStepSlots)
    {C : SepProp} (hCurs : C ⊢ |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16)) :
    (ptsToU64 (ab 0) .full boxPtr ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      UnchunkedCt1SentPBOwn block msgPtr .full mErr ∗ C ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
    (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 50
      [.int .w64 (ab 0), .int .w64 mStr, .int .w64 mLen, .int .w64 fStr, .int .w64 fLen] := by
  prog_steps_block
  refine uc_push_call uc2Meta deps uc2P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq bs hCalls rfl
    ab hlin mErr boxPtr mStr mLen fStr fLen k pa sa hk hp_s hs_s rfl fun pa' sa' hpa1 hsa1 => ?_
  prog_steps_block; prog_steps_block
  refine (by sep_perm : _ ⊢ (ptsToU64 (ab 0) .full boxPtr ∗ ptsToUninit (ab 0 + 8#64) 40) ∗ _).trans ?_
  refine (sepConj_mono_left (ptsToU64_40_to_uninit48 (ab 0) boxPtr)).trans (elim_bupd_l ?_)
  refine (by sep_perm : _ ⊢ C ∗ _).trans ((sepConj_mono_left hCurs).trans (elim_bupd_l ?_))
  exact (by sep_perm : _ ⊢ _).trans (uc_ret_err uc2Meta deps uc2P ext cfg msgPtr bufPtrPtr slicePtr
    dataPtr dq fr0 msg bs physAvail slotsAvail spqrMergeUnchunked2_l2 rfl ab wt mErr boxPtr
    (k + 1) pa' sa' e (by omega) hab0 hmm (le_trans hpa' (by omega)) (le_trans hsa' (by omega)))

private theorem wp_uc2_push (hCalls : UcCalls deps ext 3 2 11 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.Ct1Sent) (boxPtr : BitVec 64) (k pa sa : Nat)
    (e : DecodeErr) (hk : k ≤ 1) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage uc2Meta.mf wt msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - ucPhysNeed uc2Meta deps fr0 msg bs wt ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - ucSlotsNeed uc2Meta deps fr0 msg bs wt ≤ sa - prostErrStepSlots)
    {C : SepProp} (hCurs : C ⊢ |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16))
    (bid : BlockId) (hbid : bid = 44 ∨ bid = 45 ∨ bid = 46 ∨ bid = 47 ∨ bid = 49) :
    (ptsToUninit (ab 0) 48 ∗ UnchunkedCt1SentPBOwn block msgPtr .full mErr ∗
      C ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
    (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk bid
      [.int .w64 boxPtr] := by
  refine (sepConj_mono_left (uninit_48_split_8_40 (ab 0))).trans ?_
  rcases hbid with rfl | rfl | rfl | rfl | rfl
  · prog_steps_block; rw [val_encodeLE_w64]; change (ptsToU64 (ab 0) .full boxPtr ∗ _) ⊢ _
    exact (by sep_perm : _ ⊢ _).trans (wp_uc2_50 deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
      fr0 msg bs physAvail slotsAvail hCalls ab hlin wt mErr boxPtr _ _ _ _ k pa sa e hk hab0 hmm
      hp_s hs_s hpa' hsa' hCurs)
  · prog_steps_block; prog_steps_block; rw [val_encodeLE_w64]; change (ptsToU64 (ab 0) .full boxPtr ∗ _) ⊢ _
    exact (by sep_perm : _ ⊢ _).trans (wp_uc2_50 deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
      fr0 msg bs physAvail slotsAvail hCalls ab hlin wt mErr boxPtr _ _ _ _ k pa sa e hk hab0 hmm
      hp_s hs_s hpa' hsa' hCurs)
  · prog_steps_block; rw [val_encodeLE_w64]; change (ptsToU64 (ab 0) .full boxPtr ∗ _) ⊢ _
    exact (by sep_perm : _ ⊢ _).trans (wp_uc2_50 deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
      fr0 msg bs physAvail slotsAvail hCalls ab hlin wt mErr boxPtr _ _ _ _ k pa sa e hk hab0 hmm
      hp_s hs_s hpa' hsa' hCurs)
  · prog_steps_block; prog_steps_block; rw [val_encodeLE_w64]; change (ptsToU64 (ab 0) .full boxPtr ∗ _) ⊢ _
    exact (by sep_perm : _ ⊢ _).trans (wp_uc2_50 deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
      fr0 msg bs physAvail slotsAvail hCalls ab hlin wt mErr boxPtr _ _ _ _ k pa sa e hk hab0 hmm
      hp_s hs_s hpa' hsa' hCurs)
  · prog_steps_block; rw [val_encodeLE_w64]; change (ptsToU64 (ab 0) .full boxPtr ∗ _) ⊢ _
    exact (by sep_perm : _ ⊢ _).trans (wp_uc2_50 deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
      fr0 msg bs physAvail slotsAvail hCalls ab hlin wt mErr boxPtr _ _ _ _ k pa sa e hk hab0 hmm
      hp_s hs_s hpa' hsa' hCurs)

private theorem wp_uc2_loop (hCalls : UcCalls deps ext 3 2 11 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hbs62 : bs.length < 2 ^ 62) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curF : Bool × Bool × Bool) (curM : V1State.Unchunked.Ct1Sent)
      (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length →
      mergeLoopBin uc2Meta.mf (rest0.length - (rest0.length - len.toNat)) msg rest0
          (rest0.length - len.toNat) 97 =
        mergeLoopBin uc2Meta.mf (cur.length - (rest0.length - len.toNat)) curM cur
          (rest0.length - len.toNat) 97 →
      LoopBudgetU mode uc2Meta.mf uc2Meta.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
        2 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97
        curPhys curSlots →
      (ptsToUninit (ab 0) 48 ∗ UcCt1SentFlexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗
        heap curPhys curSlots) ⊢
      (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
        .lengthDelimited).wpBlk 9
        [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64] := by
  let limit := rest0.length - len.toNat
  have hlim64 : limit < 2 ^ 64 := by omega
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ curF curM cur curPhys curSlots,
      ⌜args = [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 limit), .int .w64 1#64] ∧
        cur.length ≤ fuel ∧ cur.length ≤ rest0.length ∧
        mergeLoopBin uc2Meta.mf (rest0.length - limit) msg rest0 limit 97 =
          mergeLoopBin uc2Meta.mf (cur.length - limit) curM cur limit 97 ∧
        LoopBudgetU mode uc2Meta.mf uc2Meta.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          2 physAvail slotsAvail fr0 msg bs 98 curF curM cur limit 97 curPhys curSlots⌝ ∗
      ptsToUninit (ab 0) 48 ∗ UcCt1SentFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots
  have hLoop : ∀ fuel args, inv fuel args ⊢
      (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
        .lengthDelimited).wpBlk 9 args := by
    dsimp only [MidBlockCtx.wpBlk]
    refine wpBlockTerm_loop_gen
      (A := progArch arm64V4Arch .erased uc2P ext cfg (fun o _ => onExit o)) 9 inv fun fuel args ih => ?_
    dsimp only [inv]
    refine sepExists_left fun curF => sepExists_left fun curM => sepExists_left fun cur =>
      sepExists_left fun curPhys => sepExists_left fun curSlots =>
      pull_pure fun ⟨hargs, hfuel, hcur_le, hloop_eq, hb⟩ => ?_
    subst hargs
    have hcur_bs : cur.length ≤ bs.length := le_trans hcur_le hr0_le
    have hcur_max : cur.length ≤ deps.maxWireLen := le_trans hcur_bs hbs_max
    have hcur64 : cur.length < 2 ^ 64 := by omega
    have mkInv : ∀ nF nM (nc : List (BitVec 8)) np ns, nc.length < cur.length →
        mergeLoopBin uc2Meta.mf (rest0.length - limit) msg rest0 limit 97 =
          mergeLoopBin uc2Meta.mf (nc.length - limit) nM nc limit 97 →
        LoopBudgetU mode uc2Meta.mf uc2Meta.sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          2 physAvail slotsAvail fr0 msg bs 98 nF nM nc limit 97 np ns →
        (ptsToUninit (ab 0) 48 ∗ UcCt1SentFlexOwn nF block msgPtr nM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nc ∗ ptsTo dataPtr dq bs ∗ heap np ns) ⊢
        (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          .lengthDelimited).wpBlk 9 [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
            .int .w64 (BitVec.ofNat 64 limit), .int .w64 1#64] :=
      fun nF nM nc np ns hlt hl' hb' =>
        (sepExists_right nF (sepExists_right nM (sepExists_right nc (sepExists_right np
          (sepExists_right ns (sepPure_right ⟨rfl, le_refl _, by omega, hl', hb'⟩ (by sep_perm))))))).trans
          (ih nc.length _ (by omega))
    refine (by sep_perm : _ ⊢ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ _).trans ?_
    refine (sepConj_mono_left (open_subCursor bufPtrPtr slicePtr dataPtr bs cur)).trans
      (pull_pure_l fun ⟨hsub1, hsub2⟩ => ?_)
    prog_steps_block
    refine (sepConj_mono_left (close_subCursor bufPtrPtr slicePtr dataPtr bs cur hsub1 hsub2)).trans ?_
    prog_branch
    · rename_i hle_bv
      have hle_lim : cur.length ≤ limit := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64,
          Nat.mod_eq_of_lt hlim64, decide_eq_true_eq] at hle_bv; omega
      prog_steps_block; prog_branch
      · rename_i heq_bv
        have heq_lim : cur.length = limit := by
          simp only [beq_iff_eq] at heq_bv
          have := congrArg BitVec.toNat heq_bv
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hlim64] at this
          exact this
        have ⟨hmm, hpa, hsa⟩ := loopU_exit_ok uc2Meta.hmf hdv0 hlen_le heq_lim hloop_eq hb
        prog_steps_block
        refine (sepConj_mono_left (prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0
          cur len.toNat hr0_sub hr0_le hlen_le heq_lim)).trans (pull_pure_l fun _ => ?_)
        refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
          ((sepConj_mono_left (ucCt1SentFlexOwn_to_own curF block msgPtr curM)).trans ?_)
        exact (by sep_perm : _ ⊢ _).trans (wp_uc2_7_ok deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr
          dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited curM (rest0.drop len.toNat)
          curPhys curSlots hab0 hmm hpa hsa)
      · rename_i hne_bv
        have hne_lim : cur.length ≠ limit := by
          simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at hne_bv
          intro heq; apply hne_bv; congr 1
        have ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
          loopU_err_of_eof uc2Meta.hmf hdv0 hlen_le hle_lim hne_lim hloop_eq hb
        prog_steps_block
        refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
          ((sepConj_mono_left (ucCt1SentFlexOwn_to_own curF block msgPtr curM)).trans ?_)
        exact (by sep_perm : _ ⊢ _).trans (wp_uc2_4_nil deps ext cfg msgPtr bufPtrPtr slicePtr
          dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin .lengthDelimited curM cur 8
          (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
    · rename_i hgt_bv
      have hgt : limit < cur.length := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64,
          Nat.mod_eq_of_lt hlim64, Bool.not_eq_true, decide_eq_false_iff_not] at hgt_bv; omega
      have ⟨hvp, hvs⟩ := loopBudgetU_varint_le deps hgt hb
      prog_steps_block
      refine wpProgOps_call_ext_gpr2 (hNone := rfl)
        (hExt := hCalls.dv cur curPhys curSlots hcur_max (loopBudgetU_decode_varint_ok_or_lin hgt hb))
        (xs := [bufPtrPtr]) (hArgs := rfl) (hLen := rfl)
        (F := ptsToUninit (ab 0) 48 ∗ UcCt1SentFlexOwn curF block msgPtr curM)
        ((by sep_perm : _ ⊢ (ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
            ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ∗ _).trans
          (sepConj_mono_left (sepPure_right ⟨rfl, hvp, hvs⟩ Entails.rfl))) ?_
      intro r0 r1
      rcases hdv : decodeVarint cur with e_dv | ⟨keyVal, rest⟩
      · simp only []
        refine pull_exists fun pa' => pull_exists fun sa' => pull_pure_l fun ⟨hr0, hpa1, hsa1⟩ => ?_
        subst hr0
        have hdk_err : (decodeKey cur).toOption = none := by
          simp only [decodeKey, Bind.bind, Except.bind, hdv, Except.toOption]
        have ⟨_, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
          loopU_err_of_dk uc2Meta.hmf hdv0 hlen_le hgt hdk_err hloop_eq hb
        have hveP := deps.errPhys_bounds.2.1; have hveS := deps.errSlots_bounds.2.1
        prog_steps_block
        refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
          ((sepConj_mono_left (ucCt1SentFlexOwn_to_own curF block msgPtr curM)).trans ?_)
        exact (by sep_perm : _ ⊢ _).trans (wp_uc2_7_err deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr
          dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited curM r1 0 pa' sa' e (by decide)
          hab0 hmm (le_trans hpa' (by omega)) (le_trans hsa' (by omega)))
      · simp only []
        refine pull_pure_l fun ⟨hr0, hr1⟩ => ?_; subst hr0; subst r1
        have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv
        have hrest_max : rest.length ≤ deps.maxWireLen := by omega
        have hrest62 : rest.length < 2 ^ 62 := by omega
        prog_steps_block; prog_steps_block; prog_branch
        · rename_i hhi_ne; simp only [bne_iff_ne, ne_eq] at hhi_ne
          have ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
            loopU_err_of_dk uc2Meta.hmf hdv0 hlen_le hgt (decodeKey_err_of_hi32 hdv hhi_ne) hloop_eq hb
          refine (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗ _).trans
            ((sepConj_mono_left (uninit_48_split_8_8_32 (ab 0))).trans ?_)
          refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
            ((sepConj_mono_left (ucCt1SentFlexOwn_to_own curF block msgPtr curM)).trans ?_)
          prog_steps_block; simp only [val_encodeLE_w64]
          have ht8 : (leBytes64 keyVal).length ≤ 40 := by rw [ProofLib.Core.V5.leBytes64_len]; omega
          have hoff : ab 0 + 16#64 = ab 0 + BitVec.ofNat 64 (8 + (leBytes64 keyVal).length) ∧
              32 = 40 - (leBytes64 keyVal).length := by
            rw [ProofLib.Core.V5.leBytes64_len]; exact ⟨by bv_omega, rfl⟩
          rw [hoff.1, hoff.2]
          exact (by sep_perm : _ ⊢ _).trans (wp_uc2_4_sub deps ext cfg msgPtr bufPtrPtr slicePtr
            dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin .lengthDelimited curM rest 4
            (by decide) (leBytes64 keyVal) ht8 curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
        · rename_i hhi_eq; simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hhi_eq
          prog_steps_block; prog_branch
          · rename_i hwt_ge6
            have ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
              loopU_err_of_dk uc2Meta.hmf hdv0 hlen_le hgt
                (decodeKey_err_of_wt_ge6 hdv hhi_eq (wt_not_lt6 (BitVec.ule_iff_le.mp hwt_ge6)))
                hloop_eq hb
            refine (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗ _).trans
              ((sepConj_mono_left (uninit_48_split_8_8_32 (ab 0))).trans ?_)
            refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
              ((sepConj_mono_left (ucCt1SentFlexOwn_to_own curF block msgPtr curM)).trans ?_)
            prog_steps_block; simp only [val_encodeLE_w64]
            have ht8 : (leBytes64 (keyVal &&& 7#64)).length ≤ 40 := by
              rw [ProofLib.Core.V5.leBytes64_len]; omega
            have hoff : ab 0 + 16#64 = ab 0 + BitVec.ofNat 64 (8 + (leBytes64 (keyVal &&& 7#64)).length) ∧
                32 = 40 - (leBytes64 (keyVal &&& 7#64)).length := by
              rw [ProofLib.Core.V5.leBytes64_len]; exact ⟨by bv_omega, rfl⟩
            rw [hoff.1, hoff.2]
            exact (by sep_perm : _ ⊢ _).trans (wp_uc2_4_sub deps ext cfg msgPtr bufPtrPtr slicePtr
              dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin .lengthDelimited curM rest 3
              (by decide) (leBytes64 (keyVal &&& 7#64)) ht8 curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
          · rename_i hwt_lt6_bv
            have hwt_lt6 : (keyVal &&& 7#64).toNat < 6 :=
              wt_lt6 (by rw [← BitVec.ule_iff_le]; exact hwt_lt6_bv)
            prog_steps_block; prog_branch
            · rename_i htag0; simp only [beq_iff_eq] at htag0
              have ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
                loopU_err_of_dk uc2Meta.hmf hdv0 hlen_le hgt
                  (decodeKey_err_of_zero_tag hdv hhi_eq hwt_lt6 htag0) hloop_eq hb
              prog_steps_block
              refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
                ((sepConj_mono_left (ucCt1SentFlexOwn_to_own curF block msgPtr curM)).trans ?_)
              exact (by sep_perm : _ ⊢ _).trans (wp_uc2_4_nil deps ext cfg msgPtr bufPtrPtr slicePtr
                dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin .lengthDelimited curM rest 5
                (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
            · rename_i htag_ne0; simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at htag_ne0
              have ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv hhi_eq hwt_lt6 htag_ne0
              set tag := keyVal.truncate 32 >>> 3
              by_cases ht1 : tag = 1#32
              · prog_steps_block; prog_branch_true by rw [ht1]; decide
                prog_steps_block; prog_branch_true by rw [ht1]; decide
                prog_steps_block; prog_branch
                · rename_i hwt_ne0; simp only [bne_iff_ne, ne_eq] at hwt_ne0
                  refine (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗ _).trans
                    ((sepConj_mono_left (uninit_48_split_8_1_1_38 (ab 0))).trans ?_)
                  refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
                    ((sepConj_mono_left (ucCt1SentFlexOwn_to_own curF block msgPtr curM)).trans ?_)
                  prog_steps_block; simp only [val_encodeLE_w64, val_encodeLE_w8]
                  refine (by sep_perm : _ ⊢ ptsTo (ab 0) .full (leBytes64 9223372036854775814#64) ∗
                    ptsTo (ab 0 + 8#64) .full [(keyVal &&& 7#64).truncate 8] ∗
                    ptsTo (ab 0 + 9#64) .full [0#8] ∗ ptsToUninit (ab 0 + 10#64) 38 ∗
                    UnchunkedCt1SentPBOwn block msgPtr .full curM ∗
                    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
                    ptsTo dataPtr dq bs ∗ heap curPhys curSlots).trans ?_
                  refine uc_u64_badwt_call uc2Meta deps uc2P ext cfg
                    msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls rfl ab
                    rest0 len curF curM cur rest keyVal wt_f curPhys curSlots hab0 hdv0 hlen_le hgt
                    hdk (by rw [ht1]; simp [uc2Meta, V1State.Unchunked.Ct1Sent.mergeField,
                      Bind.bind, Except.bind, mergeUint64_ne rest (wt_ne_varint hwt_tr8 hwt_ne0)])
                    hloop_eq hb rfl fun hlin e boxPtr hmm hp_s hs_s hpa' hsa' => ?_
                  prog_steps_block; dsimp only [uc2Meta]
                  exact (by sep_perm : _ ⊢ _).trans (wp_uc2_push deps ext cfg msgPtr bufPtrPtr
                    slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                    .lengthDelimited curM boxPtr 0 (curPhys - prostErrStepPhys)
                    (curSlots - prostErrStepSlots) e (by omega) hab0 hmm hp_s hs_s hpa' hsa'
                    (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest) 44 (Or.inl rfl))
                · rename_i hwt_eq0; simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hwt_eq0
                  have hwt_v := wt_eq_varint hwt_tr8 hwt_eq0
                  have hdv2_ok : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
                    cases hmode : mode
                    · exact Or.inl rfl
                    · right; subst hmode
                      have ⟨_, _, _, _, _, _, hstep, _, _⟩ :=
                        AutoArm64W1S3Base.loopU_step_canon_info hgt hdk hb
                      rw [ht1, hwt_v] at hstep
                      simp only [uc2Meta, V1State.Unchunked.Ct1Sent.mergeField,
                        beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hstep
                      rcases hdv_e : decodeVarint rest with _ | ⟨v, r⟩
                      · simp [mergeUint64_err hdv_e] at hstep
                      · exact ⟨v, r, rfl⟩
                  prog_steps_block
                  refine wpProgOps_call_ext_gpr2 (hNone := rfl)
                    (hExt := hCalls.dv rest curPhys curSlots hrest_max hdv2_ok)
                    (xs := [bufPtrPtr]) (hArgs := rfl) (hLen := rfl)
                    (F := ptsToUninit (ab 0) 48 ∗ UcCt1SentFlexOwn curF block msgPtr curM)
                    ((by sep_perm : _ ⊢ (ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
                        ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ∗ _).trans
                      (sepConj_mono_left (sepPure_right ⟨rfl, hvp, hvs⟩ Entails.rfl))) ?_
                  intro r0 r1
                  rcases hdv_e : decodeVarint rest with e_dv | ⟨epVal, rest'⟩
                  · simp only []
                    refine pull_exists fun pa' => pull_exists fun sa' =>
                      pull_pure_l fun ⟨hr0, hpa1, hsa1⟩ => ?_; subst hr0
                    have ⟨hlin, e, hmm, hpa_f, hsa_f⟩ := loopU_err_of_field uc2Meta.hmf hdv0 hlen_le
                      hgt hdk (by rw [ht1, hwt_v]; simp [uc2Meta,
                        V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind,
                        mergeUint64_err hdv_e]; rfl) hloop_eq hb
                    have heP := deps.errPhys_bounds; have heS := deps.errSlots_bounds
                    prog_steps_block; prog_steps_block
                    refine (by sep_perm : _ ⊢ ProstDecodeErrOwn block r1 0 ∗ _).trans
                      ((sepConj_mono_left err_ptr_ne_zero).trans (pull_pure_l fun hne0 => ?_))
                    prog_branch_true by simpa using hne0
                    refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
                      ((sepConj_mono_left (ucCt1SentFlexOwn_to_own curF block msgPtr curM)).trans ?_)
                    exact (by sep_perm : _ ⊢ _).trans (wp_uc2_push deps ext cfg msgPtr bufPtrPtr
                      slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                      .lengthDelimited curM r1 0 pa' sa' e (by omega) hab0 hmm (by omega) (by omega)
                      (by dsimp only [ucPhysNeed]; omega) (by dsimp only [ucSlotsNeed]; omega)
                      (bupd_intro _) 44 (Or.inl rfl))
                  · simp only []
                    refine pull_pure_l fun ⟨hr0, hr1⟩ => ?_; subst hr0; subst r1
                    have ⟨hlt_e, _⟩ := decodeVarint_suffix hdv_e
                    have hok_ep : uc2Meta.mf curM tag wt_f rest 97 =
                        .ok ({ curM with epoch := epVal }, rest') := by
                      rw [ht1, hwt_v]; simp [uc2Meta,
                        V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind,
                        mergeUint64_ok hdv_e]
                    have ⟨hloop', hb'⟩ := loopU_ok_of_field uc2Meta.hmf hgt hdk hok_ep
                      (costP := 0) (costS := 0) (nextF := curF) (nextPhys := curPhys)
                      (nextSlots := curSlots) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
                      (fun _ => by rw [ht1, hwt_v]; simp [uc2Meta, ucCt1SentStepCanon])
                      (by omega) (by omega) hloop_eq hb
                    prog_steps_block
                    refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
                      ((sepConj_mono_left (uc2_open_epoch curF block msgPtr curM)).trans
                        (pull_exists fun R => pull_pure_l fun hclose => ?_))
                    prog_steps_block
                    refine (by sep_perm : _ ⊢ (ptsToU64 (msgPtr + 0x78#64) .full epVal ∗ R) ∗ _).trans
                      ((sepConj_mono_left (hclose epVal)).trans ?_)
                    exact (by sep_perm : _ ⊢ _).trans (mkInv curF { curM with epoch := epVal } rest'
                      curPhys curSlots (by omega) hloop' hb')
              · by_cases ht2 : tag = 2#32
                · prog_steps_block; prog_branch_true by rw [ht2]; decide
                  prog_steps_block; prog_branch_false by rw [ht2]; decide
                  prog_steps_block; prog_branch_false by rw [ht2]; decide
                  refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
                    ((sepConj_mono_left (uc2_open_auth curF block msgPtr curM)).trans
                      (pull_exists fun R => pull_pure_l fun ⟨hcloseF, hcloseO⟩ => ?_))
                  have hBlk24 : ∀ (frAuth : Bool × Bool) (auth0 : ProtoAuthenticator),
                      (curM.auth = none → frAuth = (true, true) ∧ auth0 = default) →
                      (∀ a, curM.auth = some a → frAuth = (false, false) ∧ auth0 = a ∧ mode = .linear) →
                      (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn frAuth block (msgPtr + 0x48#64) auth0 ∗ R ∗
                        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
                        heap curPhys curSlots) ⊢
                      (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail
                        slotsAvail ab .lengthDelimited).wpBlk 24
                        [.int .w64 (keyVal &&& 7#64), .int .w64 bufPtrPtr, .int .w64 msgPtr,
                          .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 limit), .int .w64 1#64] := by
                    intro frAuth auth0 hNoneC hSomeC
                    have hAuth0Eq : curM.auth.getD default = auth0 := by
                      cases hma : curM.auth with
                      | none => exact (hNoneC hma).2.symm
                      | some a => exact (hSomeC a hma).2.1.symm
                    prog_steps_block
                    refine uc_auth_call uc2Meta deps uc2P ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
                      fr0 msg bs physAvail slotsAvail hCalls rfl ab rest0 len curF curM cur rest keyVal
                      wt_f curPhys curSlots (msgPtr + 0x48#64) frAuth auth0
                      (fun a => { curM with auth := some a }) R hcloseF hcloseO hdv0 hlen_le hgt
                      hlt_dv hrest_max hrest62 hwt_tr8 hdk
                      (fun e_a herr => by rw [ht2]; simp [uc2Meta,
                        V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind,
                        mergeOptMessage_err (by rw [hAuth0Eq]; exact herr)])
                      (fun s' rest' hok => by rw [ht2]; simp [uc2Meta,
                        V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind,
                        mergeOptMessage_ok (by rw [hAuth0Eq]; exact hok)])
                      (fun hcan f' p s hsc => by
                        rw [ht2] at hsc
                        simp only [uc2Meta, ucCt1SentStepCanon,
                          show (2#32 == 1#32) = false by decide, beq_self_eq_true, ↓reduceIte] at hsc
                        cases hma : curM.auth with
                        | some a => exfalso; have := (hSomeC a hma).2.2; rw [hcan] at this; cases this
                        | none =>
                          have ⟨hfr, ha0⟩ := hNoneC hma
                          rw [hma] at hsc; simp only [Option.isNone_none, ↓reduceIte] at hsc
                          cases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_f
                              (true, true) default rest 97 with
                          | none => rw [hmc] at hsc; cases hsc
                          | some v =>
                            rcases v with ⟨rf, p0, s0⟩; rw [hmc] at hsc; simp only at hsc
                            rcases hsc with ⟨rfl, rfl, rfl⟩; rw [hfr, ha0]; exact ⟨rfl, rf, hmc⟩)
                      hloop_eq hb rfl
                      (fun r0 aErr pa' sa' e hlin hne0 hmm hp_s hs_s hpa' hsa' => by
                        prog_steps_block; prog_branch_true by simpa using hne0
                        dsimp only [uc2Meta]
                        exact (by sep_perm : _ ⊢ _).trans (wp_uc2_push deps ext cfg msgPtr bufPtrPtr
                          slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                          .lengthDelimited { curM with auth := some aErr } r0 1 pa' sa' e (le_refl _)
                          hab0 hmm hp_s hs_s hpa' hsa' (bupd_intro _) 46 (Or.inr (Or.inr (Or.inl rfl)))))
                      (fun a' rest' pa' sa' hlt hloop' hb' => by
                        prog_steps_block; prog_steps_block
                        exact mkInv curF { curM with auth := some a' } rest' pa' sa' hlt hloop' hb')
                  rw [sepConj_assoc]
                  cases hma : curM.auth with
                  | none =>
                    refine (sepConj_mono_left (optAuth_none_open block (msgPtr + 0x48#64))).trans
                      (pull_exists fun t1 => pull_exists fun t2 => pull_exists fun t3 =>
                        pull_exists fun t4 => pull_pure_l fun ⟨h48, _, _, _, _⟩ => ?_)
                    prog_steps_block
                    prog_branch_false by decide
                    have hadd1 : msgPtr + 0x58#64 = msgPtr + 0x48#64 + 16#64 := by bv_omega
                    have hadd2 : msgPtr + 0x68#64 = msgPtr + 0x48#64 + 32#64 := by bv_omega
                    rw [← hadd1, ← hadd2]; prog_steps_block; rw [hadd1, hadd2]
                    refine (by sep_perm : _ ⊢ (ptsTo (msgPtr + 0x48#64) .full (leBytes64 0#64) ∗
                        ptsTo (msgPtr + 0x48#64 + 8#64) .full (leBytes64 1#64) ∗
                        ptsTo (msgPtr + 0x48#64 + 16#64) .full (AsmCore.leBytes128 0#128) ∗
                        ptsTo (msgPtr + 0x48#64 + 32#64) .full (leBytes64 1#64) ∗
                        ptsTo (msgPtr + 0x48#64 + 40#64) .full (leBytes64 0#64)) ∗ _).trans ?_
                    refine (sepConj_mono_left (auth_flex_default_of_stores block (msgPtr + 0x48#64) h48)).trans ?_
                    exact (by sep_perm : _ ⊢ _).trans (hBlk24 (true, true) default
                      (fun _ => ⟨rfl, rfl⟩) (fun _ h => by rw [hma] at h; cases h))
                  | some a =>
                    have hlin_a : mode = .linear :=
                      loopU_step_not_canon hgt hdk (by rw [ht2]; simp [uc2Meta, ucCt1SentStepCanon, hma]) hb
                    refine (sepConj_mono_left (optAuth_some_open_w0 block (msgPtr + 0x48#64) a)).trans
                      (pull_exists fun cap => pull_exists fun Ra => pull_pure_l fun ⟨hcap63, hcloseA⟩ => ?_)
                    prog_steps_block
                    prog_branch_true by simpa using cap_add_one_ne_zero hcap63
                    refine (by sep_perm : _ ⊢ (ptsToU64 (msgPtr + 0x48#64) .full _ ∗ Ra) ∗ _).trans
                      ((sepConj_mono_left hcloseA).trans ?_)
                    exact (by sep_perm : _ ⊢ _).trans (hBlk24 (false, false) a
                      (fun h => by rw [hma] at h; cases h)
                      (fun _ h => by rw [hma] at h; cases h; exact ⟨rfl, rfl, hlin_a⟩))
                · by_cases ht3 : tag = 3#32
                  · prog_steps_block; prog_branch_false by rw [ht3]; decide
                    prog_steps_block; prog_branch_true by rw [ht3]; decide
                    refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
                      ((sepConj_mono_left (uc2_open_hdr curF block msgPtr curM)).trans
                        (pull_exists fun R => pull_pure_l fun ⟨hcloseF, hcloseO⟩ => ?_))
                    prog_steps_block
                    refine (by sep_perm : _ ⊢ _).trans (uc_bytes_call uc2Meta deps uc2P ext cfg
                      msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls
                      rfl ab rest0 len curF (false, curF.2.1, curF.2.2) curM cur rest keyVal wt_f
                      curPhys curSlots msgPtr curF.1 curM.hdr (fun nb => { curM with hdr := nb }) R
                      hcloseF hcloseO hdv0 hlen_le hgt hlt_dv hrest_max hrest62 hwt_tr8 hdk
                      (by rw [ht3]; simp [uc2Meta, ucCt1SentStepCanon])
                      (fun _ hmb => by rw [ht3]; simp [uc2Meta,
                        V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb])
                      (fun _ _ hmb => by rw [ht3]; simp [uc2Meta,
                        V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb])
                      hloop_eq hb rfl
                      (fun r0 pa' sa' e hlin hne0 hmm hp_s hs_s hpa' hsa' => by
                        prog_steps_block; prog_branch_true by simpa using hne0
                        dsimp only [uc2Meta]
                        exact (by sep_perm : _ ⊢ _).trans (wp_uc2_push deps ext cfg msgPtr bufPtrPtr
                          slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                          .lengthDelimited curM r0 0 pa' sa' e (by omega) hab0 hmm hp_s hs_s hpa'
                          hsa' (bupd_intro _) 47 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                      (fun nb rest' pa' sa' hlt hloop' hb' => by
                        prog_steps_block; prog_steps_block
                        exact mkInv (false, curF.2.1, curF.2.2) { curM with hdr := nb } rest' pa'
                          sa' hlt hloop' hb'))
                  · by_cases ht4 : tag = 4#32
                    · prog_steps_block; prog_branch_false by rw [ht4]; decide
                      prog_steps_block; prog_branch_false by rw [ht4]; decide
                      prog_steps_block; prog_branch_true by rw [ht4]; decide
                      refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
                        ((sepConj_mono_left (uc2_open_es curF block msgPtr curM)).trans
                          (pull_exists fun R => pull_pure_l fun ⟨hcloseF, hcloseO⟩ => ?_))
                      prog_steps_block
                      refine (by sep_perm : _ ⊢ _).trans (uc_bytes_call uc2Meta deps uc2P ext cfg
                        msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls
                        rfl ab rest0 len curF (curF.1, false, curF.2.2) curM cur rest keyVal wt_f
                        curPhys curSlots (msgPtr + 0x18#64) curF.2.1 curM.es
                        (fun nb => { curM with es := nb }) R hcloseF hcloseO hdv0 hlen_le hgt hlt_dv
                        hrest_max hrest62 hwt_tr8 hdk
                        (by rw [ht4]; simp [uc2Meta, ucCt1SentStepCanon])
                        (fun _ hmb => by rw [ht4]; simp [uc2Meta,
                          V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb])
                        (fun _ _ hmb => by rw [ht4]; simp [uc2Meta,
                          V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb])
                        hloop_eq hb rfl
                        (fun r0 pa' sa' e hlin hne0 hmm hp_s hs_s hpa' hsa' => by
                          prog_steps_block; prog_branch_true by simpa using hne0
                          dsimp only [uc2Meta]
                          exact (by sep_perm : _ ⊢ _).trans (wp_uc2_push deps ext cfg msgPtr bufPtrPtr
                            slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                            .lengthDelimited curM r0 0 pa' sa' e (by omega) hab0 hmm hp_s hs_s hpa'
                            hsa' (bupd_intro _) 49 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
                        (fun nb rest' pa' sa' hlt hloop' hb' => by
                          prog_steps_block; prog_steps_block
                          exact mkInv (curF.1, false, curF.2.2) { curM with es := nb } rest' pa'
                            sa' hlt hloop' hb'))
                    · by_cases ht5 : tag = 5#32
                      · prog_steps_block; prog_branch_false by rw [ht5]; decide
                        prog_steps_block; prog_branch_false by rw [ht5]; decide
                        prog_steps_block; prog_branch_false by rw [ht5]; decide
                        prog_steps_block; prog_branch_false by rw [ht5]; decide
                        refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn curF block msgPtr curM ∗ _).trans
                          ((sepConj_mono_left (uc2_open_ct1 curF block msgPtr curM)).trans
                            (pull_exists fun R => pull_pure_l fun ⟨hcloseF, hcloseO⟩ => ?_))
                        prog_steps_block
                        refine (by sep_perm : _ ⊢ _).trans (uc_bytes_call uc2Meta deps uc2P ext cfg
                          msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls
                          rfl ab rest0 len curF (curF.1, curF.2.1, false) curM cur rest keyVal wt_f
                          curPhys curSlots (msgPtr + 0x30#64) curF.2.2 curM.ct1
                          (fun nb => { curM with ct1 := nb }) R hcloseF hcloseO hdv0 hlen_le hgt hlt_dv
                          hrest_max hrest62 hwt_tr8 hdk
                          (by rw [ht5]; simp [uc2Meta, ucCt1SentStepCanon])
                          (fun _ hmb => by rw [ht5]; simp [uc2Meta,
                            V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb])
                          (fun _ _ hmb => by rw [ht5]; simp [uc2Meta,
                            V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb])
                          hloop_eq hb rfl
                          (fun r0 pa' sa' e hlin hne0 hmm hp_s hs_s hpa' hsa' => by
                            prog_steps_block; prog_branch_true by simpa using hne0
                            dsimp only [uc2Meta]
                            exact (by sep_perm : _ ⊢ _).trans (wp_uc2_push deps ext cfg msgPtr bufPtrPtr
                              slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab hlin
                              .lengthDelimited curM r0 0 pa' sa' e (by omega) hab0 hmm hp_s hs_s hpa'
                              hsa' (bupd_intro _) 45 (Or.inr (Or.inl rfl))))
                          (fun nb rest' pa' sa' hlt hloop' hb' => by
                            prog_steps_block; prog_steps_block
                            exact mkInv (curF.1, curF.2.1, false) { curM with ct1 := nb } rest' pa'
                              sa' hlt hloop' hb'))
                      · have hlin_s : mode = .linear :=
                          loopU_step_not_canon hgt hdk
                            (by simp [uc2Meta, ucCt1SentStepCanon, ht1, ht2, ht3, ht4, ht5]) hb
                        have hSkip34 : (ptsToUninit (ab 0) 48 ∗ UcCt1SentFlexOwn curF block msgPtr curM ∗
                            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
                            heap curPhys curSlots) ⊢
                          (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail
                            slotsAvail ab .lengthDelimited).wpBlk 34
                            [.int .w64 (keyVal &&& 7#64), .int .w64 (tag.zeroExtend 64),
                              .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
                              .int .w64 (BitVec.ofNat 64 limit), .int .w64 1#64] := by
                          prog_steps_block
                          refine uc_skip_call uc2Meta deps uc2P ext cfg msgPtr bufPtrPtr slicePtr
                            dataPtr dq fr0 msg bs physAvail slotsAvail hCalls rfl ab rest0 len curF
                            curM cur rest keyVal wt_f curPhys curSlots hlin_s hdv0 hlen_le hgt hlt_dv
                            hrest_max hwt_tr8 hdk
                            (fun _ hsk => by simp [uc2Meta,
                              V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind,
                              ht1, ht2, ht3, ht4, ht5, hsk])
                            (fun _ hsk => by simp [uc2Meta,
                              V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind,
                              ht1, ht2, ht3, ht4, ht5, hsk])
                            hloop_eq hb rfl
                            (fun r0 pa' sa' e hne0 hmm hpa' hsa' => by
                              prog_steps_block; prog_branch_false by simpa using hne0
                              prog_steps_block; dsimp only [uc2Meta]
                              exact wp_uc2_7_err deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq
                                fr0 msg bs physAvail slotsAvail ab .lengthDelimited curM r0 0 pa' sa'
                                e (by decide) hab0 hmm hpa' hsa')
                            (fun rest' hlt hloop' hb' => by
                              prog_steps_block; exact mkInv curF curM rest' curPhys curSlots hlt hloop' hb')
                        prog_steps_block; prog_branch
                        prog_steps_block; prog_branch_false by simp [ht3]
                        prog_steps_block; prog_branch_false by simp [ht4]
                        prog_steps_block; prog_branch_true by simp [ht5]
                        exact (by sep_perm : _ ⊢ _).trans hSkip34
  intro fuel curF curM cur curPhys curSlots hfuel hcur_le hloop_eq hb
  exact (sepExists_right curF (sepExists_right curM (sepExists_right cur (sepExists_right curPhys
    (sepExists_right curSlots (sepPure_right ⟨rfl, hfuel, hcur_le, hloop_eq, hb⟩ Entails.rfl)))))).trans
    (hLoop fuel _)

private theorem wp_uc2_entry (hCalls : UcCalls deps ext 3 2 11 bufPtrPtr slicePtr dataPtr dq bs)
    (ab : AllocaId → BitVec 64) (wt : WireType) (wtVal : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hwt_tr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hbs62 : bs.length < 2 ^ 62)
    (hcan : mode = .canon → (mergeMsgCanon uc2Meta.mf uc2Meta.sc wt fr0 msg bs 98).isSome = true)
    (hphys : ucPhysNeed uc2Meta deps fr0 msg bs wt ≤ physAvail)
    (hslots : ucSlotsNeed uc2Meta deps fr0 msg bs wt ≤ slotsAvail) :
    (ptsToUninit (ab 0) 48 ∗ UcCt1SentFlexOwn fr0 block msgPtr msg ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail) ⊢
    (uc2C deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 0
      [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr] := by
  refine (by sep_perm : _ ⊢ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ _).trans
    ((sepConj_mono_left (prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs)).trans ?_)
  prog_steps_block; prog_branch
  · rename_i hwt_ne; simp only [bne_iff_ne, ne_eq] at hwt_ne
    have hne_ld := wt_ne_ld hwt_tr hwt_ne
    have hlin := entry_err_wt_is_linear (depth' := 97) hne_ld hcan; subst hlin
    have ⟨e, hmm⟩ := mergeMessage_of_bin_none (m := msg) (bs := bs) (wt := wt) (depth' := 97)
      uc2Meta.hmf (by cases wt <;> simp_all [mergeMessageBin])
    have hneedP : deps.errPhys ≤ ucPhysNeed uc2Meta deps fr0 msg bs wt := by
      simp [ucPhysNeed, msgPhysNeedU, ProtoMergeBase.mergePhysNeed, hmm]; omega
    have hneedS : deps.errSlots ≤ ucSlotsNeed uc2Meta deps fr0 msg bs wt := by
      simp [ucSlotsNeed, msgSlotsNeedU, ProtoMergeBase.mergeSlotsNeed, ProtoMergeBase.mergePhysNeed, hmm]; omega
    refine (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗ _).trans
      ((sepConj_mono_left (uninit_48_split_8_2_38 (ab 0))).trans ?_)
    refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn fr0 block msgPtr msg ∗ _).trans
      ((sepConj_mono_left (ucCt1SentFlexOwn_to_own fr0 block msgPtr msg)).trans ?_)
    prog_steps_block; rw [val_encodeLE_w64, val_encodeLE_w16, leBytes16_insert_ld]
    have ht2 : ([wtVal.truncate 8, 2#8] : List (BitVec 8)).length ≤ 40 := by simp
    have hoff : ab 0 + 10#64 = ab 0 + BitVec.ofNat 64 (8 + ([wtVal.truncate 8, 2#8] : List (BitVec 8)).length) ∧
        38 = 40 - ([wtVal.truncate 8, 2#8] : List (BitVec 8)).length := ⟨by simp, rfl⟩
    rw [hoff.1, hoff.2]
    exact (by sep_perm : _ ⊢ _).trans (wp_uc2_6_sub deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr
      dq fr0 msg bs physAvail slotsAvail hCalls ab rfl wt msg bs 6 (by decide)
      [wtVal.truncate 8, 2#8] ht2 physAvail slotsAvail e hab0 hmm (le_trans hneedP hphys)
      (le_trans hneedS hslots) (Nat.sub_le_sub_left hneedP physAvail)
      (Nat.sub_le_sub_left hneedS slotsAvail))
  · rename_i hwt_eq; simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hwt_eq
    have hld := wt_eq_ld hwt_tr hwt_eq; subst hld
    have ⟨hvp, hvs⟩ := need_ge_varint_u deps (by omega) hphys hslots
    prog_steps_block
    refine wpProgOps_call_ext_gpr2 (hNone := rfl)
      (hExt := hCalls.dv bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin (depth' := 97) hcan))
      (xs := [bufPtrPtr]) (hArgs := rfl) (hLen := rfl)
      (F := ptsToUninit (ab 0) 48 ∗ UcCt1SentFlexOwn fr0 block msgPtr msg)
      ((by sep_perm : _ ⊢ (ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs bs ∗
          ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ∗ _).trans
        (sepConj_mono_left (sepPure_right ⟨rfl, hvp, hvs⟩ Entails.rfl))) ?_
    intro r0 r1
    rcases hdv0 : decodeVarint bs with e_dv | ⟨len, rest0⟩
    · simp only []
      refine pull_exists fun pa' => pull_exists fun sa' => pull_pure_l fun ⟨hr0, hpa1, hsa1⟩ => ?_
      subst hr0
      have hlin := entry_err_dv_is_linear (depth' := 97) hdv0 hcan; subst hlin
      have ⟨e, hmm⟩ := mergeMessage_of_bin_none (m := msg) (bs := bs) (wt := .lengthDelimited)
        (depth' := 97) uc2Meta.hmf (by unfold mergeMessageBin; simp [hdv0, Except.toOption])
      have hveP := deps.errPhys_bounds.2.1; have hveS := deps.errSlots_bounds.2.1
      have hneedP : deps.errPhys ≤ ucPhysNeed uc2Meta deps fr0 msg bs .lengthDelimited := by
        simp [ucPhysNeed, msgPhysNeedU, ProtoMergeBase.mergePhysNeed, hmm]; omega
      have hneedS : deps.errSlots ≤ ucSlotsNeed uc2Meta deps fr0 msg bs .lengthDelimited := by
        simp [ucSlotsNeed, msgSlotsNeedU, ProtoMergeBase.mergeSlotsNeed, ProtoMergeBase.mergePhysNeed, hmm]; omega
      prog_steps_block
      refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn fr0 block msgPtr msg ∗ _).trans
        ((sepConj_mono_left (ucCt1SentFlexOwn_to_own fr0 block msgPtr msg)).trans ?_)
      exact (by sep_perm : _ ⊢ _).trans (wp_uc2_7_err deps ext cfg msgPtr bufPtrPtr slicePtr dataPtr
        dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited msg r1 0 pa' sa' e (by decide) hab0
        hmm (le_trans (Nat.sub_le_sub_left (le_trans hveP hneedP) physAvail) hpa1)
        (le_trans (Nat.sub_le_sub_left (le_trans hveS hneedS) slotsAvail) hsa1))
    · simp only []
      refine pull_pure_l fun ⟨hr0, hr1⟩ => ?_; subst hr0; subst r1
      have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_le : rest0.length ≤ bs.length := Nat.le_of_lt hlt0
      have hr0_64 : rest0.length < 2 ^ 64 := by omega
      prog_steps_block
      refine (by sep_perm : _ ⊢ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 ∗ _).trans
        ((sepConj_mono_left (open_subCursor bufPtrPtr slicePtr dataPtr bs rest0)).trans
          (pull_pure_l fun ⟨hsub1, hsub2⟩ => ?_))
      prog_steps_block
      refine (sepConj_mono_left (close_subCursor bufPtrPtr slicePtr dataPtr bs rest0 hsub1 hsub2)).trans ?_
      prog_branch
      · rename_i hlen_bv
        have hlen_le : len.toNat ≤ rest0.length := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_64, decide_eq_true_eq] at hlen_bv; omega
        have hb0 := loopBudgetU_init uc2Meta.hmf hdv0 hlen_le hcan hphys hslots
        prog_steps_block; rw [sub_len_bv_u hr0_64 hlen_le]
        exact (by sep_perm : _ ⊢ _).trans (wp_uc2_loop deps ext cfg msgPtr bufPtrPtr slicePtr
          dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab rest0 len hab0 hbs_max hbs62 hdv0
          hr0_sub hr0_le hlen_le rest0.length fr0 msg rest0 physAvail slotsAvail (le_refl _)
          (le_refl _) rfl hb0)
      · rename_i hlen_gt_bv
        have hlen_gt : rest0.length < len.toNat := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_64,
            Bool.not_eq_true, decide_eq_false_iff_not] at hlen_gt_bv; omega
        have hlin := entry_err_len_is_linear (depth' := 97) hdv0 hlen_gt hcan; subst hlin
        have ⟨e, hmm⟩ := mergeMessage_of_bin_none (m := msg) (bs := bs) (wt := .lengthDelimited)
          (depth' := 97) uc2Meta.hmf (by unfold mergeMessageBin; simp [hdv0, Except.toOption, hlen_gt])
        have hneedP : deps.errPhys ≤ ucPhysNeed uc2Meta deps fr0 msg bs .lengthDelimited := by
          simp [ucPhysNeed, msgPhysNeedU, ProtoMergeBase.mergePhysNeed, hmm]; omega
        have hneedS : deps.errSlots ≤ ucSlotsNeed uc2Meta deps fr0 msg bs .lengthDelimited := by
          simp [ucSlotsNeed, msgSlotsNeedU, ProtoMergeBase.mergeSlotsNeed, ProtoMergeBase.mergePhysNeed, hmm]; omega
        prog_steps_block
        refine (by sep_perm : _ ⊢ UcCt1SentFlexOwn fr0 block msgPtr msg ∗ _).trans
          ((sepConj_mono_left (ucCt1SentFlexOwn_to_own fr0 block msgPtr msg)).trans ?_)
        exact (by sep_perm : _ ⊢ _).trans (wp_uc2_4_nil deps ext cfg msgPtr bufPtrPtr slicePtr
          dataPtr dq fr0 msg bs physAvail slotsAvail hCalls ab rfl .lengthDelimited msg rest0 7
          (by decide) physAvail slotsAvail e hab0 hmm (le_trans hneedP hphys)
          (le_trans hneedS hslots) (Nat.sub_le_sub_left hneedP physAvail)
          (Nat.sub_le_sub_left hneedS slotsAvail))

end Uc2Proofs

public theorem merge_unchunked_ct1_sent_unified_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (fr0 : Bool × Bool × Bool) (msg : V1State.Unchunked.Ct1Sent) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon →
      (mergeMsgCanon V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
        wt fr0 msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeUnchunkedCt1SentAtom.id) ctx
      (prostMessageMergeUnifiedSpec
        (fun b p _ u => UcCt1SentFlexOwn fr0 b p u) UnchunkedCt1SentPBOwn
        V1State.Unchunked.Ct1Sent.mergeField heap block wt 98 2
        msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
          deps.stepPhys deps.errPhys 2 wt fr0 msg bs 98)
        (msgSlotsNeedU mode V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
          deps.stepSlots deps.errSlots 2 wt fr0 msg bs 98)
        (deps.stackNeedU 1 5472)) := by
  have hCc : UcCcTableOk spqrMergeUnchunked2_ccTable := by decide +kernel
  have hDisj : UcSymsDisj 3 2 11 12 := by decide
  have hLinked := uc_progLinked deps spqrMergeUnchunked2_ccTable spqrMergeUnchunked2_hints
    spqrMergeUnchunked2_l2 3 2 11 12 mergeUnchunkedCt1SentAtom
    unchunkedCt1SentCallOffs bufPtrPtr slicePtr dataPtr dq bs hCc hDisj rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hcode_auth h_ro_cst8_48 hven hven_auth
    (fun envCtx mcs cs hVen hSL hCa hSy =>
      spqrMergeUnchunked2_lowerSoundWith onExit pl ctx envCtx mcs cs hcode hVen hSL hCa hSy)
  exact uc_top_abiCallOk uc2Meta deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
    physAvail slotsAvail spqrMergeUnchunked2_ccTable spqrMergeUnchunked2_hints
    spqrMergeUnchunked2_l2 3 2 11 12 mergeUnchunkedCt1SentAtom rfl rfl hCc.1 hDisj wt hLinked
    (fun ab wtVal hab0 hwt_tr hbs62 hphys hslots =>
      wp_uc2_entry deps _ { tlsBase := 0#64 } msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
        physAvail slotsAvail (uc_calls deps spqrMergeUnchunked2_ccTable spqrMergeUnchunked2_hints
          3 2 11 12 mergeUnchunkedCt1SentAtom bufPtrPtr slicePtr dataPtr dq bs)
        ab wt wtVal hab0 hwt_tr hbs_max hbs62 hcan hphys hslots)

end LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked
