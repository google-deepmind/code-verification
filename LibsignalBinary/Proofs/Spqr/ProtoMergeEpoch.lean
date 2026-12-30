/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Wire.Prost
import GeneratedLean.VDec.SpqrV5MergeEpochDirDecomp

/-!
# SPQR v1.6.0 `EpochDirection` `prost::encoding::message::merge` V5 Proof (`ProtoMergeEpoch`)

Clean-room ProofLib V5 (`MidProg` + `MidBlockCtx` + `wpProgCall` + `Arm64ProgLinked`) proof of
unified `merge_epoch_direction_unified_atom_ok` and legacy `merge_epoch_direction_atom_ok` for
`EpochDirection` (`depth = 98`, `maxStack = 1`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open AsmCore (leBytes16 leBytes32 leBytes64)
open AtomSep (
  AbiCallOk AbiSpec MachineRegs SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit length_leBytes64
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId CallConvId SymId Val V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidProg wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_gpr
  arm64NoTpidrWith_mono_stackNeed arm64ProgLinked_add arm64ProgLinked_empty
  fnSpecAt_of_abiCallOk_gpr
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (EpochDirectionPB)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey checkWireType skipField mergeUint32 mergeBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin mergeMessageBin protoPrefixStep_epochDirectionPB_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn EpochDirectionPBOwn extProstDecodeErrorFromSym extProstDecodeErrorPushSym
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  ProstBufCursorOwn ProstDecodeErrOwn ProstKindNonOwning prostMessageMergeSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeEpochDirectionAtom decodeVarintAtom skipFieldAtom bytesMergeAtom
  decodeVarint_suffix mergeBytes_suffix skipField_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (
  AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  mergeMessage_of_bin_none prostSubCursorOwn_forget_slice prostSubCursorOwn_finish_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopBudgetU_init loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_exit_ok loopU_err_of_eof loopU_err_of_dk loopU_err_of_field
  loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn EpochDirFlexOwn epochDirFlexOwn_to_own
  prostMessageMergeUnifiedSpec bytesCostP bytesCostS SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok
  sub_bytes_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  spqrProtoCodecDepsToU stackNeedU_varint_le stackNeedU_bytes_le
  need_ge_varint_u loopBudgetU_varint_le entry_err_wt_is_linear entry_dv_ok_or_lin
  entry_err_dv_is_linear entry_err_len_is_linear sub_len_bv_u epochDirStepCanon
)
open GeneratedLean.VDec.SpqrV5MergeEpochDirDecomp (
  spqrMergeEpochDir_cc spqrMergeEpochDir_ccTable spqrMergeEpochDir_hints
  spqrMergeEpochDir_l2 spqrMergeEpochDir_lowerSoundWith
)

@[expose] public def epochDirectionCallOffs : List Nat :=
  [0x2c, 0x6c, 0x94, 0xb0, 0xf4, 0x10c, 0x124, 0x1fc, 0x224]

private abbrev edSelfSym : SymId := 9

private def edProg : MidProg :=
  MidProg.add MidProg.empty edSelfSym
    { fn := spqrMergeEpochDir_l2
      cc := 0
      abPred := FrameChunksAbLayout spqrMergeEpochDir_hints.frameSize spqrMergeEpochDir_hints.chunks }

private def edSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decodeVarintAtom.id
  | 1 => pl.symAddr extProstDecodeErrorFromSym
  | 2 => pl.atomAddr skipFieldAtom.id
  | 3 => pl.atomAddr bytesMergeAtom.id
  | 4 => pl.atomAddr { unit := "spqr", idx := 344 }
  | 5 => pl.atomAddr { unit := "spqr", idx := 761 }
  | 6 => pl.atomAddr { unit := "spqr", idx := 760 }
  | 7 => pl.atomAddr { unit := "spqr", idx := 345 }
  | 8 => pl.symAddr extProstDecodeErrorPushSym
  | 9 => pl.atomAddr mergeEpochDirectionAtom.id
  | _ => 0#64

/-! ### Pure bitvector & separation-logic helpers -/

private theorem sep_exists_intro {α : Type} {Φ : α → SepProp} {P : SepProp} (x : α)
    (h : P ⊢ Φ x) : P ⊢ ∃ₛ a, Φ a :=
  Entails.trans h (AtomSep.sepExists_intro Φ x)

private theorem sep_elim_bupd_l {A F Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ F) ⊢ Q) : ((|==> A) ∗ F) ⊢ Q :=
  Entails.trans (AtomSep.bupd_frame_r A F) (Entails.trans (AtomSep.bupd_mono h) hE.elim_bupd)

private theorem sep_elim_exists_l {α : Type} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (Φ x ∗ F) ⊢ Q) : ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by
  v5_ipm_unpack; exact h _

private theorem sep_elim_pure_l {P : Prop} {A F Q : SepProp}
    (h : P → (A ∗ F) ⊢ Q) : ((⌜P⌝ ∗ A) ∗ F) ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (AtomSep.pure_sepConj_elim_left h)

private theorem ed_errKind_tail_ok (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8))
    (ht : tailBs.length ≤ 40) :
    let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
    init.length ≤ 48 ∧ 8 ≤ init.length ∧ ProstKindNonOwning init := by
  dsimp only
  have hl : (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)).length = 8 := length_leBytes64 _
  refine ⟨by simp [hl]; omega, by simp [hl], k, hk, ?_⟩
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem ed_err_ptr_ne_zero {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {k : Nat} :
    ProstDecodeErrOwn block p k ⊢ ⌜p ≠ 0#64⌝ ∗ ProstDecodeErrOwn block p k := by
  unfold ProstDecodeErrOwn
  refine AtomSep.sepExists_elim fun kb => AtomSep.sepExists_elim fun sc =>
    AtomSep.sepExists_elim fun es => AtomSep.pure_sepConj_elim_left fun hp => ?_
  refine AtomSep.pure_sepConj_intro_left hp.1 ?_
  exact sep_exists_intro kb (sep_exists_intro sc (sep_exists_intro es
    (AtomSep.pure_sepConj_intro_left hp (Entails.refl _))))

private theorem ed_wt_trunc_and (wtVal : BitVec 64) :
    (wtVal.truncate 32 &&& 0xff#32) = (wtVal.truncate 8).zeroExtend 32 := by bv_solve

private theorem ed_wt_ne_ld {wt : WireType} {wtVal : BitVec 64}
    (hwt : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hne : (wtVal.truncate 32 &&& 0xff#32) ≠ 2#32) : wt ≠ .lengthDelimited := by
  intro h; subst h; apply hne
  have h8 : wtVal.truncate 8 = 2#8 := by simpa [WireType.toU32] using hwt
  rw [ed_wt_trunc_and, h8]; rfl

private theorem ed_wt_eq_ld {wt : WireType} {wtVal : BitVec 64}
    (hwt : wtVal.truncate 8 = wt.toU32.truncate 8)
    (heq : (wtVal.truncate 32 &&& 0xff#32) = 2#32) : wt = .lengthDelimited := by
  have h8 : wtVal.truncate 8 = 2#8 := by have h := (ed_wt_trunc_and wtVal).symm.trans heq; bv_solve
  rw [hwt] at h8; cases wt <;> simp [WireType.toU32] at h8 ⊢

private theorem ed_wt_eq0 {wt : WireType} {kv : BitVec 64}
    (htr : wt.toU32.truncate 8 = (kv &&& 7#64).truncate 8) (h0 : (kv &&& 7#64) = 0#64) :
    wt = .varint := by
  rw [h0] at htr; cases wt <;> simp [WireType.toU32] at htr ⊢

private theorem ed_wt_ne0 {wt : WireType} {kv : BitVec 64}
    (htr : wt.toU32.truncate 8 = (kv &&& 7#64).truncate 8) (hne : (kv &&& 7#64) ≠ 0#64) :
    wt ≠ .varint := by
  intro h; subst h; apply hne
  have h8 : (kv &&& 7#64).truncate 8 = 0#8 := by simpa [WireType.toU32] using htr.symm
  bv_solve

private theorem ed_tag_trunc32_zext64 (tag : BitVec 32) : (tag.zeroExtend 64).truncate 32 = tag := by
  bv_solve

private theorem ed_zext_trunc_eq {t c : BitVec 32} (h : (t.zeroExtend 64).truncate 32 = c) : t = c := by
  rwa [ed_tag_trunc32_zext64] at h

private theorem ed_zext_trunc_ne {t c : BitVec 32} (h : (t.zeroExtend 64).truncate 32 ≠ c) : t ≠ c := by
  rwa [ed_tag_trunc32_zext64] at h

private theorem ed_ptsTo_merge_err (a : BitVec 64) (w : BitVec 64) (tailBs : List (BitVec 8))
    (ht : tailBs.length ≤ 40) :
    (ptsTo a .full (leBytes64 w) ∗ ptsTo (a + 8#64) .full tailBs) ⊢
      ptsTo a .full (leBytes64 w ++ tailBs) := by
  have h := AtomSep.ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 w) (bs2 := tailBs)
    (by rw [length_leBytes64]; omega)
  rw [length_leBytes64] at h; exact Entails.of_eq h.symm

private theorem ed_ptsTo_join2_b8 (a : BitVec 64) (b0 b1 : BitVec 8) :
    (ptsTo (a + 8#64) .full [b0] ∗ ptsTo (a + 9#64) .full [b1]) ⊢
      ptsTo (a + 8#64) .full [b0, b1] := by
  have h := AtomSep.ptsTo_append (addr := a + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1]) (by simp)
  have ha : a + 8#64 + BitVec.ofNat 64 1 = a + 9#64 := by bv_omega
  simp only [List.length_cons, List.length_nil, Nat.zero_add, ha, List.singleton_append] at h
  exact Entails.of_eq h.symm

private theorem ed_leBytes16_insert (b0 : BitVec 8) :
    leBytes16 (ProofLib.V4.bvInsertBits 8 8 (b0.zeroExtend 16) 2#16) = [b0, 2#8] := by
  simp only [ProofLib.V4.bvInsertBits, leBytes16]
  congr 1; · bv_solve
  · congr 1; bv_solve

private theorem ed_uninit_split (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    ptsToUninit a (n + m) ⊢ ptsToUninit a n ∗ ptsToUninit (a + BitVec.ofNat 64 n) m :=
  Entails.of_eq (AtomSep.ptsToUninit_add h)

private theorem ed_uninit_48_for_b35 (a : BitVec 64) :
    ptsToUninit a 48 ⊢
      ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 1 ∗ ptsToUninit (a + 9#64) 1 ∗ ptsToUninit (a + 10#64) 38 := by
  have h1 := ed_uninit_split a 8 40 (by decide)
  have h2 := ed_uninit_split (a + 8#64) 1 39 (by decide)
  have h3 := ed_uninit_split (a + 9#64) 1 38 (by decide)
  rw [show a + 8#64 + BitVec.ofNat 64 1 = a + 9#64 by bv_omega] at h2
  rw [show a + 9#64 + BitVec.ofNat 64 1 = a + 10#64 by bv_omega] at h3
  exact Entails.trans h1 (AtomSep.sepConj_mono (Entails.refl _)
    (Entails.trans h2 (AtomSep.sepConj_mono (Entails.refl _) h3)))

private theorem ed_uninit_48_for_b5 (a : BitVec 64) :
    ptsToUninit a 48 ⊢ ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 2 ∗ ptsToUninit (a + 10#64) 38 := by
  have h2 := ed_uninit_split (a + 8#64) 2 38 (by decide)
  rw [show a + 8#64 + BitVec.ofNat 64 2 = a + 10#64 by bv_omega] at h2
  exact Entails.trans (ed_uninit_split a 8 40 (by decide)) (AtomSep.sepConj_mono (Entails.refl _) h2)

private theorem ed_uninit_48_for_8_8_32 (a : BitVec 64) :
    ptsToUninit a 48 ⊢ ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 32 := by
  have h2 := ed_uninit_split (a + 8#64) 8 32 (by decide)
  rw [show a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 by bv_omega] at h2
  exact Entails.trans (ed_uninit_split a 8 40 (by decide)) (AtomSep.sepConj_mono (Entails.refl _) h2)

private theorem ed_ptsTo_8_40_to_uninit48 (a w : BitVec 64) :
    (ptsToU64 a .full w ∗ ptsToUninit (a + 8#64) 40) ⊢ |==> ptsToUninit a 48 := by
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsToU64_to_uninit a w) (Entails.refl _)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  exact Entails.of_eq (AtomSep.ptsToUninit_add (by decide : 8 + 40 ≤ 2 ^ 64)).symm

private theorem ed_ptsTo_nil_split (a : BitVec 64) :
    ptsToUninit (a + 8#64) 40 ⊢
      ptsTo (a + 8#64) .full [] ∗ ptsToUninit (a + BitVec.ofNat 64 (8 + ([] : List (BitVec 8)).length)) (40 - ([] : List (BitVec 8)).length) := by
  simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
  exact Entails.refl _

private theorem ed_open_flex_ctr (fr : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (m : EpochDirectionPB) :
    EpochDirFlexOwn fr block msgPtr m ⊢
      ∃ₛ pad : List (BitVec 8), ⌜msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        ptsTo (msgPtr + 0x30#64) .full (leBytes32 m.ctr) ∗
        MaybeZeroCapByteVecOwn fr.1 block msgPtr m.next ∗
        MaybeZeroCapByteVecOwn fr.2 block (msgPtr + 0x18#64) m.prev ∗
        ptsTo (msgPtr + 0x34#64) .full pad := by
  unfold EpochDirFlexOwn ptsToU32
  refine AtomSep.sepExists_elim fun pad => AtomSep.pure_sepConj_elim_left fun hbp => ?_
  exact sep_exists_intro pad (AtomSep.pure_sepConj_intro_left hbp (by sep_perm))

private theorem ed_close_flex_ctr {fr : Bool × Bool} {block : BitVec 64 → Nat → SepProp}
    {msgPtr : BitVec 64} {m : EpochDirectionPB} (c : BitVec 32)
    {pad : List (BitVec 8)} (hbp : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4) :
    (ptsTo (msgPtr + 0x30#64) .full (leBytes32 c) ∗
      MaybeZeroCapByteVecOwn fr.1 block msgPtr m.next ∗
      MaybeZeroCapByteVecOwn fr.2 block (msgPtr + 0x18#64) m.prev ∗
      ptsTo (msgPtr + 0x34#64) .full pad) ⊢ EpochDirFlexOwn fr block msgPtr { m with ctr := c } := by
  unfold EpochDirFlexOwn ptsToU32
  exact sep_exists_intro pad (AtomSep.pure_sepConj_intro_left hbp (by sep_perm))

private theorem ed_subCur_open (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ⊢
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
      ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
      ⌜cur.length ≤ bs.length ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ cur = bs.drop (bs.length - cur.length)⌝ ∗
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64⌝ := by
  unfold ProstSubCursorOwn ProstBufCursorOwn; sep_perm

private theorem ed_subCur_close (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs cur : List (BitVec 8)) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
      ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
      ⌜cur.length ≤ bs.length ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ cur = bs.drop (bs.length - cur.length)⌝ ∗
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64⌝) ⊢
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur := by
  unfold ProstSubCursorOwn ProstBufCursorOwn; sep_perm

/-! ### V5 external callee environment & soundness -/

private abbrev dvV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (pa sa vp vs : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 2
    (fun xs => ⌜xs.headD 0#64 = bufPtrPtr ∧ vp ≤ pa ∧ vs ≤ sa⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
    (fun _ rs =>
      match decodeVarint cur with
      | .ok (v, rest') =>
        ⌜rs.headD 0#64 = 0#64 ∧ rs.getD 1 0#64 = v⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa sa
      | .error _ =>
        ∃ₛ pa' sa', ⌜rs.headD 0#64 = 1#64 ∧ pa - vp ≤ pa' ∧ sa - vs ≤ sa'⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block (rs.getD 1 0#64) 0 ∗ heap pa' sa')

private abbrev errFromV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs =>
      ⌜xs.headD 0#64 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧
        initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧ ProstKindNonOwning initBytes ∧
        prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
        ptsTo kindPtr .full initBytes ∗
        ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa)
    (fun _ rs => ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block (rs.headD 0#64) 0 ∗
      heap (pa - prostErrStepPhys) (sa - prostErrStepSlots))

private abbrev skipV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt_f : WireType) (tag : BitVec 32) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8)) (pa sa sp ss : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 4 1
    (fun xs =>
      ⌜(xs.headD 0#64).truncate 8 = wt_f.toU32.truncate 8 ∧ (xs.getD 1 0#64).truncate 32 = tag ∧
        xs.getD 2 0#64 = bufPtrPtr ∧ (xs.getD 3 0#64).truncate 32 = 97#32 ∧
        sp ≤ pa ∧ ss ≤ sa⌝ ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
    (fun _ rs =>
      match skipField wt_f tag rest 97 with
      | .ok rest' => ⌜rs.headD 0#64 = 0#64⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa sa
      | .error _ =>
        ∃ₛ pa' sa', ⌜pa - sp ≤ pa' ∧ sa - ss ≤ sa'⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block (rs.headD 0#64) 0 ∗ heap pa' sa')

private abbrev bytesV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (fresh : Bool) (wt_f : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8)) (pa sa bp bss : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 3 1
    (fun xs =>
      ⌜(xs.headD 0#64).truncate 8 = wt_f.toU32.truncate 8 ∧ xs.getD 1 0#64 = vecPtr ∧
        xs.getD 2 0#64 = bufPtrPtr ∧ rest.length < 2 ^ 62 ∧ bp ≤ pa ∧ bss ≤ sa⌝ ∗
        MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
    (fun _ rs =>
      match mergeBytes wt_f rest with
      | .ok (newBs, rest') =>
        ∃ₛ pa' sa', ⌜rs.headD 0#64 = 0#64 ∧ pa - bp ≤ pa' ∧ sa - bss ≤ sa'⌝ ∗
          SpqrByteVecOwn block vecPtr .full newBs ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa'
      | .error _ =>
        ∃ₛ pa' sa', ⌜pa - bp ≤ pa' ∧ sa - bss ≤ sa'⌝ ∗ SpqrByteVecOwn block vecPtr .full oldBs ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block (rs.headD 0#64) 0 ∗ heap pa' sa')

private abbrev errPushV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 5 0
    (fun xs =>
      ⌜xs.headD 0#64 = selfPtr ∧ xs.getD 1 0#64 = entry.msgPtr ∧ xs.getD 2 0#64 = entry.msgLen ∧
        xs.getD 3 0#64 = entry.fieldPtr ∧ xs.getD 4 0#64 = entry.fieldLen ∧
        prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
        ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa)
    (fun _ _ =>
      ∃ₛ pa' sa', ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
        ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa')

private def edStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : SymId → Nat
  | 0 => deps.varintStack
  | 1 => if mode = .linear then 32 + deps.allocStack else 0
  | 2 => if mode = .linear then deps.skipStack else 0
  | 3 => deps.bytesStack
  | 8 => if mode = .linear then 176 + Nat.max deps.allocStack deps.reallocStack else 0
  | 9 => deps.stackNeedU 0 5360
  | _ => 0

private def edExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    Arm64EnvCtx where
  symAddr := edSymAddr pl
  callConvs := spqrMergeEpochDir_ccTable
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧ ∃ cur pa sa, cur.length ≤ deps.maxWireLen ∧
      (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) ∧
      spec = dvV4Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots) ∨
    (sym = 1 ∧ ccId = 2 ∧ mode = .linear ∧ ∃ kindPtr initBytes pa sa,
      spec = errFromV4Spec heap block kindPtr initBytes pa sa) ∨
    (sym = 2 ∧ ccId = 3 ∧ mode = .linear ∧ ∃ wt_f tag rest pa sa, rest.length ≤ deps.maxWireLen ∧
      spec = skipV4Spec heap block wt_f tag bufPtrPtr slicePtr dataPtr dq bs rest pa sa deps.skipPhys deps.skipSlots) ∨
    (sym = 3 ∧ ccId = 4 ∧ ∃ (fresh : Bool), ∃ wt_f vecPtr oldBs rest pa sa,
      rest.length ≤ deps.maxWireLen ∧
      (mode = .canon → fresh = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) ∧
      spec = bytesV4Spec heap block fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest pa sa
        (bytesCostP mode deps.bytesPhys wt_f rest) (bytesCostS mode deps.bytesSlots wt_f rest)) ∨
    (sym = 8 ∧ ccId = 5 ∧ mode = .linear ∧ ∃ selfPtr boxPtr entry pa sa,
      spec = errPushV4Spec heap block selfPtr boxPtr entry pa sa)
  callsInd := fun _ _ _ => False

private theorem ed_call_dv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (pa sa : Nat) (hcur : cur.length ≤ deps.maxWireLen)
    (hok : mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) :
    (edExt deps bufPtrPtr slicePtr dataPtr dq bs).calls 0 1
      (dvV4Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots) :=
  Or.inl ⟨rfl, rfl, cur, pa, sa, hcur, hok, rfl⟩

private theorem ed_call_errFrom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlin : mode = .linear) (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (pa sa : Nat) :
    (edExt deps bufPtrPtr slicePtr dataPtr dq bs).calls 1 2
      (errFromV4Spec heap block kindPtr initBytes pa sa) :=
  Or.inr (Or.inl ⟨rfl, rfl, hlin, kindPtr, initBytes, pa, sa, rfl⟩)

private theorem ed_call_skip {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlin : mode = .linear) (wt_f : WireType) (tag : BitVec 32) (rest : List (BitVec 8))
    (pa sa : Nat) (hrest : rest.length ≤ deps.maxWireLen) :
    (edExt deps bufPtrPtr slicePtr dataPtr dq bs).calls 2 3
      (skipV4Spec heap block wt_f tag bufPtrPtr slicePtr dataPtr dq bs rest pa sa deps.skipPhys deps.skipSlots) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlin, wt_f, tag, rest, pa, sa, hrest, rfl⟩))

private theorem ed_call_bytes {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (fresh : Bool) (wt_f : WireType) (vecPtr : BitVec 64) (oldBs rest : List (BitVec 8))
    (pa sa : Nat) (hrest : rest.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → fresh = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) :
    (edExt deps bufPtrPtr slicePtr dataPtr dq bs).calls 3 4
      (bytesV4Spec heap block fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest pa sa
        (bytesCostP mode deps.bytesPhys wt_f rest) (bytesCostS mode deps.bytesSlots wt_f rest)) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fresh, wt_f, vecPtr, oldBs, rest, pa, sa, hrest, hcan, rfl⟩)))

private theorem ed_call_errPush {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlin : mode = .linear) (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (pa sa : Nat) :
    (edExt deps bufPtrPtr slicePtr dataPtr dq bs).calls 8 5
      (errPushV4Spec heap block selfPtr boxPtr entry pa sa) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hlin, selfPtr, boxPtr, entry, pa, sa, rfl⟩)))

private theorem ed_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    Arm64ExtSound onExit ctx (edExt deps bufPtrPtr slicePtr dataPtr dq bs) (edStackOf deps) .sysv := by
  intro sym ccId cc sig spec hcall hlookup hsig
  rcases hcall with
    ⟨rfl, rfl, cur, pa, sa, hcur_max, hok, rfl⟩ |
    ⟨rfl, rfl, hlin, kindPtr, initBytes, pa, sa, rfl⟩ |
    ⟨rfl, rfl, hlin, wt_f, tag, rest, pa, sa, hrest_max, rfl⟩ |
    ⟨rfl, rfl, fresh, wt_f, vecPtr, oldBs, rest, pa, sa, hrest_max, hcan, rfl⟩ |
    ⟨rfl, rfl, hlin, selfPtr, boxPtr, entry, pa, sa, rfl⟩
  · dsimp only [edExt, spqrMergeEpochDir_ccTable] at hlookup; cases hlookup
    dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; cases hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun rb => by simp [aapcs64GprVals, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.subDecodeVarintSpec]; exact Entails.refl _)
      (fun rb rb' => by
        simp only [aapcs64GprVals, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.subDecodeVarintSpec,
          List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
        cases decodeVarint cur <;> exact Entails.refl _)
      (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur pa sa hcur_max hok)
  · dsimp only [edExt, spqrMergeEpochDir_ccTable] at hlookup; cases hlookup
    dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; cases hsig
    exact fnSpecAt_of_abiCallOk_gpr (by simp [edStackOf, hlin, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.prostErrFromUninitSpec])
      (fun rb => by simp [aapcs64GprVals, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.prostErrFromUninitSpec]; exact Entails.refl _)
      (fun rb rb' => by simp [aapcs64GprVals, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.prostErrFromUninitSpec]; exact Entails.refl _)
      (err_from_uninit_u_ok deps hlin kindPtr initBytes 0 pa sa)
  · dsimp only [edExt, spqrMergeEpochDir_ccTable] at hlookup; cases hlookup
    dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; cases hsig
    exact fnSpecAt_of_abiCallOk_gpr (by simp [edStackOf, hlin, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.subSkipFieldSpec])
      (fun rb => by simp [aapcs64GprVals, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.subSkipFieldSpec]; exact Entails.refl _)
      (fun rb rb' => by
        simp only [aapcs64GprVals, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.subSkipFieldSpec, List.headD_cons]
        cases skipField wt_f tag rest 97 <;> exact Entails.refl _)
      (sub_skip_field_u_ok deps hlin wt_f tag 97 bufPtrPtr slicePtr dataPtr dq bs rest pa sa hrest_max)
  · dsimp only [edExt, spqrMergeEpochDir_ccTable] at hlookup; cases hlookup
    dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; cases hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun rb => by simp [aapcs64GprVals, LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.subBytesMergeUnifiedSpec]; exact Entails.refl _)
      (fun rb rb' => by
        simp only [aapcs64GprVals, LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.subBytesMergeUnifiedSpec, List.headD_cons]
        cases mergeBytes wt_f rest <;> exact Entails.refl _)
      (sub_bytes_merge_u_ok deps fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest pa sa hrest_max hcan)
  · dsimp only [edExt, spqrMergeEpochDir_ccTable] at hlookup; cases hlookup
    dsimp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig; cases hsig
    exact fnSpecAt_of_abiCallOk_gpr (by simp [edStackOf, hlin, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.prostErrPushWrapSpec])
      (fun rb => by
        simp only [aapcs64GprVals, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.prostErrPushWrapSpec,
          List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
        refine AtomSep.pure_sepConj_elim_left fun h => AtomSep.pure_sepConj_intro_left ?_ (Entails.refl _)
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by decide, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      (fun rb rb' => by simp [LibsignalBinary.Proofs.Spqr.ProtoMergeStep.prostErrPushWrapSpec]; exact Entails.refl _)
      (err_push_wrap_u_ok deps hlin selfPtr boxPtr entry 0 pa sa)

private theorem ed_relocs_in_offs :
    ∀ r ∈ mergeEpochDirectionAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ epochDirectionCallOffs := by
  decide

private theorem ed_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs) :
    Arm64ProgLinked onExit ctx edProg (edExt deps bufPtrPtr slicePtr dataPtr dq bs) (edStackOf deps) .sysv := by
  have hVenLoaded : ctx ⊢ AtomVeneersLoaded mergeEpochDirectionAtom pl := by
    have h1 : emp ⊢ AtomVeneersLoaded mergeEpochDirectionAtom pl :=
      atomVeneersLoaded_of_relocs fun r hr hk => veneerAt_of_all hven (ed_relocs_in_offs r hr hk)
    exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj ctx).symm)
      (Entails.trans (AtomSep.sepConj_mono h1 (Entails.refl _)) (AtomSep.sepConj_elim_left _ _))
  let mcs := deps.stackNeedU 0 5360 - spqrMergeEpochDir_hints.frameSize
  have hmcs : ∀ d ∈ spqrMergeEpochDir_hints.callees, edStackOf deps d.sym ≤ mcs := by
    have hv := stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide)
    have hb := stackNeedU_bytes_le deps 0 5360 96 (by decide) (by decide)
    have hstk := deps.baseCalleeStack_bounds
    intro d hmem
    simp only [spqrMergeEpochDir_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact hv
    · cases mode <;> simp [edStackOf, mcs, spqrMergeEpochDir_hints, SpqrProtoCodecDepsU.stackNeedU,
        SpqrProtoCodecDepsU.levelStackNeed]
      omega
    · cases mode <;> simp [edStackOf, mcs, spqrMergeEpochDir_hints, SpqrProtoCodecDepsU.stackNeedU,
        SpqrProtoCodecDepsU.levelStackNeed]
      omega
    · exact hb
    · cases mode <;> simp [edStackOf, mcs, spqrMergeEpochDir_hints, SpqrProtoCodecDepsU.stackNeedU,
        SpqrProtoCodecDepsU.levelStackNeed]
      omega
  have hself : spqrMergeEpochDir_hints.frameSize + mcs ≤ edStackOf deps edSelfSym := by
    cases mode <;> simp only [mcs, edStackOf, spqrMergeEpochDir_hints, SpqrProtoCodecDepsU.stackNeedU,
      SpqrProtoCodecDepsU.levelStackNeed] <;> omega
  refine arm64ProgLinked_add (arm64ProgLinked_empty (ed_extSound deps bufPtrPtr slicePtr dataPtr dq bs))
    (cc := spqrMergeEpochDir_cc) rfl ?_
  intro envCtx hEnvSym _ hEnvCc hCalls
  have hLower := spqrMergeEpochDir_lowerSoundWith onExit pl ctx envCtx mcs (fun d => edStackOf deps d.sym)
    hcode hVenLoaded hmcs
    (fun desc calleeCc sig spec hmem hlookup hsig hcall => by
      have hweak : pl.isUndefWeakTarget desc.target = false := by
        simp only [spqrMergeEpochDir_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> rfl
      have haddr : pl.resolveTarget desc.target desc.addend = edSymAddr pl desc.sym := by
        simp only [spqrMergeEpochDir_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          (simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, edSymAddr]; rfl)
      have hfl : desc.flavor = .sysv := by
        simp only [spqrMergeEpochDir_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> rfl
      refine ⟨hweak, ?_⟩
      rw [haddr]
      exact hCalls desc.sym desc.ccId calleeCc sig spec hlookup (hfl ▸ hsig) hcall)
    (fun desc hmem => by
      rw [hEnvSym]
      simp only [spqrMergeEpochDir_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
        (simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, edExt, edSymAddr]; rfl))
  exact arm64NoTpidrWith_mono_stackNeed hself hLower

/-! ### Core V5 symbolic execution (`MidProg` + `MidBlockCtx`) -/

section EpochDirV5

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
  (dq : Dfrac) (fr0 : Bool × Bool) (msg : EpochDirectionPB)
  (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private abbrev edPhysNeed (wt : WireType) : Nat :=
  msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98

private abbrev edSlotsNeed (wt : WireType) : Nat :=
  msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98

private def edRetPost (wt : WireType) (rets : List Val) : SepProp :=
  matchGprList 1 rets fun rs =>
    let r0 := rs.headD 0#64
    match mergeMessage EpochDirectionPB.mergeField wt msg bs 98 with
    | .ok (m', bs') =>
      ∃ₛ pa' sa', ⌜r0 = 0#64 ∧ physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa' ∧
        slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa'⌝ ∗
        EpochDirectionPBOwn block msgPtr .full m' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ mErr pa' sa', ⌜physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa' ∧
        slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa'⌝ ∗
        EpochDirectionPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 1 ∗ heap pa' sa'

private abbrev edCtx (ab : AllocaId → BitVec 64) (wt : WireType) : MidBlockCtx arm64V4Arch .erased :=
  { prog := edProg
    ext := edExt deps bufPtrPtr slicePtr dataPtr dq bs
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := spqrMergeEpochDir_l2
    ab := ab
    post := fun rets => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic spqrMergeEpochDir_l2.allocas ab ∗
      edRetPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rets)
    tailPost := fun rets => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic spqrMergeEpochDir_l2.allocas ab ∗
      edRetPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rets) }

private theorem ed_ret_err_goal (wt : WireType) (mErr : EpochDirectionPB) (pa sa : Nat)
    {r0 : BitVec 64} {e : DecodeErr}
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hpa : physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa) :
    (EpochDirectionPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block r0 1 ∗ heap pa sa) ⊢
    edRetPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt [.int .w64 r0] := by
  unfold edRetPost; rw [hmm]; simp only [matchGprList, List.headD_cons]
  exact sep_exists_intro mErr (sep_exists_intro pa (sep_exists_intro sa
    (AtomSep.pure_sepConj_intro_left ⟨hpa, hsa⟩ (Entails.refl _))))

private theorem wp_b27 (ab : AllocaId → BitVec 64) (wt : WireType) (mOk : EpochDirectionPB)
    (rem : List (BitVec 8)) (pa sa : Nat) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .ok (mOk, rem))
    (hpa : physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ EpochDirectionPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 27 [] := by
  prog_steps_block; dsimp only [edCtx]; prog_reclaim
  unfold edRetPost; rw [hmm]; simp only [matchGprList, List.headD_cons]
  exact sep_exists_intro pa (sep_exists_intro sa (AtomSep.pure_sepConj_intro_left ⟨trivial, hpa, hsa⟩ (by sep_perm)))

private theorem wp_b7 (ab : AllocaId → BitVec 64) (wt : WireType) (mErr : EpochDirectionPB)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hpa : physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ EpochDirectionPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 7 [.int .w64 boxPtr] := by
  prog_steps_block; dsimp only [edCtx]; prog_reclaim
  exact ed_ret_err_goal deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt mErr pa sa hmm hpa hsa

private theorem wp_b7_flex (ab : AllocaId → BitVec 64) (wt : WireType) (curF : Bool × Bool)
    (mErr : EpochDirectionPB) (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hpa : physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 7 [.int .w64 boxPtr] := by
  sep_apply (epochDirFlexOwn_to_own curF block msgPtr mErr)
  sep_apply (prostDecodeErrOwn_mono block boxPtr (by omega : 0 ≤ 1))
  exact Entails.trans (by sep_perm)
    (wp_b7 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt mErr boxPtr pa sa e hab0 hmm hpa hsa)

private theorem wp_b6_sub (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : EpochDirectionPB) (cur : List (BitVec 8)) (k : Nat) (hk : k < 11)
    (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) (pa sa : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      EpochDirectionPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 6 [] := by
  have hkt := ed_errKind_tail_ok k hk tailBs ht
  have hep := deps.errPhys_bounds.1; have hes := deps.errSlots_bounds.1
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hinit_len : init.length = 8 + tailBs.length := by simp [init]
  prog_steps_block; dsimp only [edCtx]
  sep_apply (ed_ptsTo_merge_err (ab 0) (0x8000000000000000#64 + BitVec.ofNat 64 k) tailBs ht)
  rw [show 40 - tailBs.length = 48 - init.length by omega, ← hinit_len]
  refine Entails.trans (by sep_perm : _ ⊢
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
      (ptsTo (ab 0) .full init ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 init.length) (48 - init.length) ∗
        EpochDirectionPBOwn block msgPtr .full mErr ∗ ptsTo dataPtr dq bs ∗ heap pa sa)) ?_
  refine Entails.trans (AtomSep.sepConj_mono (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs cur)
    (Entails.refl _)) (sep_elim_bupd_l ?_)
  prog_ext_call! (ed_call_errFrom deps bufPtrPtr slicePtr dataPtr dq bs hlin (ab 0) init pa sa) => errPtr
  · exact ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩
  · prog_steps_block; prog_steps_block; prog_reclaim; simp only [List.headD_cons]
    sep_apply (prostDecodeErrOwn_mono block errPtr (by omega : 0 ≤ 1))
    exact Entails.trans (by sep_perm)
      (ed_ret_err_goal deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt
        mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) hmm (by omega) (by omega))

private theorem wp_b4_sub (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : EpochDirectionPB) (cur : List (BitVec 8)) (k : Nat) (hk : k < 11)
    (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) (pa sa : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      EpochDirectionPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 4
      [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  prog_steps_block; dsimp only [Val.encodeLE]
  exact wp_b6_sub deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
    hlin wt mErr cur k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'

private theorem wp_b4_sub_nil (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (curF : Bool × Bool) (mErr : EpochDirectionPB) (cur : List (BitVec 8)) (k : Nat) (hk : k < 11)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 4
      [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  sep_apply (ed_uninit_split (ab 0) 8 40 (by decide))
  sep_apply (epochDirFlexOwn_to_own curF block msgPtr mErr)
  sep_apply (ed_ptsTo_nil_split (ab 0))
  exact Entails.trans (by sep_perm)
    (wp_b4_sub deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
      hlin wt mErr cur k hk [] (by simp) pa sa e hab0 hmm hp_e hs_e hpa' hsa')

private theorem wp_b4_sub_u64 (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : EpochDirectionPB) (cur : List (BitVec 8)) (k : Nat) (hk : k < 11) (v : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 v) ∗ ptsToUninit (ab 0 + 16#64) 32 ∗
      EpochDirectionPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 4
      [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  have h := wp_b4_sub deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
    hlin wt mErr cur k hk (leBytes64 v) (by simp) pa sa e hab0 hmm hp_e hs_e hpa' hsa'
  simp only [length_leBytes64] at h; exact h

private theorem wp_b37 (ab : AllocaId → BitVec 64) (hlin : mode = .linear) (wt : WireType)
    (mErr : EpochDirectionPB) (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa sa : Nat)
    (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa - prostErrStepSlots) :
    (ptsTo (ab 0) .full (leBytes64 boxPtr) ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      EpochDirectionPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 37
      [.int .w64 (ab 0), .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen] := by
  let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
  prog_steps_block; dsimp only [edCtx]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [ab 0, msgStr, msgLen, fldStr, fldLen])
    (F := ptsToUninit (ab 0 + 8#64) 40 ∗ EpochDirectionPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
    rfl (ed_call_errPush deps bufPtrPtr slicePtr dataPtr dq bs hlin (ab 0) boxPtr entry pa sa)
    rfl rfl ?_ ?_
  · refine Entails.trans (by unfold ptsToU64; sep_perm : _ ⊢
      (ptsToU64 (ab 0) .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ∗
      (ptsToUninit (ab 0 + 8#64) 40 ∗ EpochDirectionPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs))
      (AtomSep.sepConj_mono (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hp_s, hs_s⟩ (Entails.refl _)) (Entails.refl _))
  · refine sep_elim_exists_l fun pa' => sep_elim_exists_l fun sa' => sep_elim_pure_l fun ⟨hpa_b, hsa_b⟩ => ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0) .full boxPtr ∗ ptsToUninit (ab 0 + 8#64) 40) ∗
      (EpochDirectionPBOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa')) ?_
    refine Entails.trans (AtomSep.sepConj_mono (ed_ptsTo_8_40_to_uninit48 (ab 0) boxPtr) (Entails.refl _))
      (sep_elim_bupd_l ?_)
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
    change (_ ⊢ (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) ∗ _)
    exact AtomSep.sepConj_mono (AtomSep.pure_sepConj_intro_left hab0 (by sep_perm))
      (ed_ret_err_goal deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt
        mErr pa' sa' hmm (by omega) (by omega))

section LoopArms

variable (ab : AllocaId → BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64)
  (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
  (hdv0 : decodeVarint bs = .ok (len, rest0))
  (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
  (curF : Bool × Bool) (curM : EpochDirectionPB)
  (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
  (curPhys curSlots : Nat)
  (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
  (hlt_dv : rest.length < cur.length) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
  (hloop_eq : mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
    mergeLoopBin EpochDirectionPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
  (hb : LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys
    deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
  (hih : ∀ (f' : Bool × Bool) (m' : EpochDirectionPB) (c' : List (BitVec 8)) (p' s' : Nat),
    c'.length < cur.length → c'.length ≤ rest0.length →
    mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin EpochDirectionPB.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
    LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys
      deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 f' m' c' (rest0.length - len.toNat) 97 p' s' →
    (ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn f' block msgPtr m' ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited).wpBlk 9
      [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))])

include ab rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f
  curPhys curSlots hcur_le hgt hlt_dv hwt_tr8 hloop_eq hb hih

private theorem wp_bytes_arm (isTag2 : Bool)
    (hdk : decodeKey cur = .ok (((if isTag2 then 2#32 else 3#32), wt_f), rest)) :
    (ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited).wpBlk
      (if isTag2 then 19 else 17)
      [.int .w64 (keyVal &&& 7#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have ⟨hep1, hep2, hep3⟩ := deps.errPhys_bounds; have ⟨hes1, hes2, hes3⟩ := deps.errSlots_bounds
  have ⟨hsp1, hsp2, hsp3⟩ := deps.stepPhys_bounds; have ⟨hss1, hss2, hss3⟩ := deps.stepSlots_bounds
  have hmax_lt := deps.h_maxWireLen_lt
  have ⟨hbm_p, hbm_s, hbm_can⟩ :
      bytesCostP mode deps.bytesPhys wt_f rest ≤ curPhys ∧
      bytesCostS mode deps.bytesSlots wt_f rest ≤ curSlots ∧
      (mode = .canon → (if isTag2 then curF.1 else curF.2) = true ∧
        ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
    cases mode with
    | linear =>
      have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      dsimp only [bytesCostP, bytesCostS]; exact ⟨by omega, by omega, fun h => nomatch h⟩
    | canon =>
      obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
      unfold epochDirStepCanon at hsc
      cases isTag2 <;> (
        simp only [↓reduceIte, beq_self_eq_true, show (2#32 == 1#32) = false from rfl,
          show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl, Bool.false_eq_true] at hsc ⊢
        rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
        · simp [hmb, Except.toOption] at hsc
        · simp only [hmb, Except.toOption, Option.isSome_some, Bool.and_true] at hsc
          split at hsc
          · rcases Option.some.inj hsc with ⟨_, rfl, rfl⟩; exact ⟨hcp, hcs, fun _ => ⟨by assumption, newBs, cur', rfl⟩⟩
          · cases hsc)
  let fieldFr := if isTag2 then curF.1 else curF.2
  let fieldPtr := if isTag2 then msgPtr else msgPtr + 0x18#64
  let fieldBs := if isTag2 then curM.next else curM.prev
  let otherFr := if isTag2 then curF.2 else curF.1
  let otherPtr := if isTag2 then msgPtr + 0x18#64 else msgPtr
  let otherBs := if isTag2 then curM.prev else curM.next
  let nextF := if isTag2 then (false, curF.2) else (curF.1, false)
  let mkNextM (newBs : List (BitVec 8)) : EpochDirectionPB :=
    if isTag2 then { curM with next := newBs } else { curM with prev := newBs }
  have hopen : EpochDirFlexOwn curF block msgPtr curM ⊢
      ∃ₛ pad : List (BitVec 8), ⌜msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        MaybeZeroCapByteVecOwn fieldFr block fieldPtr fieldBs ∗
        MaybeZeroCapByteVecOwn otherFr block otherPtr otherBs ∗
        ptsToU32 (msgPtr + 0x30#64) .full curM.ctr ∗ ptsTo (msgPtr + 0x34#64) .full pad := by
    cases isTag2 <;>
      (unfold EpochDirFlexOwn; refine AtomSep.sepExists_elim fun pad => AtomSep.pure_sepConj_elim_left fun hbp =>
        sep_exists_intro pad (AtomSep.pure_sepConj_intro_left hbp (by sep_perm)))
  have hre_err (pad : List (BitVec 8)) (hbp : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4) :
      (SpqrByteVecOwn block fieldPtr .full fieldBs ∗
        MaybeZeroCapByteVecOwn otherFr block otherPtr otherBs ∗
        ptsToU32 (msgPtr + 0x30#64) .full curM.ctr ∗ ptsTo (msgPtr + 0x34#64) .full pad) ⊢
      EpochDirectionPBOwn block msgPtr .full curM := by
    cases isTag2 <;>
      (unfold EpochDirectionPBOwn
       refine sep_exists_intro pad (AtomSep.pure_sepConj_intro_left hbp
         (Entails.trans (AtomSep.sepConj_mono (Entails.refl _)
           (AtomSep.sepConj_mono (maybeZeroCapByteVec_to_spqrByteVecOwn _ _ _ _) (Entails.refl _))) (by sep_perm))))
  have hre_ok (pad : List (BitVec 8)) (hbp : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4) (newBs : List (BitVec 8)) :
      (SpqrByteVecOwn block fieldPtr .full newBs ∗
        MaybeZeroCapByteVecOwn otherFr block otherPtr otherBs ∗
        ptsToU32 (msgPtr + 0x30#64) .full curM.ctr ∗ ptsTo (msgPtr + 0x34#64) .full pad) ⊢
      EpochDirFlexOwn nextF block msgPtr (mkNextM newBs) := by
    cases isTag2 <;>
      (dsimp only [fieldPtr, otherFr, otherPtr, otherBs, nextF, mkNextM]
       unfold EpochDirFlexOwn
       simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
       exact sep_exists_intro pad (AtomSep.pure_sepConj_intro_left hbp (by sep_perm)))
  sep_apply hopen
  refine sep_elim_exists_l fun pad => sep_elim_pure_l fun hbp => ?_
  cases isTag2 <;> (
    prog_steps_block; dsimp only [edCtx]
    prog_ext_call! (ed_call_bytes deps bufPtrPtr slicePtr dataPtr dq bs fieldFr wt_f fieldPtr fieldBs rest
      curPhys curSlots (by omega) hbm_can) => retBm
    · exact ⟨hwt_tr8.symm, rfl, rfl, by omega, hbm_p, hbm_s⟩
    · rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
      · dsimp only
        refine sep_elim_exists_l fun pa' => sep_elim_exists_l fun sa' => sep_elim_pure_l fun ⟨hpa_b, hsa_b⟩ => ?_
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField
          hdv0 hlen_le hgt hdk
          (show EpochDirectionPB.mergeField curM _ wt_f rest 97 = .error emb by
            simp [EpochDirectionPB.mergeField, Bind.bind, Except.bind, hmb]) hloop_eq hb
        subst hlin
        sep_apply ed_err_ptr_ne_zero; refine AtomSep.pure_sepConj_elim_left fun hne0 => ?_
        simp only [List.headD_cons] at hne0
        sep_apply (ed_uninit_split (ab 0) 8 40 (by decide))
        sep_apply (hre_err pad hbp)
        prog_steps_block; simp only [bne_iff_ne.mpr hne0, ↓reduceIte]
        prog_steps_block; prog_steps_block; dsimp only [Val.encodeLE]
        dsimp only [bytesCostP, bytesCostS] at hpa_b hsa_b
        exact Entails.trans (by sep_perm)
          (wp_b37 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
            rfl .lengthDelimited curM retBm _ _ _ _ pa' sa' e hab0 hmm (by omega) (by omega)
            (by dsimp only [edPhysNeed]; omega) (by dsimp only [edSlotsNeed]; omega))
      · dsimp only
        refine sep_elim_exists_l fun pa' => sep_elim_exists_l fun sa' => sep_elim_pure_l fun ⟨hret0, hpa_b, hsa_b⟩ => ?_
        simp only [List.headD_cons] at hret0
        have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
        have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_epochDirectionPB_mergeField hgt hdk
          (show EpochDirectionPB.mergeField curM _ wt_f rest 97 = .ok (mkNextM newBs, rest') by
            simp [EpochDirectionPB.mergeField, mkNextM, Bind.bind, Except.bind, hmb])
          (costP := bytesCostP mode deps.bytesPhys wt_f rest)
          (costS := bytesCostS mode deps.bytesSlots wt_f rest)
          (nextF := nextF)
          (fun hlin => by
            subst hlin; dsimp only [bytesCostP, bytesCostS]
            have h1 : 1 ≤ cur.length - rest'.length := by omega
            exact ⟨Nat.le_trans hsp2 (Nat.le_mul_of_pos_right _ h1),
                   Nat.le_trans hss2 (Nat.le_mul_of_pos_right _ h1)⟩)
          (fun hcan => by
            subst hcan; obtain ⟨hfr, _⟩ := hbm_can rfl
            simp only [Bool.false_eq_true, ↓reduceIte] at hfr
            simp [epochDirStepCanon, nextF, hmb, Except.toOption, hfr, bytesCostP, bytesCostS,
              show (2#32 == 1#32) = false from rfl, show (3#32 == 1#32) = false from rfl,
              show (3#32 == 2#32) = false from rfl])
          hpa_b hsa_b hloop_eq hb
        prog_steps_block; simp only [hret0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
        sep_apply (hre_ok pad hbp newBs)
        exact Entails.trans (by sep_perm)
          (hih nextF (mkNextM newBs) rest' pa' sa' (by omega) (by omega) hloop' hb'))

private theorem wp_u32_arm (hdk : decodeKey cur = .ok ((1#32, wt_f), rest)) :
    (ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited).wpBlk 21
      [.int .w64 (keyVal &&& 7#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have ⟨hep1, hep2, hep3⟩ := deps.errPhys_bounds; have ⟨hes1, hes2, hes3⟩ := deps.errSlots_bounds
  have ⟨hsp1, hsp2, hsp3⟩ := deps.stepPhys_bounds; have ⟨hss1, hss2, hss3⟩ := deps.stepSlots_bounds
  prog_steps_block; prog_branch
  · rename_i hwt_nz
    have hwt_ne0 : wt_f ≠ .varint := ed_wt_ne0 hwt_tr8 (by simpa using hwt_nz)
    have ⟨ef, hef⟩ : ∃ ef, EpochDirectionPB.mergeField curM 1#32 wt_f rest 97 = .error ef := by
      cases wt_f <;> first | exact absurd rfl hwt_ne0 |
        exact ⟨_, by simp [EpochDirectionPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind]; rfl⟩
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField
      hdv0 hlen_le hgt hdk hef hloop_eq hb
    subst hlin
    sep_apply (ed_uninit_48_for_b35 (ab 0))
    sep_apply (epochDirFlexOwn_to_own curF block msgPtr curM)
    prog_steps_block; dsimp only [edCtx, Val.encodeLE]
    let tail2 : List (BitVec 8) := [(keyVal &&& 7#64).truncate 8, 0#8]
    let init := leBytes64 0x8000000000000006#64 ++ tail2
    have hkt := ed_errKind_tail_ok 6 (by decide) tail2 (by simp [tail2])
    have hinit_len : init.length = 10 := by simp [init, tail2]
    sep_apply (ed_ptsTo_join2_b8 (ab 0) ((keyVal &&& 7#64).truncate 8) 0#8)
    sep_apply (ed_ptsTo_merge_err (ab 0) 0x8000000000000006#64 tail2 (by simp [tail2]))
    rw [show (38 : Nat) = 48 - init.length by omega, show (10#64 : BitVec 64) = BitVec.ofNat 64 init.length by rw [hinit_len]]
    refine Entails.trans (by sep_perm : _ ⊢
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
        (ptsTo (ab 0) .full init ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 init.length) (48 - init.length) ∗
          EpochDirectionPBOwn block msgPtr .full curM ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)) ?_
    refine Entails.trans (AtomSep.sepConj_mono (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest)
      (Entails.refl _)) (sep_elim_bupd_l ?_)
    prog_ext_call! (ed_call_errFrom deps bufPtrPtr slicePtr dataPtr dq bs rfl (ab 0) init curPhys curSlots) => errPtr
    · exact ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩
    · sep_apply (ed_uninit_split (ab 0) 8 40 (by decide))
      prog_steps_block; prog_steps_block; dsimp only [Val.encodeLE]
      exact Entails.trans (by sep_perm)
        (wp_b37 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          rfl .lengthDelimited curM errPtr _ _ _ _ (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots)
          e hab0 hmm (by omega) (by omega) (by dsimp only [edPhysNeed]; omega) (by dsimp only [edSlotsNeed]; omega))
  · rename_i hwt_nz
    have hwt0 : wt_f = .varint := ed_wt_eq0 hwt_tr8 (by simpa using hwt_nz)
    subst hwt0
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hdv_can : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases mode with
      | linear => exact Or.inl rfl
      | canon =>
        obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
        rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
        · simp [EpochDirectionPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv] at hmf_ok
        · exact Or.inr ⟨v, r, rfl⟩
    prog_steps_block; dsimp only [edCtx]
    prog_ext_call! (ed_call_dv deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_can) => (r0, r1)
    rcases hdv_v : decodeVarint rest with edv | ⟨v, rest'⟩
    · dsimp only
      refine sep_elim_exists_l fun pa' => sep_elim_exists_l fun sa' => sep_elim_pure_l fun ⟨hr0, hpa_dv, hsa_dv⟩ => ?_
      simp only [List.headD_cons] at hr0
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField
        hdv0 hlen_le hgt hdk
        (show EpochDirectionPB.mergeField curM 1#32 .varint rest 97 = .error edv by
          simp [EpochDirectionPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v]) hloop_eq hb
      subst hlin
      sep_apply ed_err_ptr_ne_zero; refine AtomSep.pure_sepConj_elim_left fun hne0 => ?_
      simp only [List.getD_cons_succ, List.getD_cons_zero] at hne0
      sep_apply (ed_uninit_split (ab 0) 8 40 (by decide))
      sep_apply (epochDirFlexOwn_to_own curF block msgPtr curM)
      prog_steps_block
      rw [hr0]; simp only [show ((1#64 &&& 1#64 == 0#64) = true) = False from by decide, ↓reduceIte]
      prog_steps_block; simp only [bne_iff_ne.mpr hne0, ↓reduceIte]; prog_steps_block
      exact Entails.trans (by sep_perm)
        (wp_b37 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          rfl .lengthDelimited curM r1 _ _ _ _ pa' sa' e hab0 hmm (by omega) (by omega)
          (by dsimp only [edPhysNeed]; omega) (by dsimp only [edSlotsNeed]; omega))
    · dsimp only
      refine sep_elim_pure_l fun ⟨hr0, hr1⟩ => ?_
      simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero] at hr0 hr1
      have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_epochDirectionPB_mergeField hgt hdk
        (show EpochDirectionPB.mergeField curM 1#32 .varint rest 97 = .ok ({ curM with ctr := v.truncate 32 }, rest') by
          simp [EpochDirectionPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v])
        (costP := 0) (costS := 0) (nextF := curF)
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [epochDirStepCanon])
        (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
      prog_steps_block
      rw [hr0]; simp only [show ((0#64 &&& 1#64 == 0#64) = true) = True from by decide, ↓reduceIte]
      subst r1
      sep_apply (ed_open_flex_ctr curF block msgPtr curM)
      refine sep_elim_exists_l fun pad => sep_elim_pure_l fun hbp => ?_
      prog_steps_block; dsimp only [Val.encodeLE]
      sep_apply (ed_close_flex_ctr (v.truncate 32) hbp)
      exact Entails.trans (by sep_perm)
        (hih curF { curM with ctr := v.truncate 32 } rest' curPhys curSlots (by omega) (by omega) hloop' hb')

private theorem wp_skip_arm (tag : BitVec 32)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (ht1_ne : tag ≠ 1#32) (ht2_ne : tag ≠ 2#32) (ht3_ne : tag ≠ 3#32) :
    (ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited).wpBlk 8
      [.int .w64 (keyVal &&& 7#64), .int .w64 (tag.zeroExtend 64),
       .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hlin := loopU_step_not_canon hgt hdk (by simp [epochDirStepCanon, ht1_ne, ht2_ne, ht3_ne]) hb
  subst hlin
  have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
  have ⟨hep1, hep2, hep3⟩ := deps.errPhys_bounds; have ⟨hes1, hes2, hes3⟩ := deps.errSlots_bounds
  have ⟨hsp1, hsp2, hsp3⟩ := deps.stepPhys_bounds; have ⟨hss1, hss2, hss3⟩ := deps.stepSlots_bounds
  have hmax_lt := deps.h_maxWireLen_lt
  prog_steps_block; dsimp only [edCtx]
  prog_ext_call! (ed_call_skip deps bufPtrPtr slicePtr dataPtr dq bs rfl wt_f tag rest curPhys curSlots (by omega)) => retSk
  · exact ⟨hwt_tr8.symm, ed_tag_trunc32_zext64 tag, rfl, rfl, by omega, by omega⟩
  · rcases hsk : skipField wt_f tag rest 97 with esk | rest'
    · dsimp only
      refine sep_elim_exists_l fun pa' => sep_elim_exists_l fun sa' => sep_elim_pure_l fun ⟨hpa_sk, hsa_sk⟩ => ?_
      obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField
        hdv0 hlen_le hgt hdk
        (show EpochDirectionPB.mergeField curM tag wt_f rest 97 = .error esk by
          simp [EpochDirectionPB.mergeField, beq_eq_false_iff_ne.mpr ht1_ne,
            beq_eq_false_iff_ne.mpr ht2_ne, beq_eq_false_iff_ne.mpr ht3_ne, Bind.bind, Except.bind, hsk]) hloop_eq hb
      sep_apply ed_err_ptr_ne_zero; refine AtomSep.pure_sepConj_elim_left fun hne0 => ?_
      simp only [List.headD_cons] at hne0
      prog_steps_block; simp only [bne_iff_ne.mpr hne0, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (wp_b7_flex deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          .lengthDelimited curF curM retSk pa' sa' e hab0 hmm
          (by dsimp only [edPhysNeed]; omega) (by dsimp only [edSlotsNeed]; omega))
    · dsimp only
      refine sep_elim_pure_l fun hret0 => ?_
      simp only [List.headD_cons] at hret0
      have ⟨hlt_sk, _⟩ := skipField_suffix hsk
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_epochDirectionPB_mergeField hgt hdk
        (show EpochDirectionPB.mergeField curM tag wt_f rest 97 = .ok (curM, rest') by
          simp [EpochDirectionPB.mergeField, beq_eq_false_iff_ne.mpr ht1_ne,
            beq_eq_false_iff_ne.mpr ht2_ne, beq_eq_false_iff_ne.mpr ht3_ne, Bind.bind, Except.bind, hsk])
        (costP := 0) (costS := 0) (nextF := curF)
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => by cases h)
        (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
      prog_steps_block; simp only [hret0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (hih curF curM rest' curPhys curSlots (by omega) (by omega) hloop' hb')

private theorem wp_tag_dispatch (tag : BitVec 32)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest)) :
    (ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited).wpBlk 14
      [.int .w64 (keyVal &&& 7#64), .int .w64 (tag.zeroExtend 64),
       .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  prog_steps_block; prog_branch
  · rename_i ht1; have ht1_eq := ed_zext_trunc_eq (by simpa using ht1)
    exact wp_u32_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
      rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f
      curPhys curSlots hcur_le hgt hlt_dv hwt_tr8 hloop_eq hb hih (by rwa [← ht1_eq])
  · rename_i ht1_n; have ht1_ne := ed_zext_trunc_ne (by simpa using ht1_n)
    prog_steps_block; prog_branch
    · rename_i ht2; have ht2_eq := ed_zext_trunc_eq (by simpa using ht2)
      exact wp_bytes_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
        rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f
        curPhys curSlots hcur_le hgt hlt_dv hwt_tr8 hloop_eq hb hih true (by simpa [ht2_eq] using hdk)
    · rename_i ht2_n; have ht2_ne := ed_zext_trunc_ne (by simpa using ht2_n)
      prog_steps_block; prog_branch
      · rename_i ht3_n; have ht3_ne := ed_zext_trunc_ne (by simpa using ht3_n)
        exact wp_skip_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f
          curPhys curSlots hcur_le hgt hlt_dv hwt_tr8 hloop_eq hb hih tag hdk ht1_ne ht2_ne ht3_ne
      · rename_i ht3; have ht3_eq := ed_zext_trunc_eq (by simpa using ht3)
        exact wp_bytes_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f
          curPhys curSlots hcur_le hgt hlt_dv hwt_tr8 hloop_eq hb hih false (by simpa [ht3_eq] using hdk)

end LoopArms

private theorem wp_loop (ab : AllocaId → BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curF : Bool × Bool) (curM : EpochDirectionPB) (cur : List (BitVec 8))
      (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length →
      mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin EpochDirectionPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
      LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys
        deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
      (ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited).wpBlk 9
        [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
         .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih curF curM cur curPhys curSlots hfuel hcur_le hloop_eq hb => ?_
  have hmax_lt := deps.h_maxWireLen_lt
  have ⟨hep1, hep2, hep3⟩ := deps.errPhys_bounds; have ⟨hes1, hes2, hes3⟩ := deps.errSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  sep_apply (ed_subCur_open bufPtrPtr slicePtr dataPtr bs cur)
  prog_steps_block
  sep_apply (ed_subCur_close bufPtrPtr slicePtr dataPtr bs cur)
  prog_branch
  · rename_i hule
    have hle_nat : cur.length ≤ rest0.length - len.toNat := by
      have : (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 (rest0.length - len.toNat)).toNat := by
        simpa [BitVec.ule] using hule
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at this
    prog_steps_block; prog_branch
    · rename_i heq
      have heq_nat : cur.length = rest0.length - len.toNat := by
        have h2 := congrArg BitVec.toNat (show BitVec.ofNat 64 cur.length = BitVec.ofNat 64 (rest0.length - len.toNat) by simpa using heq)
        simp only [BitVec.toNat_ofNat] at h2
        rwa [Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at h2
      obtain ⟨hmm, hpa, hsa⟩ := loopU_exit_ok protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le heq_nat hloop_eq hb rfl
      sep_apply (prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_nat)
      refine AtomSep.pure_sepConj_elim_left fun _ => ?_
      sep_apply (epochDirFlexOwn_to_own curF block msgPtr curM)
      exact Entails.trans (by sep_perm)
        (wp_b27 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          .lengthDelimited curM (rest0.drop len.toNat) curPhys curSlots hab0 hmm hpa hsa)
    · rename_i hne
      have hne_nat : cur.length ≠ rest0.length - len.toNat := fun h =>
        (show BitVec.ofNat 64 cur.length ≠ BitVec.ofNat 64 (rest0.length - len.toNat) by simpa using hne)
          (congrArg (BitVec.ofNat 64) h)
      obtain ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ :=
        loopU_err_of_eof protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hle_nat hne_nat hloop_eq hb rfl
      prog_steps_block
      exact Entails.trans (by sep_perm)
        (wp_b4_sub_nil deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          hlin .lengthDelimited curF curM cur 8 (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
  · rename_i hgt_b
    have hgt : rest0.length - len.toNat < cur.length := by
      have : ¬ ((BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 (rest0.length - len.toNat)).toNat) := by
        simpa [BitVec.ule] using hgt_b
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at this; omega
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    prog_steps_block
    prog_ext_call! (ed_call_dv deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
      (loopBudgetU_decode_varint_ok_or_lin hgt hb)) => (r0, r1)
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only
      refine sep_elim_exists_l fun pa' => sep_elim_exists_l fun sa' => sep_elim_pure_l fun ⟨hr0, hpa_dv, hsa_dv⟩ => ?_
      simp only [List.headD_cons] at hr0
      obtain ⟨_, e, hmm, hp_e, hpa', hs_e, hsa'⟩ := loopU_err_of_dk protoPrefixStep_epochDirectionPB_mergeField
        hdv0 hlen_le hgt (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb rfl
      prog_steps_block
      rw [hr0]; simp only [show ((1#64 &&& 1#64 != 0#64) = true) = True from by decide, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (wp_b7_flex deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          .lengthDelimited curF curM r1 pa' sa' e hab0 hmm
          (by dsimp only [edPhysNeed]; omega) (by dsimp only [edSlotsNeed]; omega))
    · dsimp only
      refine sep_elim_pure_l fun ⟨hr0, hr1⟩ => ?_
      simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero] at hr0 hr1
      have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
      prog_steps_block
      rw [hr0]; simp only [show ((0#64 &&& 1#64 != 0#64) = true) = False from by decide, ↓reduceIte]
      subst r1
      prog_steps_block; prog_branch
      · rename_i hhi_nz
        obtain ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ := loopU_err_of_dk protoPrefixStep_epochDirectionPB_mergeField
          hdv0 hlen_le hgt (decodeKey_err_of_hi32 hdv_k (by simpa using hhi_nz)) hloop_eq hb rfl
        sep_apply (ed_uninit_48_for_8_8_32 (ab 0))
        sep_apply (epochDirFlexOwn_to_own curF block msgPtr curM)
        prog_steps_block; dsimp only [Val.encodeLE]
        exact Entails.trans (by sep_perm)
          (wp_b4_sub_u64 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM rest 4 (by decide) keyVal curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
      · rename_i hhi_z; have hhi : keyVal >>> 32 = 0#64 := by simpa using hhi_z
        prog_steps_block; prog_branch
        · rename_i hwt_ge_b
          have hwt_ge : ¬ (keyVal &&& 7#64).toNat < 6 := by
            have : 6 ≤ (keyVal &&& 7#64).toNat := by simpa [BitVec.ule] using hwt_ge_b
            omega
          obtain ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ := loopU_err_of_dk protoPrefixStep_epochDirectionPB_mergeField
            hdv0 hlen_le hgt (decodeKey_err_of_wt_ge6 hdv_k hhi hwt_ge) hloop_eq hb rfl
          sep_apply (ed_uninit_48_for_8_8_32 (ab 0))
          sep_apply (epochDirFlexOwn_to_own curF block msgPtr curM)
          prog_steps_block; dsimp only [Val.encodeLE]
          exact Entails.trans (by sep_perm)
            (wp_b4_sub_u64 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
              hlin .lengthDelimited curM rest 3 (by decide) (keyVal &&& 7#64) curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
        · rename_i hwt_lt_b
          have hwt_lt : (keyVal &&& 7#64).toNat < 6 := by
            have : ¬ (6 ≤ (keyVal &&& 7#64).toNat) := by simpa [BitVec.ule] using hwt_lt_b
            omega
          prog_steps_block; prog_branch
          · rename_i htag0_b
            obtain ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ := loopU_err_of_dk protoPrefixStep_epochDirectionPB_mergeField
              hdv0 hlen_le hgt (decodeKey_err_of_zero_tag hdv_k hhi hwt_lt (by simpa using htag0_b)) hloop_eq hb rfl
            prog_steps_block
            exact Entails.trans (by sep_perm)
              (wp_b4_sub_nil deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
                hlin .lengthDelimited curF curM rest 5 (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
          · rename_i htag_ne_b
            obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi hwt_lt (by simpa using htag_ne_b)
            exact Entails.trans (by sep_perm)
              (wp_tag_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
                rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f
                curPhys curSlots hcur_le hgt hlt_dv hwt_tr8 hloop_eq hb
                (fun f' m' c' p' s' hlt hle => ih c'.length (by omega) f' m' c' p' s' (Nat.le_refl _) hle)
                (keyVal.truncate 32 >>> 3) hdk)

private theorem wp_entry (ab : AllocaId → BitVec 64) (wt : WireType) (wtVal : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hwt_tr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt fr0 msg bs 98).isSome = true)
    (hphys : edPhysNeed deps fr0 msg bs wt ≤ physAvail)
    (hslots : edSlotsNeed deps fr0 msg bs wt ≤ slotsAvail) :
    (ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn fr0 block msgPtr msg ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    (edCtx deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt).wpBlk 0
      [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr] := by
  have hmax_lt := deps.h_maxWireLen_lt
  have ⟨hep1, hep2, hep3⟩ := deps.errPhys_bounds; have ⟨hes1, hes2, hes3⟩ := deps.errSlots_bounds
  sep_apply (prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs)
  prog_steps_block; prog_branch
  · rename_i hwt_ne_b
    have hwt_ne : wt ≠ .lengthDelimited := ed_wt_ne_ld hwt_tr (by simpa using hwt_ne_b)
    have hlin := entry_err_wt_is_linear hwt_ne hcan
    have hnone : mergeMessageBin EpochDirectionPB.mergeField wt msg bs 97 = none := by
      cases wt <;> first | exact absurd rfl hwt_ne | rfl
    obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_epochDirectionPB_mergeField hnone
    have hp_need : 2 * deps.errPhys ≤ edPhysNeed deps fr0 msg bs wt := by
      subst hlin; simp only [edPhysNeed, msgPhysNeedU, mergePhysNeed, hmm]; omega
    have hs_need : 2 * deps.errSlots ≤ edSlotsNeed deps fr0 msg bs wt := by
      subst hlin; simp only [edSlotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed, hmm]; omega
    sep_apply (ed_uninit_48_for_b5 (ab 0))
    sep_apply (epochDirFlexOwn_to_own fr0 block msgPtr msg)
    prog_steps_block
    simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte]
    rw [ed_leBytes16_insert (wtVal.truncate 8)]
    exact Entails.trans (by sep_perm)
      (wp_b6_sub deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
        hlin wt msg bs 6 (by decide) [wtVal.truncate 8, 2#8] (by simp)
        physAvail slotsAvail e hab0 hmm (by omega) (by omega) (by omega) (by omega))
  · rename_i hwt_eq_b
    have hwt_ld : wt = .lengthDelimited := ed_wt_eq_ld hwt_tr (by simpa using hwt_eq_b)
    subst hwt_ld
    have ⟨hdv_p, hdv_s⟩ := need_ge_varint_u deps (by omega : 1 ≤ 1) hphys hslots
    prog_steps_block; dsimp only [edCtx]
    prog_ext_call! (ed_call_dv deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max
      (entry_dv_ok_or_lin hcan)) => (r0, r1)
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · dsimp only
      refine sep_elim_exists_l fun pa' => sep_elim_exists_l fun sa' => sep_elim_pure_l fun ⟨hr0, hpa_dv, hsa_dv⟩ => ?_
      simp only [List.headD_cons] at hr0
      have hlin := entry_err_dv_is_linear hdv0 hcan
      have ⟨e, hmm⟩ : ∃ e, mergeMessage EpochDirectionPB.mergeField .lengthDelimited msg bs 98 = .error e :=
        ⟨edv, by simp [mergeMessage, checkWireType, hdv0, Bind.bind, Except.bind]⟩
      have hp_need : 2 * deps.errPhys ≤ edPhysNeed deps fr0 msg bs .lengthDelimited := by
        subst hlin; simp only [edPhysNeed, msgPhysNeedU, mergePhysNeed, hmm]; omega
      have hs_need : 2 * deps.errSlots ≤ edSlotsNeed deps fr0 msg bs .lengthDelimited := by
        subst hlin; simp only [edSlotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed, hmm]; omega
      prog_steps_block
      rw [hr0]; simp only [show ((1#64 &&& 1#64 != 0#64) = true) = True from by decide, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (wp_b7_flex deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          .lengthDelimited fr0 msg r1 pa' sa' e hab0 hmm (by omega) (by omega))
    · dsimp only
      refine sep_elim_pure_l fun ⟨hr0, hr1⟩ => ?_
      simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero] at hr0 hr1
      have ⟨hr0_lt, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      prog_steps_block
      rw [hr0]; simp only [show ((0#64 &&& 1#64 != 0#64) = true) = False from by decide, ↓reduceIte]
      subst r1
      sep_apply (ed_subCur_open bufPtrPtr slicePtr dataPtr bs rest0)
      prog_steps_block
      sep_apply (ed_subCur_close bufPtrPtr slicePtr dataPtr bs rest0)
      prog_branch
      · rename_i huge
        have hlen_le : len.toNat ≤ rest0.length := by
          have : len.toNat ≤ (BitVec.ofNat 64 rest0.length).toNat := by simpa [BitVec.ule] using huge
          simp only [BitVec.toNat_ofNat] at this; rwa [Nat.mod_eq_of_lt hr0_lt64] at this
        rw [sub_len_bv_u hr0_lt64 hlen_le]
        have hb0 := loopBudgetU_init protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hcan hphys hslots
        exact Entails.trans (by sep_perm)
          (wp_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
            rest0 len hab0 hbs_max hdv0 hr0_sub (Nat.le_of_lt hr0_lt) hlen_le
            rest0.length fr0 msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) rfl hb0)
      · rename_i hlt_b
        have hlen_gt : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ (BitVec.ofNat 64 rest0.length).toNat) := by simpa [BitVec.ule] using hlt_b
          simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hr0_lt64] at this; omega
        have hlin := entry_err_len_is_linear hdv0 hlen_gt hcan
        have ⟨e, hmm⟩ : ∃ e, mergeMessage EpochDirectionPB.mergeField .lengthDelimited msg bs 98 = .error e :=
          ⟨.bufferUnderflow, by simp [mergeMessage, checkWireType, hdv0,
            CryptoVerification.SpqrV1.Prost.MessageMerge.takeExact_eq_take_drop,
            Nat.not_le.mpr hlen_gt, Bind.bind, Except.bind]⟩
        have hp_need : 2 * deps.errPhys ≤ edPhysNeed deps fr0 msg bs .lengthDelimited := by
          subst hlin; simp only [edPhysNeed, msgPhysNeedU, mergePhysNeed, hmm]; omega
        have hs_need : 2 * deps.errSlots ≤ edSlotsNeed deps fr0 msg bs .lengthDelimited := by
          subst hlin; simp only [edSlotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed, hmm]; omega
        prog_steps_block
        exact Entails.trans (by sep_perm)
          (wp_b4_sub_nil deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
            hlin .lengthDelimited fr0 msg rest0 7 (by decide) physAvail slotsAvail e hab0 hmm
            (by omega) (by omega) (by omega) (by omega))

end EpochDirV5

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<EpochDirection>`
(`depth = 98`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
public theorem merge_epoch_direction_unified_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (fr0 : Bool × Bool) (msg : EpochDirectionPB)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt fr0 msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeEpochDirectionAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ m => EpochDirFlexOwn fr0 b p m) EpochDirectionPBOwn
        EpochDirectionPB.mergeField heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail
        (msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98)
        (msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98)
        (deps.stackNeedU 0 5360)) := by
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    ⌜(xs.headD 0#64).truncate 8 = wt.toU32.truncate 8 ∧ xs.getD 1 0#64 = msgPtr ∧
      xs.getD 2 0#64 = bufPtrPtr ∧ edPhysNeed deps fr0 msg bs wt ≤ physAvail ∧
      edSlotsNeed deps fr0 msg bs wt ≤ slotsAvail⌝ ∗
      EpochDirFlexOwn fr0 block msgPtr msg ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    let r0 := rs.headD 0#64
    match mergeMessage EpochDirectionPB.mergeField wt msg bs 98 with
    | .ok (m', bs') =>
      ∃ₛ pa' sa', ⌜r0 = 0#64 ∧ physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa' ∧
        slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa'⌝ ∗
        EpochDirectionPBOwn block msgPtr .full m' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ mErr pa' sa', ⌜physAvail - edPhysNeed deps fr0 msg bs wt ≤ pa' ∧
        slotsAvail - edSlotsNeed deps fr0 msg bs wt ≤ sa'⌝ ∗
        EpochDirectionPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 1 ∗ heap pa' sa'
  refine abiCallOk_of_wpProgCall_gpr
    (sym := edSelfSym) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64)
    (hLinked := ed_progLinked deps bufPtrPtr slicePtr dataPtr dq bs hcode hven)
    (hLookup := rfl) (hStack := Nat.le_refl _) (preFn := preFn) (postFn := postFn)
    (hPre := fun rb => by
      simp only [prostMessageMergeUnifiedSpec, aapcs64GprVals, preFn, List.headD_cons,
        List.getD_cons_zero, List.getD_cons_succ]
      refine AtomSep.pure_sepConj_elim_left fun h => AtomSep.pure_sepConj_intro_left ?_ (Entails.refl _)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
    (hPost := fun rb rb' => by
      simp only [prostMessageMergeUnifiedSpec, aapcs64GprVals, postFn, List.headD_cons]
      cases mergeMessage EpochDirectionPB.mergeField wt msg bs 98 <;> exact Entails.refl _)
    (hWp := fun xs hlen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
      simp only [preFn, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ]
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨hwt_tr, hx1, hx2, hphys, hslots⟩ => ?_
      subst x1 x2
      prog_inline; intro ab _
      change ((_ ∗ (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp)) ⊢ _)
      refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (sep_elim_pure_l fun hab0 => ?_)
      exact Entails.trans (by sep_perm)
        (wp_entry deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          wt x0 hab0 hwt_tr hbs_max hcan hphys hslots))

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<EpochDirection>`
(`depth = 98`, `maxStack = 1`). -/
public theorem merge_epoch_direction_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : EpochDirectionPB) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeEpochDirectionAtom.id) ctx
      (prostMessageMergeSpec EpochDirectionPBOwn EpochDirectionPB.mergeField
        m.Heap m.Block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed EpochDirectionPB.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 98)
        (mergeSlotsNeed EpochDirectionPB.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 98)
        (deps.levelStackNeed 0)) :=
  merge_epoch_direction_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr
    dataPtr dq (false, false) msg bs physAvail slotsAvail wt hbs_max (fun h => nomatch h) hcode hven

end LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch
