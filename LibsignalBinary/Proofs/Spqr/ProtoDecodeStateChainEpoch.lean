/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DecodeStateDecomp
import LibsignalBinary.Proofs.Wire.Prost
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b

/-!
# SPQR v1.6.0 Tag 2 Error Funnels & Inlined `ChainEpochPB::merge` (`ProtoDecodeStateChainEpoch`)

ProofLib V5 (`wpBlockTerm` + `ipm` + `dsExt`) proofs for:
- All `ChainPB` error funnels (`B128`, `B142..B145`, `B162..B166`, `B193..B202`) -> `wp_ds_167`
- All `ChainEpochPB` drop & error funnels (`B148..B161`, `B197`, `B203..B207`, `B209`)
- `ChainEpochPB` `RawVec::grow_one` + 112-byte NEON append copy (`B42..B43`, `B90`)
- Inlined `ChainEpochPB::merge` loop & `links` entry (`B39..B41`, `B68..B85`, `B88..B89`)
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero
  bupd_mono bupd_frame_l bupd_frame_r length_leBytes64 length_leBytes32 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps wpTerm wpBlockStep wpBlockTerm uninitBupd_bupd)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open GeneratedLean.VDec.SpqrV5DecodeStateDecomp (spqrDecodeState_l2)
open CryptoVerification.LibsignalSpqrV1 (
  EpochDirectionPB ChainEpochPB ChainPB PqRatchetState spqrDecodeState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey skipField mergeMessage mergeOptMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptVersionNegotiationPBOwn
  EpochDirectionPBOwn OptEpochDirectionPBOwn ChainEpochPBOwn ChainEpochPBSliceOwn
  OptChainPBOwn OptChainParamsPBOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word PqRatchetStatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots mergePhysNeed mergeSlotsNeed
  decodeVarint_suffix skipField_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_ok mergeOptMessage_err)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (
  wt_not_lt6 wt_lt6 ofNat_eq_iff err_ptr_ne_zero cap_add_one_ne_zero
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch (merge_epoch_direction_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_chainEpochPBOwn)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU
  EpochDirFlexOwn epochDirFlexOwn_false MaybeZeroCapByteVecOwn
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_message_merge_u_ok
  err_from_uninit_u_ok err_push_wrap_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (epochDirStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDepsU growEpochCostP growEpochCostS chainEpochPBSliceOwn_append_singleton
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (
  dsProg dsExt DsAllocaOk dsAllocaOk_1312 dsPost DsWp dsLoopArgs
  ptsToUninit_split_len ptsTo_u64_to_uninit add_bnd_v5
  wpOps_progCall_bupd wpOps_progStore_bupd wpOps_progLoad_bupd wpOps_progCall_materialize_uninit
  ds_call_dealloc ds_call_errFrom ds_call_errPush ds_call_decodeVarint
  ds_call_skipField ds_call_subMessageMerge ds_call_growEpoch
  forget_sub_cursor wp_ds_167
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (
  add_off_bnd u_split0 u_split pts_split_at pts_join0 bupd_uninit_pts
  top_linear_slack sub_len_bv ptsTo_112_q128 uninit_112_q128
  epochDirectionFlex_default_of_writes epochDirection_drop_bupd epochDirection_hdrs_to_uninit
  optEpochDirection_none_to_uninit cap_eq_zero_of_cbz cap_ne_zero_of_not_cbz
  ChainFlexOwn chainFlexOwn_to_own epochDirection_expose_cap
  subCursor_expose_len sub_cursor_eq_drop and7_eq2_iff_truncate8
  protoPrefixStep_chainEpochPB_mergeField
  mergeMessage_err_of_wt mergeMessage_err_of_dv mergeMessage_err_of_underflow
  mergeMessage_err_of_eof mergeMessage_ok_of_exit mergeMessage_err_of_dk
  mergeMessage_err_of_field mergeLoopBin_step_ok
  LinksEntryBudgetU EpLoopBudgetU ep_linear_slack_k
  linksEntryBudgetU_lin_of_wt linksEntryBudgetU_has_dv linksEntryBudgetU_lin_of_dv_err
  linksEntryBudgetU_lin_of_underflow linksEntryBudgetU_to_epLoop
  epLoopBudgetU_exit epLoopBudgetU_lin_of_eof epLoopBudgetU_has_varint
  epLoopBudgetU_lin_of_dk_err epLoopBudgetU_lin_of_skip epLoopBudgetU_lin_of_field_err
  epLoopBudgetU_ed_step epLoopBudgetU_ed_advance
)

/-! ## 1. Pure Helpers, 112B NEON Chunks, & Shared State Abbreviations -/

private abbrev kindWord (k : Nat) : BitVec 64 := 0x8000000000000000#64 + BitVec.ofNat 64 k

private abbrev q128Pts7 (base : BitVec 64) (off : Nat) (qs : Fin 7 → BitVec 128) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (qs 0)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (qs 1)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes128 (qs 2)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 48)) .full (leBytes128 (qs 3)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 64)) .full (leBytes128 (qs 4)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 80)) .full (leBytes128 (qs 5)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 96)) .full (leBytes128 (qs 6))

private theorem ptsTo_112_exists_q128 (raw : List (BitVec 8)) (hlen : raw.length = 112) :
    ∃ qs : Fin 7 → BitVec 128,
      ∀ (base : BitVec 64) (off : Nat),
        q128Pts7 base off qs = ptsTo (base + BitVec.ofNat 64 off) .full raw := by
  refine ⟨fun i => word128OfBytesLE (raw.drop (i.val * 16)) 0, fun base off => ?_⟩
  rw [ptsTo_112_q128 (base + BitVec.ofNat 64 off) raw hlen]
  dsimp only [q128Pts7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem uninit_2c0_split4 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab0 + 0x2c0#64) 0x70 ∗ ptsToUninit (ab0 + 0x330#64) 0xf8 ∗
       ptsToUninit (ab0 + 0x428#64) 0x30 ∗ ptsToUninit (ab0 + 0x458#64) 0xb8) := by
  rw [u_split ab0 0x2c0 0x70 0x1e0 0x250, u_split ab0 0x330 0xf8 0xe8 0x1e0,
      u_split ab0 0x428 0x30 0xb8 0xe8]

private theorem uninit_2c0_err48 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab0 + 0x2c0#64) 8 ∗ ptsToUninit (ab0 + 0x2c8#64) 40 ∗
       ptsToUninit (ab0 + 0x2f0#64) 0x220) := by
  rw [u_split ab0 0x2c0 48 0x220 0x250, u_split ab0 0x2c0 8 40 48, sepConj_assoc]

private theorem uninit_428_err48 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0x428#64) 0x30 =
      (ptsToUninit (ab0 + 0x428#64) 8 ∗ ptsToUninit (ab0 + 0x430#64) 40) :=
  u_split ab0 0x428 8 40 0x30

private theorem join_init_err (p : BitVec 64) (w : BitVec 64) (pay : List (BitVec 8))
    (hpl : pay.length ≤ 40) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full pay) =
      ptsTo p .full (leBytes64 w ++ pay) := by
  have h := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := pay)
    (by rw [length_leBytes64]; omega)).symm
  rwa [length_leBytes64] at h

private theorem leBytes16_insert8_2 (w : BitVec 64) :
    leBytes16 (((BitVec.zeroExtend 16 (w.truncate 8)) &&& ~~~((255#16) <<< 8)) |||
      (((BitVec.zeroExtend 16 (2#8)) &&& 255#16) <<< 8)) =
      [w.truncate 8, 2#8] := by
  generalize w.truncate 8 = b
  revert b; decide

private theorem chainEpoch_open (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64) (ep : ChainEpochPB) :
    ChainEpochPBOwn block (ab0 + 0x2c0#64) .full ep ⊢
      ⌜(ab0 + 0x2c0#64).toNat + 0x70 ≤ 2 ^ 64⌝ ∗
      OptEpochDirectionPBOwn block (ab0 + 0x2c0#64) .full ep.send ∗
      OptEpochDirectionPBOwn block (ab0 + 0x2f8#64) .full ep.recv := by
  dsimp only [ChainEpochPBOwn]
  rw [show (ab0 + 0x2c0#64) + 0x38#64 = ab0 + 0x2f8#64 by bv_omega]
  exact Entails.rfl

private theorem ptsToU64_eq_ptsTo_at {a b v : BitVec 64} (h : a = b) :
    ptsToU64 a .full v = ptsTo b .full (leBytes64 v) := by
  subst h; rfl

private theorem chainFlex_open (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ab0 : BitVec 64) (ch : ChainPB) :
    ChainFlexOwn exactCap fr block (ab0 + 0x190#64) ch ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜(ab0 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64 ∧ ch.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64 ∧
          (exactCap = true → cap = if ch.links.length = 0 then 0 else 4)⌝ ∗
        ptsTo (ab0 + 0x190#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsToU64 (ab0 + 0x198#64) .full bufPtr ∗
        ptsTo (ab0 + 0x1a0#64) .full (leBytes64 (BitVec.ofNat 64 ch.links.length)) ∗
        (if cap = 0 then emp
         else ChainEpochPBSliceOwn block bufPtr .full ch.links ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (ch.links.length * 112)) ((cap - ch.links.length) * 112) ∗
              block bufPtr (cap * 112)) ∗
        MaybeZeroCapByteVecOwn fr block (ab0 + 0x1a8#64) ch.nextRoot ∗
        ptsToU64 (ab0 + 0x1c0#64) .full ch.currentEpoch ∗
        ptsToU64 (ab0 + 0x1c8#64) .full ch.sendEpoch ∗
        OptChainParamsPBOwn (ab0 + 0x1d0#64) .full ch.params ∗
        ptsToU32 (ab0 + 0x1dc#64) .full ch.direction := by
  dsimp only [ChainFlexOwn]
  simp only [show (ab0 + 0x190#64) + 8#64 = ab0 + 0x198#64 by bv_omega,
             show (ab0 + 0x190#64) + 0x10#64 = ab0 + 0x1a0#64 by bv_omega,
             show (ab0 + 0x190#64) + 0x18#64 = ab0 + 0x1a8#64 by bv_omega,
             show (ab0 + 0x190#64) + 0x30#64 = ab0 + 0x1c0#64 by bv_omega,
             show (ab0 + 0x190#64) + 0x38#64 = ab0 + 0x1c8#64 by bv_omega,
             show (ab0 + 0x190#64) + 0x40#64 = ab0 + 0x1d0#64 by bv_omega,
             show (ab0 + 0x190#64) + 0x4c#64 = ab0 + 0x1dc#64 by bv_omega]
  exact Entails.rfl

private theorem leBytes128_zero_eq :
    leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by
  decide

private theorem optEpochDirection_none_prep_bupd (ptr : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 48) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 8 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗
        ptsToUninit (ptr + 0x20#64) 8 ∗ ptsToUninit (ptr + 0x28#64) 8 ∗
        ptsToUninit (ptr + 0x30#64) 4 ∗ ptsTo (ptr + 0x34#64) .full (tail.drop 44)) := by
  rw [pts_split_at (ptr + 8#64) 44 tail (by omega), BitVec.add_assoc, ← sepConj_assoc]
  dsimp only [ptsToU64]; rw [pts_join0 ptr 8 _ _ (length_leBytes64 _) (by simp [htail])]
  refine Entails.trans (sepConj_mono_left _ (bupd_uninit_pts ptr _ 52 (by simp [htail])))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [u_split0 ptr 8 44 52, u_split ptr 8 8 36 44, u_split ptr 0x10 16 20 36,
      u_split ptr 0x20 8 12 20, u_split ptr 0x28 8 4 12]
  ipm enter as [[h0, [h1, [h2, [h3, [h4, h5]]]]], h6]; ipm frame!

private theorem optEd_none_open (block : BitVec 64 → Nat → SepProp) (base : BitVec 64) (off : Nat) :
    OptEpochDirectionPBOwn block (base + BitVec.ofNat 64 off) .full none ⊢
      ∃ₛ tail : List (BitVec 8),
        ⌜(base + BitVec.ofNat 64 off).toNat + 56 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
        ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail := by
  unfold OptEpochDirectionPBOwn ptsToU64
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Entails.rfl

private theorem optEd_some_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (pb : EpochDirectionPB) :
    OptEpochDirectionPBOwn block ptr .full (some pb) ⊢ EpochDirectionPBOwn block ptr .full pb :=
  Entails.rfl

private theorem optEd_none_to_uninit_at (base : BitVec 64) (off : Nat) {tail : List (BitVec 8)}
    (htail : tail.length = 48) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 0x38 := by
  have h := optEpochDirection_none_to_uninit (base + BitVec.ofNat 64 off) htail
  dsimp only [ptsToU64] at h
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

private theorem optEd_none_prep_bupd_at (base : BitVec 64) (off : Nat) {tail : List (BitVec 8)}
    (htail : tail.length = 48) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 off) 8 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 8)) 8 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x10)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x20)) 8 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x28)) 8 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 4 ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x34)) .full (tail.drop 44)) := by
  have h := optEpochDirection_none_prep_bupd (base + BitVec.ofNat 64 off) htail
  dsimp only [ptsToU64] at h
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem ed_hdrs_to_uninit_at (base : BitVec 64) (off : Nat) (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 w0) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (leBytes64 w1) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes64 w2) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x18)) .full (leBytes64 w3) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes64 w4) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x28)) .full (leBytes64 w5) ∗
     ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 8) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 0x38 := by
  have h := epochDirection_hdrs_to_uninit (base + BitVec.ofNat 64 off) w0 w1 w2 w3 w4 w5
  dsimp only [ptsToU64] at h
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem chainEpoch_fold_dir (isSend : Bool) {block : BitVec 64 → Nat → SepProp} (sp : BitVec 64)
    (sendOpt recvOpt : Option EpochDirectionPB) (ed : EpochDirectionPB)
    (hb : (sp + 0x2c0#64).toNat + 0x70 ≤ 2 ^ 64) :
    (EpochDirectionPBOwn block (sp + (if isSend then 0x2c0#64 else 0x2f8#64)) .full ed ∗
     OptEpochDirectionPBOwn block (sp + (if isSend then 0x2f8#64 else 0x2c0#64)) .full
       (if isSend then recvOpt else sendOpt)) ⊢
    ChainEpochPBOwn block (sp + 0x2c0#64) .full
      (if isSend then { send := some ed, recv := recvOpt } else { send := sendOpt, recv := some ed }) := by
  unfold ChainEpochPBOwn OptEpochDirectionPBOwn
  rw [show (sp + 0x2c0#64) + 0x38#64 = sp + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
  cases isSend <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · ipm enter as [h1, h2]; ipm goal split; · exact hb
    · ipm frame!
  · exact pure_sepConj_intro_left hb Entails.rfl

public theorem pq_reclose_chain_flex (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ab0 : BitVec 64) (curM : PqRatchetState) (ch : ChainPB)
    (hb : (ab0 + 0x160#64).toNat + 0x160 ≤ 2 ^ 64) :
    (OptVersionNegotiationPBOwn block (ab0 + 0x160#64) .full curM.versionNegotiation ∗
     ChainFlexOwn exactCap fr block (ab0 + 0x190#64) ch ∗
     OptPqRatchetInnerPBOwn block (ab0 + 0x1e0#64) .full curM.inner) ⊢
    PqRatchetStatePBOwn block (ab0 + 0x160#64) .full { curM with chain := some ch } := by
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (chainFlexOwn_to_own exactCap fr block _ ch))) ?_
  unfold PqRatchetStatePBOwn OptChainPBOwn
  rw [show (ab0 + 0x160#64) + 0x30#64 = ab0 + 0x190#64 by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x160#64) + 0x80#64 = ab0 + 0x1e0#64 by rw [BitVec.add_assoc]; rfl]
  exact pure_sepConj_intro_left hb Entails.rfl

/-- Canonical 11-parameter loop argument vector for `B30` (`ChainPB` loop head). -/
public abbrev dsChainLoopArgs (ab : AllocaId → BitVec 64) (sretPtr : BitVec 64)
    (v8 : BitVec 128) (limit_ch : BitVec 64) : List Val :=
  dsLoopArgs ab sretPtr v8 ++ [.int .w64 limit_ch]

/-- Canonical 10-parameter base argument vector for `B40`/`B42` (drops `8#64` from `dsChainLoopArgs`). -/
public abbrev dsEpBaseArgs (ab : AllocaId → BitVec 64) (sretPtr : BitVec 64)
    (v8 : BitVec 128) (limit_ch : BitVec 64) : List Val :=
  [.int .w64 sretPtr, .int .w64 (ab 1 + 8#64), .int .w64 0x8000000000000006#64,
   .int .w64 (ab 0 + 0x160#64), .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1e0#64),
   .int .w64 nicheMinus2Word, .int .w64 1#64, .v128 v8, .int .w64 limit_ch]

/-- Shorthand for error-funnel common resources (alloca 0/1 uninit, `PqRatchetState`, `sret`, vec, heap). -/
public abbrev ChErrPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (_deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (stErr : PqRatchetState) (pa sa : Nat) : SepProp :=
  PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
  ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
  SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa

/-- Shorthand for live `Chain` loop resources (without the `0x2c0..0x510` scratch block). -/
public abbrev ChLivePre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (_deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (VecShell : SepProp)
    (curM : PqRatchetState) (fr : Bool) (curCh : ChainPB)
    (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur ∗
  ptsTo dataPtr dq bs ∗ VecShell ∗
  OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
  ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) curCh ∗
  OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
  ptsToUninit sretPtr 0x160 ∗ heap pa sa

private theorem entails_ite_right {c : Prop} [Decidable c] {P Q1 Q2 : SepProp}
    (ht : c → P ⊢ Q1) (hf : ¬c → P ⊢ Q2) : P ⊢ (if c then Q1 else Q2) := by
  split_ifs with h <;> [exact ht h; exact hf h]

local macro "v5_branch" h:ident : tactic =>
  `(tactic| v5_ipm_do (refine entails_ite_right (fun $h => ?_) (fun $h => ?_)))

private theorem wpOps_progPure_bupd {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {p : ProofLib.V4.CorePureOp} {a : List ProofLib.V4.VarId} {ops : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    (hK : ∀ env', (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit ops env' k) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit ops env' k) :
    (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.pure p a :: ops) env k) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.pure p a :: ops) env k := by
  dsimp only [wpOps, ProofLib.V4.wpOp]
  cases p with
  | bin bop w =>
    dsimp only; split_ifs
    · rw [(progArch arm64V4Arch .erased P ext cfg onExit).emitLeak_erased]
      change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
      rw [emp_sepConj]; exact hK _
    · exact hK _
  | _ => exact hK _

/-- Helper `bupd` elimination for any `DsWp` block starting with 1 pure op + `.load`. -/
private theorem dsWp_bupd_of_pure_load {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (bid : Nat) (args : List Val)
    (hBlk : ∃ ps p a w v ops t, spqrDecodeState_l2.blocks[bid]? =
      some { params := ps, ops := .pure p a :: .load w v :: ops, term := t }) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  rcases hBlk with ⟨ps, p, a, w, v, ops, t, hEq⟩
  rw [hEq]
  rw [A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  exact wpOps_progPure_bupd fun _ => wpOps_progLoad_bupd

/-- Helper `bupd` elimination for any `DsWp` block starting with 1 pure op + `.store`. -/
private theorem dsWp_bupd_of_pure_store {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (bid : Nat) (args : List Val)
    (hBlk : ∃ ps p a w av vv ops t, spqrDecodeState_l2.blocks[bid]? =
      some { params := ps, ops := .pure p a :: .store w av vv :: ops, term := t }) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  rcases hBlk with ⟨ps, p, a, w, av, vv, ops, t, hEq⟩
  rw [hEq]
  rw [A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  exact wpOps_progPure_bupd fun _ => wpOps_progStore_bupd

/-- Helper `bupd` elimination for `B151` (4 pure ops then `.store`). -/
private theorem dsWp_151_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (args : List Val) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 151 args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 151 args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  have ⟨p1, a1, p2, a2, p3, a3, p4, a4, w, av, vv, ops, t, hEq⟩ :
      ∃ p1 a1 p2 a2 p3 a3 p4 a4 w av vv ops t, spqrDecodeState_l2.blocks[151]? =
      some { params := [.int .w64, .int .w64, .int .w64],
             ops := .pure p1 a1 :: .pure p2 a2 :: .pure p3 a3 :: .pure p4 a4 :: .store w av vv :: ops,
             term := t } := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rw [hEq]
  rw [A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  exact wpOps_progPure_bupd fun _ => wpOps_progPure_bupd fun _ =>
    wpOps_progPure_bupd fun _ => wpOps_progPure_bupd fun _ => wpOps_progStore_bupd

/-- Helper `bupd` elimination for `B197` (3 pure ops then `.store`). -/
private theorem dsWp_197_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (args : List Val) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 197 args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 197 args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  have ⟨p1, a1, p2, a2, p3, a3, w, av, vv, ops, t, hEq⟩ :
      ∃ p1 a1 p2 a2 p3 a3 w av vv ops t, spqrDecodeState_l2.blocks[197]? =
      some { params := [.int .w64, .int .w64, .int .w64, .int .w64],
             ops := .pure p1 a1 :: .pure p2 a2 :: .pure p3 a3 :: .store w av vv :: ops,
             term := t } := ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rw [hEq]
  rw [A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  exact wpOps_progPure_bupd fun _ => wpOps_progPure_bupd fun _ =>
    wpOps_progPure_bupd fun _ => wpOps_progStore_bupd

/-- Helper `bupd` elimination for `B153` (branches to `B155` or `B154`, both starting with 1 pure op + `.load`). -/
private theorem dsWp_153_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (args : List Val) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 153 args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 153 args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  have ⟨p1, a1, p2, a2, v, c1, c2, hEq⟩ :
      ∃ p1 a1 p2 a2 v c1 c2, spqrDecodeState_l2.blocks[153]? =
      some { params := [.int .w64, .int .w64, .int .w64, .int .w64],
             ops := [.pure p1 a1, .pure p2 a2],
             term := .condBr v 155 c1 154 c2 } := ⟨_, _, _, _, _, _, _, rfl⟩
  rw [hEq]
  rw [A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  refine wpOps_progPure_bupd fun _ => wpOps_progPure_bupd fun _ => ?_
  dsimp only [wpOps, wpTerm]
  split_ifs
  · rw [A.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
    rw [emp_sepConj]
    exact dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 155 _ ⟨_, _, _, _, _, _, _, rfl⟩
  · rw [A.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
    rw [emp_sepConj]
    exact dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 154 _ ⟨_, _, _, _, _, _, _, rfl⟩

/-- Helper `bupd` elimination for `B205` (6 pure ops then `.call`). -/
private theorem dsWp_205_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (args : List Val) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 205 args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 205 args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  have ⟨p1, a1, p2, a2, p3, a3, p4, a4, p5, a5, p6, a6, s, cc, av, ops, t, hEq⟩ :
      ∃ p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 p6 a6 s cc av ops t, spqrDecodeState_l2.blocks[205]? =
      some { params := [.int .w64, .int .w64, .int .w64, .int .w64],
             ops := .pure p1 a1 :: .pure p2 a2 :: .pure p3 a3 :: .pure p4 a4 ::
                    .pure p5 a5 :: .pure p6 a6 :: .call s cc av :: ops,
             term := t } := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rw [hEq]
  rw [A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  exact wpOps_progPure_bupd fun _ => wpOps_progPure_bupd fun _ =>
    wpOps_progPure_bupd fun _ => wpOps_progPure_bupd fun _ =>
    wpOps_progPure_bupd fun _ => wpOps_progPure_bupd fun _ => wpOps_progCall_bupd

section ChainEpochBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)

/-- Shorthand for the `0x2c0..0x510` scratch block holding a live `ChainEpochPB` at `0x2c0`. -/
private abbrev EpScratch (ep : ChainEpochPB) : SepProp :=
  ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full ep ∗
  ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗
  ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
  ptsToUninit (ab 0 + 0x458#64) 0xb8

/-- Continuation back to the `ChainPB` loop head `B30` after `links` append succeeds. -/
@[expose] public def ChainB30Cont (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (rest_f : List (BitVec 8)) (limit_ch : BitVec 64) : Prop :=
  ∀ (ep : ChainEpochPB) (rest_f' : List (BitVec 8)) (pa' sa' : Nat) (v8' : BitVec 128),
    ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
      .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f') →
    rest_f'.length < rest_f.length → v8'.truncate 64 = 1#64 →
    (mode = .linear →
      physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
      slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa') →
    (mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa') →
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr
        { curCh with links := curCh.links ++ [ep] } rest_f' pa' sa' ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      30 (dsChainLoopArgs ab sretPtr v8' limit_ch)

/-- Continuation at `B71` for the inlined `ChainEpochPB::merge` inner loop. -/
private def EpB71Cont (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (rest_f rest_ep0 : List (BitVec 8)) (len_ep limit_ch : BitVec 64)
    (epFuel : Nat) : Prop :=
  ∀ (curEp : ChainEpochPB) (cur_ep : List (BitVec 8)) (pa_ep sa_ep : Nat) (v8' : BitVec 128),
    cur_ep.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel →
    cur_ep.length ≤ rest_ep0.length → v8'.truncate 64 = 1#64 →
    mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98 →
    EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep →
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh cur_ep pa_ep sa_ep ∗
      EpScratch (block := block) ab curEp) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      71 [.int .w64 sretPtr, .int .w64 (ab 1 + 8#64), .int .w64 0x8000000000000006#64,
          .int .w64 (ab 0 + 0x160#64), .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1e0#64),
          .int .w64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
          .int .w64 nicheMinus2Word, .int .w64 1#64, .v128 v8',
          .int .w64 limit_ch, .int .w64 (ab 0 + 0x2c0#64)]

/-! ## 2. `ChainPB` Error Funnels (`B166`, `B165`, `B164`, `B128`, `B142..B145`, `B163`, `B162`, `B193..B202`) -/

/-- `B166`: `DecodeError::from(ab 0 + 0x2c0)` -> `wp_ds_167` (`PqRatchetState.chain`). -/
private theorem wp_ds_166 (stErr : PqRatchetState) (tag : Nat) (payload : List (BitVec 8)) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htag : tag < 9) (hpl : payload.length ≤ 40)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 (kindWord tag)) ∗
     ptsTo (ab 0 + 0x2c8#64) .full payload ∗
     ptsToUninit (ab 0 + 0x2c8#64 + BitVec.ofNat 64 payload.length) (40 - payload.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 166 [.int .w64 sretPtr] := by
  have hab0 := hab.1
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; omega
  let initBs := leBytes64 (kindWord tag) ++ payload
  have hef := ds_call_errFrom (mcs := deps.calleeStackU) (ab 0 + 0x2c0#64) initBs 0 pa sa
    deps.codec.allocStack hef_stk (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  have hj := join_init_err (ab 0 + 0x2c0#64) (kindWord tag) payload hpl
  rw [show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by bv_omega] at hj
  have hu : (ab 0 + 0x2c0#64) + BitVec.ofNat 64 initBs.length =
      ab 0 + 0x2c8#64 + BitVec.ofNat 64 payload.length := by
    simp only [initBs, List.length_append, length_leBytes64]; bv_omega
  prog_steps_block
  prog_ext_call hef with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
      ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220)
  · dsimp only [ChErrPre, mkV4GprSpec, matchGprList]
    ipm enter as [[hpq, hu160, ha1, hsret, hvec, hh], htagw, hpay, hrem40, hu2f0]
    ipm goal split left [htagw, hpay, hrem40, hh]
    · ipm goal split
      · refine ⟨rfl, add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 48) (by omega),
          by simp [initBs]; omega, by simp [initBs], ?_, by omega, by omega⟩
        exact ⟨tag, by omega, by
          dsimp only [initBs]
          rw [List.take_append_of_le_length (by rw [length_leBytes64]),
              List.take_of_length_le (by rw [length_leBytes64])]⟩
      · rw [← hj, hu, show 48 - initBs.length = 40 - payload.length by simp [initBs]; omega]
        ipm frame!
    · ipm frame!
  · intro rets
    rcases rets with _ | ⟨v, rest⟩
    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
    · cases v with
      | int w boxPtr =>
        cases w with
        | w64 =>
          rcases rest with _ | ⟨_, _⟩
          · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
            prog_steps_block
            ipm enter as [[hu48, herr, hh1], [hpq, hu160, ha1, hsret, hvec, hu2f0]]
            have hm250 : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
                ptsToUninit (ab 0 + 0x2c0#64) 0x250 := (u_split (ab 0) 0x2c0 48 0x220 0x250).symm
            ipm goal apply by wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr 0
              (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide) hdec hab hsret_b
              (by omega) (by omega) (by omega) (by omega)
            rw [← hm250]; ipm frame!
          · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-- `B165`: store `kindWord tag` at `ab 0 + 0x2c0` -> `wp_ds_166`. -/
private theorem wp_ds_165 (stErr : PqRatchetState) (tag : Nat) (payload : List (BitVec 8)) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htag : tag < 9) (hpl : payload.length ≤ 40)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ptsToUninit (ab 0 + 0x2c0#64) 8 ∗
     ptsTo (ab 0 + 0x2c8#64) .full payload ∗
     ptsToUninit (ab 0 + 0x2c8#64 + BitVec.ofNat 64 payload.length) (40 - payload.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      165 [.int .w64 (kindWord tag), .int .w64 sretPtr] := by
  prog_steps_block
  ipm enter as [htagw, hpre, hpay, hrem40, hu2f0]
  ipm goal apply by wp_ds_166 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr tag payload pa sa
    hlin hdec hab hsret_b htag hpl hp2 hs2 hpa_rem hsa_rem
  dsimp only [Val.encodeLE]; ipm frame!

local macro "def_ds_ch_err_wrap" name:ident bid:num tagNum:num isU64:num args:term : command => do
  let u64 := isU64.getNat != 0
  if !u64 then
    `(
      public theorem $name (stErr : PqRatchetState) (pa sa : Nat)
          (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
          (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
          (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
          (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
          (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
          (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
          DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $bid $args := by
        rw [uninit_2c0_err48 (ab 0)]
        prog_steps_block
        ipm enter as [hpre, [hu8, [hu40, hu2f0]]]
        ipm goal apply by wp_ds_165 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr $tagNum [] pa sa
          hlin hdec hab hsret_b (by decide) (by decide) hp2 hs2 hpa_rem hsa_rem
        simp only [AtomSep.ptsTo_nil, List.length_nil, BitVec.add_zero, Nat.sub_zero]; ipm frame!
    )
  else
    let payId := Lean.mkIdent `payWord
    `(
      public theorem $name (stErr : PqRatchetState) ($payId:ident : BitVec 64) (pa sa : Nat)
          (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
          (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
          (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
          (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
          (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
          (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
          DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $bid $args := by
        rw [uninit_2c0_err48 (ab 0), u_split (ab 0) 0x2c8 8 32 40]
        prog_steps_block
        ipm enter as [hpay, hpre, [hu8, [hu32, hu2f0]]]
        ipm goal apply by wp_ds_165 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr $tagNum (leBytes64 $payId)
          pa sa hlin hdec hab hsret_b (by decide) (by rw [length_leBytes64]; decide) hp2 hs2 hpa_rem hsa_rem
        rw [length_leBytes64, show (ab 0 + 0x2c8#64) + BitVec.ofNat 64 8 = ab 0 + 0x2d0#64 by bv_omega]
        dsimp only [Val.encodeLE]; ipm frame!
    )

def_ds_ch_err_wrap wp_ds_164 164 7 0 [.int .w64 sretPtr]
def_ds_ch_err_wrap wp_ds_128 128 8 0 [.int .w64 sretPtr, .int .w64 0x8000000000000006#64]
def_ds_ch_err_wrap wp_ds_142 142 4 1 [.int .w64 sretPtr, .int .w64 0x8000000000000006#64, .int .w64 payWord]
def_ds_ch_err_wrap wp_ds_143 143 3 1 [.int .w64 payWord, .int .w64 sretPtr]
def_ds_ch_err_wrap wp_ds_144 144 5 0 [.int .w64 sretPtr, .int .w64 0x8000000000000006#64]

public theorem wp_ds_145 (stErr : PqRatchetState) (wtWord : BitVec 64) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      145 [.int .w64 wtWord, .int .w64 sretPtr, .int .w64 0x8000000000000006#64] := by
  rw [uninit_2c0_err48 (ab 0), u_split (ab 0) 0x2c8 2 38 40]
  prog_steps_block
  ipm enter as [htagw, hpay2, hpre, [hu38, hu2f0]]
  ipm goal apply by wp_ds_166 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr 6
    [wtWord.truncate 8, 2#8] pa sa hlin hdec hab hsret_b
    (by decide) (by simp) hp2 hs2 hpa_rem hsa_rem
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Val.encodeLE]
  rw [show ab 0 + 0x2c8#64 + BitVec.ofNat 64 2 = ab 0 + 0x2ca#64 by bv_omega,
      show kindWord 6 = 0x8000000000000006#64 from rfl]
  ipm have hpay2 consuming hpay2 by Entails.of_eq (congrArg (ptsTo (ab 0 + 0x2c8#64) .full) (leBytes16_insert8_2 wtWord))
  ipm frame!

/-- `B163`: push `("Chain", field)` onto `boxPtr` at `ab 0 + 0x2c0` -> `wp_ds_167`. -/
private theorem wp_ds_163 (stErr : PqRatchetState) (boxPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0 + 0x2c8#64) 0x248) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      163 [.int .w64 (ab 0 + 0x2c0#64), .int .w64 sretPtr,
           .int .w64 msgPtr, .int .w64 fieldPtr, .int .w64 msgLen, .int .w64 fieldLen] := by
  have hpush_stk : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.2.2.2; omega
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hep := ds_call_errPush (mcs := deps.calleeStackU) (ab 0 + 0x2c0#64) boxPtr entry k pa sa
    deps.codec.allocStack deps.codec.reallocStack hpush_stk
    (err_push_wrap_u_ok deps.codec hlin (ab 0 + 0x2c0#64) boxPtr entry k pa sa)
  prog_enter
  prog_ext_call hep with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
      ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248)
  · dsimp only [ChErrPre, mkV4GprSpec, matchGprList, ptsToU64]
    ipm enter as [[hpq, hu160, ha1, hsret, hvec, hh], h2c0, herr, hu2c8]
    ipm goal split left [h2c0, herr, hh]
    · ipm goal split; · exact ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
      · ipm frame!
    · ipm frame!
  · intro rets
    rcases rets with _ | ⟨_, _⟩
    · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.nil_append]
      ipm enter as [[exists pa1, exists sa1, [pure hpe, h2c0', herr', hh1]], [hpq, hu160, ha1, hsret, hvec, hu2c8]]
      rcases hpe with ⟨hpa1, hsa1⟩
      ipm have h2c0' consuming h2c0' by Entails.of_eq (rfl : ptsToU64 (ab 0 + 0x2c0#64) .full boxPtr = ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr))
      v5_ipm_do prog_steps_block
      ipm goal apply by dsWp_bupd_of_pure_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 167 _
        ⟨_, _, _, _, _, _, _, _, rfl⟩
      ipm update hu2c0 consuming h2c0' by ptsTo_u64_to_uninit (ab 0 + 0x2c0#64) boxPtr
      ipm update intro
      have hm250 : (ptsToUninit (ab 0 + 0x2c0#64) 8 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248) =
          ptsToUninit (ab 0 + 0x2c0#64) 0x250 := (u_split (ab 0) 0x2c0 8 0x248 0x250).symm
      ipm goal apply by wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr (k + 1)
        pa1 sa1 hlin (by omega) hdec hab hsret_b (by omega) (by omega) (by omega) (by omega)
      rw [← hm250]; ipm frame!
    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

private theorem wp_ds_201 (stErr : PqRatchetState) (boxPtr msgPtr fieldPtr : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗
     ProstDecodeErrOwn block boxPtr k ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      201 [.int .w64 sretPtr, .int .w64 msgPtr, .int .w64 fieldPtr] := by
  prog_steps_block
  exact wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
    k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem

/-- Shared `Chain` field push wrapper for `B162`, `B194`, `B196`, `B199`, `B200`, `B202`.
Note `B162` takes `[sretPtr, boxPtr]` while `B194/B196/B199/B200/B202` take `[boxPtr, sretPtr]`. -/
public theorem wp_ds_chain_push (bid : Nat)
    (hbid : bid = 162 ∨ bid = 194 ∨ bid = 196 ∨ bid = 199 ∨ bid = 200 ∨ bid = 202)
    (stErr : PqRatchetState) (boxPtr : BitVec 64) (k pa sa : Nat)
    (hlin : mode = .linear) (hk : k ≤ 4) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ProstDecodeErrOwn block boxPtr k ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      bid (if bid = 162 then [.int .w64 sretPtr, .int .w64 boxPtr]
           else [.int .w64 boxPtr, .int .w64 sretPtr]) := by
  rw [u_split (ab 0) 0x2c0 8 0x248 0x250]
  rcases hbid with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte]
    prog_steps_block
    ipm enter as [h2c0, hpre, herr, hu2c8]
    ipm goal apply by wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
    dsimp only [Val.encodeLE]; ipm frame!
  · simp only [show (194 : Nat) ≠ 162 by decide, ↓reduceIte]
    prog_steps_block
    ipm enter as [h2c0, hpre, herr, hu2c8]
    ipm goal apply by wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
    dsimp only [Val.encodeLE]; ipm frame!
  · simp only [show (196 : Nat) ≠ 162 by decide, ↓reduceIte]
    prog_steps_block
    ipm enter as [h2c0, hpre, herr, hu2c8]
    ipm goal apply by wp_ds_201 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
    dsimp only [Val.encodeLE]; ipm frame!
  · simp only [show (199 : Nat) ≠ 162 by decide, ↓reduceIte]
    prog_steps_block
    ipm enter as [h2c0, hpre, herr, hu2c8]
    ipm goal apply by wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
    dsimp only [Val.encodeLE]; ipm frame!
  · simp only [show (200 : Nat) ≠ 162 by decide, ↓reduceIte]
    prog_steps_block
    ipm enter as [h2c0, hpre, herr, hu2c8]
    ipm goal apply by wp_ds_201 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
    dsimp only [Val.encodeLE]; ipm frame!
  · simp only [show (202 : Nat) ≠ 162 by decide, ↓reduceIte]
    prog_steps_block
    ipm enter as [h2c0, hpre, herr, hu2c8]
    ipm goal apply by wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
    dsimp only [Val.encodeLE]; ipm frame!

/-- Shared `UnexpectedWireType(expected=Varint)` handler for `B193`, `B195`, `B198`. -/
public theorem wp_ds_chain_wt0 (bid : Nat) (hbid : bid = 193 ∨ bid = 195 ∨ bid = 198)
    (stErr : PqRatchetState) (wtWord : BitVec 64) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      bid [.int .w64 wtWord, .int .w64 sretPtr, .int .w64 0x8000000000000006#64] := by
  have hab0 := hab.1
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; omega
  let pl2 : List (BitVec 8) := [wtWord.truncate 8, 0#8]
  let initBs := leBytes64 (kindWord 6) ++ pl2
  have hlen10 : initBs.length = 10 := by simp [initBs, pl2]
  have htake6 : initBs.take 8 = leBytes64 (kindWord 6) := by
    dsimp only [initBs]
    rw [List.take_append_of_le_length (by rw [length_leBytes64]),
        List.take_of_length_le (by rw [length_leBytes64])]
  have hj1 := pts_join0 (ab 0 + 0x2c8#64) 1 [wtWord.truncate 8] [0#8] rfl (by simp)
  simp only [List.cons_append, List.nil_append] at hj1
  rw [show (ab 0 + 0x2c8#64) + BitVec.ofNat 64 1 = ab 0 + 0x2c9#64 by bv_omega] at hj1
  have hj2 := join_init_err (ab 0 + 0x2c0#64) (kindWord 6) pl2 (by simp [pl2])
  rw [show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by bv_omega] at hj2
  have hu10 : (ab 0 + 0x2c0#64) + BitVec.ofNat 64 initBs.length = ab 0 + 0x2ca#64 := by
    rw [hlen10]; bv_omega
  have hm250 : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
      ptsToUninit (ab 0 + 0x2c0#64) 0x250 := (u_split (ab 0) 0x2c0 48 0x220 0x250).symm
  have hef := ds_call_errFrom (mcs := deps.calleeStackU) (ab 0 + 0x2c0#64) initBs 0 pa sa
    deps.codec.allocStack hef_stk (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  rw [uninit_2c0_err48 (ab 0), u_split (ab 0) 0x2c8 1 39 40, u_split (ab 0) 0x2c9 1 38 39]
  rcases hbid with rfl | rfl | rfl
  · prog_steps_block
    prog_ext_call hef with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
        ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220)
    · dsimp only [ChErrPre, mkV4GprSpec, matchGprList, Val.encodeLE]
      ipm enter as [h2c0, h2c9, h2c8, [hpq, hu160, ha1, hsret, hvec, hh], [hu38, hu2f0]]
      ipm goal split left [h2c0, h2c8, h2c9, hu38, hh]
      · ipm goal split
        · exact ⟨rfl, add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 48) (by omega),
            by omega, by omega, ⟨6, by decide, htake6⟩, by omega, by omega⟩
        · rw [← hj2, ← hj1, hu10, show 48 - initBs.length = 38 by omega,
              show kindWord 6 = 0x8000000000000006#64 from rfl]
          ipm frame!
      · ipm frame!
    · intro rets; rcases rets with _ | ⟨v, rest⟩
      · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      · cases v with
        | int w boxPtr =>
          cases w with
          | w64 =>
            rcases rest with _ | ⟨_, _⟩
            · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
              prog_steps_block
              ipm enter as [[hu48, herr, hh1], [hpq, hu160, ha1, hsret, hvec, hu2f0]]
              ipm goal apply by wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 194
                (Or.inr (Or.inl rfl)) stErr boxPtr 0 (pa - prostErrStepPhys) (sa - prostErrStepSlots)
                hlin (by decide) hdec hab hsret_b (by omega) (by omega) (by omega) (by omega)
              dsimp only [ChErrPre]; rw [← hm250]; ipm frame!
            · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
  · prog_steps_block
    prog_ext_call hef with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
        ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220)
    · dsimp only [ChErrPre, mkV4GprSpec, matchGprList, Val.encodeLE]
      ipm enter as [h2c0, h2c9, h2c8, [hpq, hu160, ha1, hsret, hvec, hh], [hu38, hu2f0]]
      ipm goal split left [h2c0, h2c8, h2c9, hu38, hh]
      · ipm goal split
        · exact ⟨rfl, add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 48) (by omega),
            by omega, by omega, ⟨6, by decide, htake6⟩, by omega, by omega⟩
        · rw [← hj2, ← hj1, hu10, show 48 - initBs.length = 38 by omega,
              show kindWord 6 = 0x8000000000000006#64 from rfl]
          ipm frame!
      · ipm frame!
    · intro rets; rcases rets with _ | ⟨v, rest⟩
      · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      · cases v with
        | int w boxPtr =>
          cases w with
          | w64 =>
            rcases rest with _ | ⟨_, _⟩
            · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
              prog_steps_block
              ipm enter as [[hu48, herr, hh1], [hpq, hu160, ha1, hsret, hvec, hu2f0]]
              ipm goal apply by wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 196
                (Or.inr (Or.inr (Or.inl rfl))) stErr boxPtr 0 (pa - prostErrStepPhys) (sa - prostErrStepSlots)
                hlin (by decide) hdec hab hsret_b (by omega) (by omega) (by omega) (by omega)
              dsimp only [ChErrPre]; rw [← hm250]; ipm frame!
            · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
  · prog_steps_block
    prog_ext_call hef with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
        ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220)
    · dsimp only [ChErrPre, mkV4GprSpec, matchGprList, Val.encodeLE]
      ipm enter as [h2c0, h2c9, h2c8, [hpq, hu160, ha1, hsret, hvec, hh], [hu38, hu2f0]]
      ipm goal split left [h2c0, h2c8, h2c9, hu38, hh]
      · ipm goal split
        · exact ⟨rfl, add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 48) (by omega),
            by omega, by omega, ⟨6, by decide, htake6⟩, by omega, by omega⟩
        · rw [← hj2, ← hj1, hu10, show 48 - initBs.length = 38 by omega,
              show kindWord 6 = 0x8000000000000006#64 from rfl]
          ipm frame!
      · ipm frame!
    · intro rets; rcases rets with _ | ⟨v, rest⟩
      · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      · cases v with
        | int w boxPtr =>
          cases w with
          | w64 =>
            rcases rest with _ | ⟨_, _⟩
            · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
              prog_steps_block
              ipm enter as [[hu48, herr, hh1], [hpq, hu160, ha1, hsret, hvec, hu2f0]]
              ipm goal apply by wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 199
                (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) stErr boxPtr 0 (pa - prostErrStepPhys) (sa - prostErrStepSlots)
                hlin (by decide) hdec hab hsret_b (by omega) (by omega) (by omega) (by omega)
              dsimp only [ChErrPre]; rw [← hm250]; ipm frame!
            · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-! ## 3. `ChainEpochPB` Drop & Error Funnels (`B157`, `B153`, `B152`, `B151`, `B205`, `B197`) -/

/-- `B157`: drop `recv` (`OptEpochDirectionPBOwn` at `ab 0 + 0x2f8`) -> `B162`. -/
private theorem wp_ds_157 (stErr : PqRatchetState) (recvOpt : Option EpochDirectionPB)
    (boxPtr : BitVec 64) (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x38 ∗
     OptEpochDirectionPBOwn block (ab 0 + 0x2f8#64) .full recvOpt ∗
     ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
     ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      157 [.int .w64 sretPtr, .int .w64 boxPtr, .int .w64 boxPtr] := by
  have hde_stk : deps.codec.freeStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.1; omega
  have hm70 : (ptsToUninit (ab 0 + 0x2c0#64) 0x38 ∗ ptsToUninit (ab 0 + 0x2f8#64) 0x38) =
      ptsToUninit (ab 0 + 0x2c0#64) 0x70 := (u_split (ab 0) 0x2c0 0x38 0x38 0x70).symm
  cases recvOpt with
  | none =>
    ipm enter as [hpre, herr, hu2c0, hrecv, hu330, hu428, hu458]
    ipm have exists tail, [pure htp, h0, h8] consuming hrecv by optEd_none_open block (ab 0) 0x2f8
    rcases htp with ⟨_, htail⟩
    v5_ipm_do prog_steps_block
    v5_branch heq
    · ipm goal apply by dsWp_bupd_of_pure_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 _
        ⟨_, _, _, _, _, _, _, _, rfl⟩
      ipm update hu2f8 consuming [h0, h8] by optEd_none_to_uninit_at (ab 0) 0x2f8 htail
      ipm update intro
      ipm goal apply by wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 (Or.inl rfl)
        stErr boxPtr k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
      rw [uninit_2c0_split4 (ab 0), ← hm70]; ipm frame!
    · exfalso; revert heq; decide
  | some rpb =>
    dsimp only [ChErrPre]
    ipm enter as [[hpq, hu160, ha1, hsret, hvec, hh], herr, hu2c0, hrecv, hu330, hu428, hu458]
    ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 157 _
      ⟨_, _, _, _, _, _, _, rfl⟩
    ipm update exists cap1, exists buf1, exists cap2, exists buf2,
      [pure hcap_p, h0, h8, h10, hb1, h18, h20, h28, hb2, hu30] consuming hrecv by
      epochDirection_drop_bupd block (ab 0 + 0x2f8#64) rpb
    ipm update intro
    rcases hcap_p with ⟨hc1, hnz1, hc2, hnz2⟩
    ipm have h0 consuming h0 by Entails.of_eq (ptsToU64_eq_ptsTo_at rfl)
    ipm have h8 consuming h8 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2f8#64) + 8#64 = ab 0 + 0x300#64 by bv_omega))
    ipm have h10 consuming h10 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2f8#64) + 16#64 = ab 0 + 0x308#64 by bv_omega))
    ipm have h18 consuming h18 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2f8#64) + 0x18#64 = ab 0 + 0x310#64 by bv_omega))
    ipm have h20 consuming h20 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2f8#64) + 0x20#64 = ab 0 + 0x318#64 by bv_omega))
    ipm have h28 consuming h28 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2f8#64) + 0x28#64 = ab 0 + 0x320#64 by bv_omega))
    ipm have hu30 consuming hu30 by Entails.of_eq (congrArg (fun a => ptsToUninit a 8) (show (ab 0 + 0x2f8#64) + 0x30#64 = ab 0 + 0x328#64 by bv_omega))
    v5_ipm_do prog_steps_block
    v5_branch heq
    · exfalso; exact cap_add_one_ne_zero hc1 (by simpa using heq)
    · have cont_160 :
          (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
           ProstDecodeErrOwn block boxPtr k ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x38 ∗
           ptsTo (ab 0 + 0x2f8#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
           ptsTo (ab 0 + 0x300#64) .full (leBytes64 buf1) ∗
           ptsTo (ab 0 + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 rpb.next.length)) ∗
           ptsTo (ab 0 + 0x310#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
           ptsTo (ab 0 + 0x318#64) .full (leBytes64 buf2) ∗
           ptsTo (ab 0 + 0x320#64) .full (leBytes64 (BitVec.ofNat 64 rpb.prev.length)) ∗
           (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
           ptsToUninit (ab 0 + 0x328#64) 8 ∗
           ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
           ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
          DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
            160 [.int .w64 sretPtr, .int .w64 boxPtr, .int .w64 boxPtr] := by
        dsimp only [ChErrPre]
        ipm enter as [[hpq, hu160, ha1, hsret, hvec, hh], herr, hu2c0, h0, h8, h10, h18, h20, h28, hb2, hu30, hu330, hu428, hu458]
        v5_ipm_do prog_steps_block
        v5_branch hcbz2
        · have hc20 := cap_eq_zero_of_cbz hc2 hcbz2
          subst hc20
          ipm have hb2 consuming hb2 by Entails.of_eq (rfl : (if (0 : Nat) = 0 then emp else _) = emp)
          ipm ctx clear [hb2]
          ipm goal apply by dsWp_bupd_of_pure_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 _
            ⟨_, _, _, _, _, _, _, _, rfl⟩
          ipm update hu2f8 consuming [h0, h8, h10, h18, h20, h28, hu30] by
            ed_hdrs_to_uninit_at (ab 0) 0x2f8 (BitVec.ofNat 64 cap1) buf1
              (BitVec.ofNat 64 rpb.next.length) 0#64 buf2 (BitVec.ofNat 64 rpb.prev.length)
          ipm update intro
          ipm goal apply by wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 (Or.inl rfl)
            stErr boxPtr k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
          dsimp only [ChErrPre]; rw [uninit_2c0_split4 (ab 0), ← hm70]; ipm frame!
        · have hc2nz := cap_ne_zero_of_not_cbz (Bool.eq_false_iff.mpr hcbz2)
          have hb2_eq : (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) =
              (ptsToUninit buf2 cap2 ∗ block buf2 cap2) := by simp only [hc2nz, ↓reduceIte]
          ipm have [hbu2, hbl2] consuming hb2 by Entails.of_eq hb2_eq
          have hde2 := ds_call_dealloc (mcs := deps.calleeStackU) buf2 cap2 pa sa deps.codec.freeStack hde_stk
            (deps.codec.dealloc_ok hlin buf2 cap2 pa sa)
          v5_ipm_do prog_steps_block
          ipm exit
          prog_ext_call hde2 with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
              ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
              SpqrByteVecOwn block vecHdrPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗
              ptsToUninit (ab 0 + 0x2c0#64) 0x38 ∗
              ptsTo (ab 0 + 0x2f8#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
              ptsTo (ab 0 + 0x300#64) .full (leBytes64 buf1) ∗
              ptsTo (ab 0 + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 rpb.next.length)) ∗
              ptsTo (ab 0 + 0x310#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
              ptsTo (ab 0 + 0x318#64) .full (leBytes64 buf2) ∗
              ptsTo (ab 0 + 0x320#64) .full (leBytes64 (BitVec.ofNat 64 rpb.prev.length)) ∗
              ptsToUninit (ab 0 + 0x328#64) 8 ∗ ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗
              ptsToUninit (ab 0 + 0x428#64) 0x30 ∗ ptsToUninit (ab 0 + 0x458#64) 0xb8)
          · ipm enter as [_, [[[[[[[[[[[[[[[[[[[hbl2, hbu2], hu458], hu428], hu330], hu30], h28], h20], h18], h10], h8], h0], hu2c0], herr], hh], hvec], hsret], ha1], hu160], hpq]]
            ipm goal split left [hbu2, hbl2, hh]
            · dsimp only [mkV4GprSpec, matchGprList]
              ipm goal split
              · exact ⟨rfl, hnz2⟩
              · ipm frame!
            · ipm frame!
          · intro rets; rcases rets with _ | ⟨_, _⟩
            · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.nil_append]
              ipm enter as [hh', [hpq, hu160, ha1, hsret, hvec, herr, hu2c0, h0, h8, h10, h18, h20, h28, hu30, hu330, hu428, hu458]]
              v5_ipm_do (prog_pure_n 2; dsimp only [wpOps, wpTerm])
              ipm goal apply by dsWp_bupd_of_pure_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 _
                ⟨_, _, _, _, _, _, _, _, rfl⟩
              ipm update hu2f8 consuming [h0, h8, h10, h18, h20, h28, hu30] by
                ed_hdrs_to_uninit_at (ab 0) 0x2f8 (BitVec.ofNat 64 cap1) buf1
                  (BitVec.ofNat 64 rpb.next.length) (BitVec.ofNat 64 cap2) buf2 (BitVec.ofNat 64 rpb.prev.length)
              ipm update intro
              ipm goal apply by wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 (Or.inl rfl)
                stErr boxPtr k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
              dsimp only [ChErrPre]; rw [uninit_2c0_split4 (ab 0), ← hm70]; ipm frame!
            · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      v5_ipm_do prog_steps_block
      v5_branch hcbz1
      · have hc10 := cap_eq_zero_of_cbz hc1 hcbz1
        subst hc10
        ipm have hb1 consuming hb1 by Entails.of_eq (rfl : (if (0 : Nat) = 0 then emp else _) = emp)
        ipm ctx clear [hb1]
        ipm goal apply by cont_160
        dsimp only [ChErrPre]; ipm frame!
      · have hc1nz := cap_ne_zero_of_not_cbz (Bool.eq_false_iff.mpr hcbz1)
        have hb1_eq : (if cap1 = 0 then emp else ptsToUninit buf1 cap1 ∗ block buf1 cap1) =
            (ptsToUninit buf1 cap1 ∗ block buf1 cap1) := by simp only [hc1nz, ↓reduceIte]
        ipm have [hbu1, hbl1] consuming hb1 by Entails.of_eq hb1_eq
        have hde1 := ds_call_dealloc (mcs := deps.calleeStackU) buf1 cap1 pa sa deps.codec.freeStack hde_stk
          (deps.codec.dealloc_ok hlin buf1 cap1 pa sa)
        v5_ipm_do prog_steps_block
        ipm exit
        prog_ext_call hde1 with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
            ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
            SpqrByteVecOwn block vecHdrPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗
            ptsToUninit (ab 0 + 0x2c0#64) 0x38 ∗
            ptsTo (ab 0 + 0x2f8#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
            ptsTo (ab 0 + 0x300#64) .full (leBytes64 buf1) ∗
            ptsTo (ab 0 + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 rpb.next.length)) ∗
            ptsTo (ab 0 + 0x310#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
            ptsTo (ab 0 + 0x318#64) .full (leBytes64 buf2) ∗
            ptsTo (ab 0 + 0x320#64) .full (leBytes64 (BitVec.ofNat 64 rpb.prev.length)) ∗
            (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
            ptsToUninit (ab 0 + 0x328#64) 8 ∗ ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗
            ptsToUninit (ab 0 + 0x428#64) 0x30 ∗ ptsToUninit (ab 0 + 0x458#64) 0xb8)
        · ipm enter as [_, [[[[[[[[[[[[[[[[[[[[hbl1, hbu1], hu30], h28], h20], h18], h10], h8], h0], hb2], hu458], hu428], hu330], hu2c0], herr], hh], hvec], hsret], ha1], hu160], hpq]]
          ipm goal split left [hbu1, hbl1, hh]
          · dsimp only [mkV4GprSpec, matchGprList]
            ipm goal split
            · exact ⟨rfl, hnz1⟩
            · ipm frame!
          · ipm frame!
        · intro rets; rcases rets with _ | ⟨_, _⟩
          · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.nil_append]
            ipm enter as [hh', [hpq, hu160, ha1, hsret, hvec, herr, hu2c0, h0, h8, h10, h18, h20, h28, hb2, hu30, hu330, hu428, hu458]]
            v5_ipm_do (prog_pure_n 2; dsimp only [wpOps, wpTerm])
            ipm goal apply by cont_160
            dsimp only [ChErrPre]; ipm frame!
          · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-- `B153`: drop `send` (`EpochDirectionPBOwn` at `ab 0 + 0x2c0`) -> `wp_ds_157`. -/
private theorem wp_ds_153 (stErr : PqRatchetState) (spb : EpochDirectionPB)
    (recvOpt : Option EpochDirectionPB) (cap1 cap2 : Nat) (buf1 buf2 boxPtr : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hc1 : cap1 < 2 ^ 63) (hnz1 : buf1 ≠ 0#64) (hc2 : cap2 < 2 ^ 63) (hnz2 : buf2 ≠ 0#64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
     ptsTo (ab 0 + 0x2c8#64) .full (leBytes64 buf1) ∗
     ptsTo (ab 0 + 0x2d0#64) .full (leBytes64 (BitVec.ofNat 64 spb.next.length)) ∗
     (if cap1 = 0 then emp else ptsToUninit buf1 cap1 ∗ block buf1 cap1) ∗
     ptsTo (ab 0 + 0x2d8#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
     ptsTo (ab 0 + 0x2e0#64) .full (leBytes64 buf2) ∗
     ptsTo (ab 0 + 0x2e8#64) .full (leBytes64 (BitVec.ofNat 64 spb.prev.length)) ∗
     (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 8 ∗
     OptEpochDirectionPBOwn block (ab 0 + 0x2f8#64) .full recvOpt ∗
     ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
     ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      153 [.int .w64 (BitVec.ofNat 64 cap1), .int .w64 sretPtr, .int .w64 boxPtr, .int .w64 boxPtr] := by
  have hde_stk : deps.codec.freeStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.1; omega
  have cont_155 :
      (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
       ProstDecodeErrOwn block boxPtr k ∗
       ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
       ptsTo (ab 0 + 0x2c8#64) .full (leBytes64 buf1) ∗
       ptsTo (ab 0 + 0x2d0#64) .full (leBytes64 (BitVec.ofNat 64 spb.next.length)) ∗
       ptsTo (ab 0 + 0x2d8#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
       ptsTo (ab 0 + 0x2e0#64) .full (leBytes64 buf2) ∗
       ptsTo (ab 0 + 0x2e8#64) .full (leBytes64 (BitVec.ofNat 64 spb.prev.length)) ∗
       (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
       ptsToUninit (ab 0 + 0x2f0#64) 8 ∗
       OptEpochDirectionPBOwn block (ab 0 + 0x2f8#64) .full recvOpt ∗
       ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
       ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
        155 [.int .w64 sretPtr, .int .w64 boxPtr, .int .w64 boxPtr] := by
    dsimp only [ChErrPre]
    ipm enter as [[hpq, hu160, ha1, hsret, hvec, hh], herr, h0, h8, h10, h18, h20, h28, hb2, hu30, hrecv, hu330, hu428, hu458]
    v5_ipm_do prog_steps_block
    v5_branch hcbz2
    · have hc20 := cap_eq_zero_of_cbz hc2 hcbz2
      subst hc20
      ipm have hb2 consuming hb2 by Entails.of_eq (rfl : (if (0 : Nat) = 0 then emp else _) = emp)
      ipm ctx clear [hb2]
      ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 157 _
        ⟨_, _, _, _, _, _, _, rfl⟩
      ipm update hu2c0 consuming [h0, h8, h10, h18, h20, h28, hu30] by
        ed_hdrs_to_uninit_at (ab 0) 0x2c0 (BitVec.ofNat 64 cap1) buf1
          (BitVec.ofNat 64 spb.next.length) 0#64 buf2 (BitVec.ofNat 64 spb.prev.length)
      ipm update intro
      ipm goal apply by wp_ds_157 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr recvOpt boxPtr
        k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
      dsimp only [ChErrPre]; ipm frame!
    · have hc2nz := cap_ne_zero_of_not_cbz (Bool.eq_false_iff.mpr hcbz2)
      have hb2_eq : (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) =
          (ptsToUninit buf2 cap2 ∗ block buf2 cap2) := by simp only [hc2nz, ↓reduceIte]
      ipm have [hbu2, hbl2] consuming hb2 by Entails.of_eq hb2_eq
      have hde2 := ds_call_dealloc (mcs := deps.calleeStackU) buf2 cap2 pa sa deps.codec.freeStack hde_stk
        (deps.codec.dealloc_ok hlin buf2 cap2 pa sa)
      v5_ipm_do prog_steps_block
      ipm exit
      prog_ext_call hde2 with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
          ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
          SpqrByteVecOwn block vecHdrPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗
          ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
          ptsTo (ab 0 + 0x2c8#64) .full (leBytes64 buf1) ∗
          ptsTo (ab 0 + 0x2d0#64) .full (leBytes64 (BitVec.ofNat 64 spb.next.length)) ∗
          ptsTo (ab 0 + 0x2d8#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
          ptsTo (ab 0 + 0x2e0#64) .full (leBytes64 buf2) ∗
          ptsTo (ab 0 + 0x2e8#64) .full (leBytes64 (BitVec.ofNat 64 spb.prev.length)) ∗
          ptsToUninit (ab 0 + 0x2f0#64) 8 ∗
          OptEpochDirectionPBOwn block (ab 0 + 0x2f8#64) .full recvOpt ∗
          ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
          ptsToUninit (ab 0 + 0x458#64) 0xb8)
      · ipm enter as [_, [[[[[[[[[[[[[[[[[[[hbl2, hbu2], hu458], hu428], hu330], hrecv], hu30], h28], h20], h18], h10], h8], h0], herr], hh], hvec], hsret], ha1], hu160], hpq]]
        ipm goal split left [hbu2, hbl2, hh]
        · dsimp only [mkV4GprSpec, matchGprList]
          ipm goal split
          · exact ⟨rfl, hnz2⟩
          · ipm frame!
        · ipm frame!
      · intro rets; rcases rets with _ | ⟨_, _⟩
        · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.nil_append]
          ipm enter as [hh', [hpq, hu160, ha1, hsret, hvec, herr, h0, h8, h10, h18, h20, h28, hu30, hrecv, hu330, hu428, hu458]]
          v5_ipm_do (prog_pure_n 2; dsimp only [wpOps, wpTerm])
          ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 157 _
            ⟨_, _, _, _, _, _, _, rfl⟩
          ipm update hu2c0 consuming [h0, h8, h10, h18, h20, h28, hu30] by
            ed_hdrs_to_uninit_at (ab 0) 0x2c0 (BitVec.ofNat 64 cap1) buf1
              (BitVec.ofNat 64 spb.next.length) (BitVec.ofNat 64 cap2) buf2 (BitVec.ofNat 64 spb.prev.length)
          ipm update intro
          ipm goal apply by wp_ds_157 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr recvOpt boxPtr
            k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
          dsimp only [ChErrPre]; ipm frame!
        · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
  dsimp only [ChErrPre]
  ipm enter as [[hpq, hu160, ha1, hsret, hvec, hh], herr, h0, h8, h10, hb1, h18, h20, h28, hb2, hu30, hrecv, hu330, hu428, hu458]
  v5_ipm_do prog_steps_block
  v5_branch hcbz1
  · have hc10 := cap_eq_zero_of_cbz hc1 hcbz1
    subst hc10
    ipm have hb1 consuming hb1 by Entails.of_eq (rfl : (if (0 : Nat) = 0 then emp else _) = emp)
    ipm ctx clear [hb1]
    ipm goal apply by cont_155
    dsimp only [ChErrPre]; ipm frame!
  · have hc1nz := cap_ne_zero_of_not_cbz (Bool.eq_false_iff.mpr hcbz1)
    have hb1_eq : (if cap1 = 0 then emp else ptsToUninit buf1 cap1 ∗ block buf1 cap1) =
        (ptsToUninit buf1 cap1 ∗ block buf1 cap1) := by simp only [hc1nz, ↓reduceIte]
    ipm have [hbu1, hbl1] consuming hb1 by Entails.of_eq hb1_eq
    have hde1 := ds_call_dealloc (mcs := deps.calleeStackU) buf1 cap1 pa sa deps.codec.freeStack hde_stk
      (deps.codec.dealloc_ok hlin buf1 cap1 pa sa)
    v5_ipm_do prog_steps_block
    ipm exit
    prog_ext_call hde1 with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
        ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗
        ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
        ptsTo (ab 0 + 0x2c8#64) .full (leBytes64 buf1) ∗
        ptsTo (ab 0 + 0x2d0#64) .full (leBytes64 (BitVec.ofNat 64 spb.next.length)) ∗
        ptsTo (ab 0 + 0x2d8#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
        ptsTo (ab 0 + 0x2e0#64) .full (leBytes64 buf2) ∗
        ptsTo (ab 0 + 0x2e8#64) .full (leBytes64 (BitVec.ofNat 64 spb.prev.length)) ∗
        (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
        ptsToUninit (ab 0 + 0x2f0#64) 8 ∗
        OptEpochDirectionPBOwn block (ab 0 + 0x2f8#64) .full recvOpt ∗
        ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
        ptsToUninit (ab 0 + 0x458#64) 0xb8)
    · ipm enter as [_, [[[[[[[[[[[[[[[[[[[[hbl1, hbu1], hu458], hu428], hu330], hrecv], hu30], hb2], h28], h20], h18], h10], h8], h0], herr], hh], hvec], hsret], ha1], hu160], hpq]]
      ipm goal split left [hbu1, hbl1, hh]
      · dsimp only [mkV4GprSpec, matchGprList]
        ipm goal split
        · exact ⟨rfl, hnz1⟩
        · ipm frame!
      · ipm frame!
    · intro rets; rcases rets with _ | ⟨_, _⟩
      · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.nil_append]
        ipm enter as [hh', [hpq, hu160, ha1, hsret, hvec, herr, h0, h8, h10, h18, h20, h28, hb2, hu30, hrecv, hu330, hu428, hu458]]
        v5_ipm_do (prog_pure_n 2; dsimp only [wpOps, wpTerm])
        ipm goal apply by cont_155
        dsimp only [ChErrPre]; ipm frame!
      · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-- `B152`: drop `ChainEpochPBOwn` at `ab 0 + 0x2c0` -> `wp_ds_157` / `wp_ds_153`. -/
private theorem wp_ds_152 (stErr : PqRatchetState) (epErr : ChainEpochPB)
    (boxPtr : BitVec 64) (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ProstDecodeErrOwn block boxPtr k ∗ EpScratch (block := block) ab epErr) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      152 [.int .w64 sretPtr, .int .w64 boxPtr] := by
  dsimp only [EpScratch]
  ipm enter as [hpre, herr, [hep, hu330, hu428, hu458]]
  ipm have [pure hbp, hsend, hrecv] consuming hep by chainEpoch_open block (ab 0) epErr
  rcases epErr with ⟨sendOpt, recvOpt⟩
  cases sendOpt with
  | none =>
    ipm have exists tail, [pure htp, h0, h8] consuming hsend by optEd_none_open block (ab 0) 0x2c0
    rcases htp with ⟨_, htail⟩
    v5_ipm_do prog_steps_block
    v5_branch heq
    · ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 157 _
        ⟨_, _, _, _, _, _, _, rfl⟩
      ipm update hu2c0 consuming [h0, h8] by optEd_none_to_uninit_at (ab 0) 0x2c0 htail
      ipm update intro
      ipm goal apply by wp_ds_157 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr recvOpt boxPtr
        k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem
      ipm frame!
    · exfalso; revert heq; decide
  | some spb =>
    ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 152 _
      ⟨_, _, _, _, _, _, _, rfl⟩
    ipm have hsend_ed consuming hsend by optEd_some_open block (ab 0 + 0x2c0#64) spb
    ipm update exists cap1, exists buf1, exists cap2, exists buf2,
      [pure hcap_p, h0, h8, h10, hb1, h18, h20, h28, hb2, hu30] consuming hsend_ed by
      epochDirection_drop_bupd block (ab 0 + 0x2c0#64) spb
    ipm update intro
    rcases hcap_p with ⟨hc1, hnz1, hc2, hnz2⟩
    ipm have h0 consuming h0 by Entails.of_eq (ptsToU64_eq_ptsTo_at rfl)
    ipm have h8 consuming h8 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by bv_omega))
    ipm have h10 consuming h10 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 16#64 = ab 0 + 0x2d0#64 by bv_omega))
    ipm have h18 consuming h18 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 0x18#64 = ab 0 + 0x2d8#64 by bv_omega))
    ipm have h20 consuming h20 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 0x20#64 = ab 0 + 0x2e0#64 by bv_omega))
    ipm have h28 consuming h28 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 0x28#64 = ab 0 + 0x2e8#64 by bv_omega))
    ipm have hu30 consuming hu30 by Entails.of_eq (congrArg (fun a => ptsToUninit a 8) (show (ab 0 + 0x2c0#64) + 0x30#64 = ab 0 + 0x2f0#64 by bv_omega))
    v5_ipm_do prog_steps_block
    v5_branch heq
    · exfalso; exact cap_add_one_ne_zero hc1 (by simpa using heq)
    · ipm goal apply by wp_ds_153 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr spb recvOpt
        cap1 cap2 buf1 buf2 boxPtr k pa sa hlin hk hdec hab hsret_b hc1 hnz1 hc2 hnz2
        hp2 hs2 hpa_rem hsa_rem
      ipm frame!

/-- `B151`: store tag at `ab 0 + 0x428`, call `errFrom` -> `wp_ds_152`. -/
private theorem wp_ds_151 (stErr : PqRatchetState) (epErr : ChainEpochPB)
    (tag : Nat) (payload : List (BitVec 8)) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htag : tag < 9) (hpl : payload.length ≤ 40)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full epErr ∗
     ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 8 ∗
     ptsTo (ab 0 + 0x430#64) .full payload ∗
     ptsToUninit (ab 0 + 0x430#64 + BitVec.ofNat 64 payload.length) (40 - payload.length) ∗
     ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      151 [.int .w64 (kindWord tag), .int .w64 sretPtr, .int .w64 (ab 1 + 8#64)] := by
  have hab0 := hab.1
  have h1312 := dsAllocaOk_1312 hab
  have h428_eq : (ab 1 + 8#64) + 0xffffffffffffff08#64 = ab 0 + 0x428#64 := by rw [← h1312]; bv_omega
  have h428_sub : (ab 1 + 8#64) - 0xf8#64 = ab 0 + 0x428#64 := by rw [← h1312]; bv_omega
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; omega
  let initBs := leBytes64 (kindWord tag) ++ payload
  have hef := ds_call_errFrom (mcs := deps.calleeStackU) (ab 0 + 0x428#64) initBs 0 pa sa
    deps.codec.allocStack hef_stk (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x428#64) initBs 0 pa sa)
  have hj := join_init_err (ab 0 + 0x428#64) (kindWord tag) payload hpl
  rw [show (ab 0 + 0x428#64) + 8#64 = ab 0 + 0x430#64 by bv_omega] at hj
  have hu : (ab 0 + 0x428#64) + BitVec.ofNat 64 initBs.length =
      ab 0 + 0x430#64 + BitVec.ofNat 64 payload.length := by
    simp only [initBs, List.length_append, length_leBytes64]; bv_omega
  rw [← h428_eq]
  prog_steps_block
  prog_ext_call hef with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
      ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗
      ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full epErr ∗
      ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x458#64) 0xb8)
  · dsimp only [ChErrPre, mkV4GprSpec, matchGprList, Val.encodeLE]
    ipm enter as [h428, [hpq, hu160, ha1, hsret, hvec, hh], hep, hu330, hpay, hrem40, hu458]
    ipm goal split left [h428, hpay, hrem40, hh]
    · ipm goal split
      · refine ⟨h428_sub, add_bnd_v5 (p := ab 0) (off := 0x428) (sz := 48) (by omega),
          by simp [initBs]; omega, by simp [initBs], ?_, by omega, by omega⟩
        exact ⟨tag, by omega, by
          dsimp only [initBs]
          rw [List.take_append_of_le_length (by rw [length_leBytes64]),
              List.take_of_length_le (by rw [length_leBytes64])]⟩
      · rw [h428_eq, ← hj, hu, show 48 - initBs.length = 40 - payload.length by simp [initBs]; omega]
        ipm frame!
    · ipm frame!
  · intro rets; rcases rets with _ | ⟨v, rest⟩
    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
    · cases v with
      | int w boxPtr =>
        cases w with
        | w64 =>
          rcases rest with _ | ⟨_, _⟩
          · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
            prog_steps_block
            ipm enter as [[hu48, herr, hh1], [hpq, hu160, ha1, hsret, hvec, hep, hu330, hu458]]
            ipm goal apply by wp_ds_152 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr epErr boxPtr 0
              (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide) hdec hab hsret_b
              (by omega) (by omega) (by omega) (by omega)
            dsimp only [ChErrPre, EpScratch]; ipm frame!
          · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-- `B205`: push `"ChainEpoch".field` at `ab 0 + 0x428`, then drop `ChainEpochPB`. -/
private theorem wp_ds_205 (stErr : PqRatchetState) (epErr : ChainEpochPB)
    (boxPtr msgPtr fieldPtr : BitVec 64) (k pa sa : Nat)
    (hlin : mode = .linear) (hk : k ≤ 3) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full epErr ∗
     ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗
     ptsTo (ab 0 + 0x428#64) .full (leBytes64 boxPtr) ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0 + 0x430#64) 40 ∗ ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      205 [.int .w64 sretPtr, .int .w64 (ab 1 + 8#64), .int .w64 msgPtr, .int .w64 fieldPtr] := by
  have h1312 := dsAllocaOk_1312 hab
  have h428_eq : (ab 1 + 8#64) + 0xffffffffffffff08#64 = ab 0 + 0x428#64 := by rw [← h1312]; bv_omega
  have h428_sub : (ab 1 + 8#64) - 0xf8#64 = ab 0 + 0x428#64 := by rw [← h1312]; bv_omega
  have hpush_stk : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.2.2.2; omega
  let entry : ProstStackEntry := ⟨msgPtr, 5#64, fieldPtr, 4#64⟩
  have hep := ds_call_errPush (mcs := deps.calleeStackU) (ab 0 + 0x428#64) boxPtr entry k pa sa
    deps.codec.allocStack deps.codec.reallocStack hpush_stk
    (err_push_wrap_u_ok deps.codec hlin (ab 0 + 0x428#64) boxPtr entry k pa sa)
  prog_steps_block
  prog_ext_call hep with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
      ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗
      ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full epErr ∗
      ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x430#64) 40 ∗
      ptsToUninit (ab 0 + 0x458#64) 0xb8)
  · dsimp only [ChErrPre, mkV4GprSpec, matchGprList, ptsToU64]
    ipm enter as [[hpq, hu160, ha1, hsret, hvec, hh], hep_o, hu330, h428, herr, hu40, hu458]
    ipm goal split left [h428, herr, hh]
    · ipm goal split; · exact ⟨h428_sub, rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
      · ipm frame!
    · ipm frame!
  · intro rets; rcases rets with _ | ⟨_, _⟩
    · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.nil_append]
      ipm enter as [[exists pa1, exists sa1, [pure hpe, h428', herr', hh1]],
        [hpq, hu160, ha1, hsret, hvec, hep_o, hu330, hu40, hu458]]
      rcases hpe with ⟨hpa1, hsa1⟩
      ipm have h428' consuming h428' by Entails.of_eq (ptsToU64_eq_ptsTo_at h428_eq.symm)
      ipm have [pure hbp, hsend, hrecv] consuming hep_o by chainEpoch_open block (ab 0) epErr
      rcases epErr with ⟨sendOpt, recvOpt⟩
      cases sendOpt with
      | none =>
        ipm have exists tail, [pure htp, h0, h8] consuming hsend by optEd_none_open block (ab 0) 0x2c0
        rcases htp with ⟨_, htail⟩
        v5_ipm_do prog_steps_block
        v5_branch hne
        · exfalso; revert hne; decide
        · v5_ipm_do prog_steps_block
          ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 157 _
            ⟨_, _, _, _, _, _, _, rfl⟩
          ipm have h428' consuming h428' by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 boxPtr)) h428_eq)
          ipm update hu428_8 consuming h428' by ptsTo_u64_to_uninit (ab 0 + 0x428#64) boxPtr
          ipm update hu2c0 consuming [h0, h8] by optEd_none_to_uninit_at (ab 0) 0x2c0 htail
          ipm update intro
          have hm48 : (ptsToUninit (ab 0 + 0x428#64) 8 ∗ ptsToUninit (ab 0 + 0x430#64) 40) =
              ptsToUninit (ab 0 + 0x428#64) 0x30 := (uninit_428_err48 (ab 0)).symm
          ipm goal apply by wp_ds_157 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr recvOpt boxPtr
            (k + 1) pa1 sa1 hlin (by omega) hdec hab hsret_b (by omega) (by omega) (by omega) (by omega)
          dsimp only [ChErrPre]; rw [← hm48]; ipm frame!
      | some spb =>
        v5_ipm_do (prog_pure_n 2)
        ipm goal apply by wpOps_progLoad_bupd
        ipm have hsend_ed consuming hsend by optEd_some_open block (ab 0 + 0x2c0#64) spb
        ipm update exists cap1, exists buf1, exists cap2, exists buf2,
          [pure hcap_p, h0, h8, h10, hb1, h18, h20, h28, hb2, hu30] consuming hsend_ed by
          epochDirection_drop_bupd block (ab 0 + 0x2c0#64) spb
        ipm update intro
        rcases hcap_p with ⟨hc1, hnz1, hc2, hnz2⟩
        ipm have h0 consuming h0 by Entails.of_eq (ptsToU64_eq_ptsTo_at rfl)
        ipm have h8 consuming h8 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by bv_omega))
        ipm have h10 consuming h10 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 16#64 = ab 0 + 0x2d0#64 by bv_omega))
        ipm have h18 consuming h18 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 0x18#64 = ab 0 + 0x2d8#64 by bv_omega))
        ipm have h20 consuming h20 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 0x20#64 = ab 0 + 0x2e0#64 by bv_omega))
        ipm have h28 consuming h28 by Entails.of_eq (ptsToU64_eq_ptsTo_at (show (ab 0 + 0x2c0#64) + 0x28#64 = ab 0 + 0x2e8#64 by bv_omega))
        ipm have hu30 consuming hu30 by Entails.of_eq (congrArg (fun a => ptsToUninit a 8) (show (ab 0 + 0x2c0#64) + 0x30#64 = ab 0 + 0x2f0#64 by bv_omega))
        v5_ipm_do prog_steps_block
        v5_branch hne
        · ipm goal apply by dsWp_153_bupd deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _
          ipm have h428' consuming h428' by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 boxPtr)) h428_eq)
          ipm update hu428_8 consuming h428' by ptsTo_u64_to_uninit (ab 0 + 0x428#64) boxPtr
          ipm update intro
          have hm48 : (ptsToUninit (ab 0 + 0x428#64) 8 ∗ ptsToUninit (ab 0 + 0x430#64) 40) =
              ptsToUninit (ab 0 + 0x428#64) 0x30 := (uninit_428_err48 (ab 0)).symm
          ipm goal apply by wp_ds_153 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr spb recvOpt
            cap1 cap2 buf1 buf2 boxPtr (k + 1) pa1 sa1 hlin (by omega) hdec hab hsret_b
            hc1 hnz1 hc2 hnz2 (by omega) (by omega) (by omega) (by omega)
          dsimp only [ChErrPre]; rw [← hm48]; ipm frame!
        · exfalso; exact cap_add_one_ne_zero hc1 (by simpa using hne)
    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-- `B197`: unexpected wire type for `links` (`tag = 6`, `[wt_tr8, 2]`) -> `errFrom` -> `B162`. -/
private theorem wp_ds_197 (stErr : PqRatchetState) (wtWord : BitVec 64) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      197 [.int .w64 wtWord, .int .w64 sretPtr, .int .w64 (ab 1 + 8#64), .int .w64 0x8000000000000006#64] := by
  have hab0 := hab.1
  have h1312 := dsAllocaOk_1312 hab
  have h428_eq : (ab 1 + 8#64) + 0xffffffffffffff08#64 = ab 0 + 0x428#64 := by rw [← h1312]; bv_omega
  have h428_sub : (ab 1 + 8#64) - 0xf8#64 = ab 0 + 0x428#64 := by rw [← h1312]; bv_omega
  have h430_eq : (ab 1 + 8#64) + 0xffffffffffffff10#64 = ab 0 + 0x430#64 := by rw [← h1312]; bv_omega
  have h431_eq : (ab 1 + 8#64) + 0xffffffffffffff11#64 = ab 0 + 0x431#64 := by rw [← h1312]; bv_omega
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; omega
  let pl2 : List (BitVec 8) := [wtWord.truncate 8, 2#8]
  let initBs := leBytes64 (kindWord 6) ++ pl2
  have hlen10 : initBs.length = 10 := by simp [initBs, pl2]
  have htake6 : initBs.take 8 = leBytes64 (kindWord 6) := by
    dsimp only [initBs]
    rw [List.take_append_of_le_length (by rw [length_leBytes64]),
        List.take_of_length_le (by rw [length_leBytes64])]
  have hef := ds_call_errFrom (mcs := deps.calleeStackU) (ab 0 + 0x428#64) initBs 0 pa sa
    deps.codec.allocStack hef_stk (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x428#64) initBs 0 pa sa)
  have hj1 := pts_join0 (ab 0 + 0x430#64) 1 [wtWord.truncate 8] [2#8] rfl (by simp)
  simp only [List.cons_append, List.nil_append] at hj1
  rw [show (ab 0 + 0x430#64) + BitVec.ofNat 64 1 = ab 0 + 0x431#64 by bv_omega] at hj1
  have hj2 := join_init_err (ab 0 + 0x428#64) (kindWord 6) pl2 (by simp [pl2])
  rw [show (ab 0 + 0x428#64) + 8#64 = ab 0 + 0x430#64 by bv_omega] at hj2
  have hu10 : (ab 0 + 0x428#64) + BitVec.ofNat 64 initBs.length = ab 0 + 0x432#64 := by
    rw [hlen10]; bv_omega
  rw [uninit_2c0_split4 (ab 0), uninit_428_err48 (ab 0),
      u_split (ab 0) 0x430 1 39 40, u_split (ab 0) 0x431 1 38 39,
      ← h428_eq, ← h430_eq, ← h431_eq]
  prog_steps_block
  prog_ext_call hef with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
      ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x70 ∗ ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗
      ptsToUninit (ab 0 + 0x458#64) 0xb8)
  · dsimp only [ChErrPre, mkV4GprSpec, matchGprList, Val.encodeLE]
    ipm enter as [h428, h431, h430, [hpq, hu160, ha1, hsret, hvec, hh], [hu70, [hu330, [hu38, hu458]]]]
    ipm goal split left [h428, h430, h431, hu38, hh]
    · ipm goal split
      · exact ⟨h428_sub, add_bnd_v5 (p := ab 0) (off := 0x428) (sz := 48) (by omega),
          by omega, by omega, ⟨6, by decide, htake6⟩, by omega, by omega⟩
      · rw [h428_eq, h430_eq, h431_eq, ← hj2, ← hj1, hu10,
            show 48 - initBs.length = 38 by omega,
            show kindWord 6 = 0x8000000000000006#64 from rfl]
        ipm frame!
    · ipm frame!
  · intro rets; rcases rets with _ | ⟨v, rest⟩
    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
    · cases v with
      | int w boxPtr =>
        cases w with
        | w64 =>
          rcases rest with _ | ⟨_, _⟩
          · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
            prog_steps_block
            ipm enter as [[hu48, herr, hh1], [hpq, hu160, ha1, hsret, hvec, hu70, hu330, hu458]]
            ipm goal apply by wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 (Or.inl rfl)
              stErr boxPtr 0 (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide) hdec
              hab hsret_b (by omega) (by omega) (by omega) (by omega)
            dsimp only [ChErrPre]; rw [uninit_2c0_split4 (ab 0)]; ipm frame!
          · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-! ## 4. `ChainEpochPB` Push: 112B NEON Append (`B43`), `grow_one` (`B90`), & Cap Check (`B42`) -/

omit [SepPersistent ctx] in
/-- `B43`: copy 112-byte `ChainEpochPB` from `ab 0 + 0x2c0` into `bufPtr + links.length * 112` -> `B30`. -/
private theorem wp_ds_43 (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (ep : ChainEpochPB) (rest_f rest_f' : List (BitVec 8))
    (limit_ch : BitVec 64) (cap' : Nat) (bufPtr' : BitVec 64) (pa' sa' : Nat) (v8' : BitVec 128)
    (hab : DsAllocaOk ab) (hv8' : v8'.truncate 64 = 1#64)
    (hmf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
      .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f'))
    (hlt_rf : rest_f'.length < rest_f.length)
    (hcap_lt : curCh.links.length < cap') (hcap63 : cap' * 112 < 2 ^ 63)
    (hbnz : bufPtr' ≠ 0#64) (hbal : bufPtr'.toNat % 8 = 0)
    (hbbnd : bufPtr'.toNat + cap' * 112 ≤ 2 ^ 64)
    (hexact' : (mode == .canon) = true → cap' = 4)
    (hlin_bud : mode = .linear →
      physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
      slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa')
    (hcan_bud : mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa')
    (hok30 : ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      curM epBaseP epBaseS fr curCh rest_f limit_ch) :
    (ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_f' ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
     ptsToU64 (ab 0 + 0x190#64) .full (BitVec.ofNat 64 cap') ∗
     ptsToU64 (ab 0 + 0x198#64) .full bufPtr' ∗
     ptsToU64 (ab 0 + 0x1a0#64) .full (BitVec.ofNat 64 curCh.links.length) ∗
     ChainEpochPBSliceOwn block bufPtr' .full curCh.links ∗
     ptsToUninit (bufPtr' + BitVec.ofNat 64 (curCh.links.length * 112))
       ((cap' - curCh.links.length) * 112) ∗
     block bufPtr' (cap' * 112) ∗
     MaybeZeroCapByteVecOwn fr block (ab 0 + 0x1a8#64) curCh.nextRoot ∗
     ptsToU64 (ab 0 + 0x1c0#64) .full curCh.currentEpoch ∗
     ptsToU64 (ab 0 + 0x1c8#64) .full curCh.sendEpoch ∗
     OptChainParamsPBOwn (ab 0 + 0x1d0#64) .full curCh.params ∗
     ptsToU32 (ab 0 + 0x1dc#64) .full curCh.direction ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     EpScratch (block := block) ab ep ∗ ptsToUninit sretPtr 0x160 ∗ heap pa' sa') ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      43 [.int .w64 sretPtr, .int .w64 (ab 1 + 8#64), .int .w64 0x8000000000000006#64,
          .int .w64 (ab 0 + 0x160#64), .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1e0#64),
          .int .w64 (BitVec.ofNat 64 curCh.links.length), .int .w64 nicheMinus2Word,
          .int .w64 1#64, .v128 v8', .int .w64 limit_ch] := by
  have hab0 := hab.1
  dsimp only [EpScratch]
  ipm enter as [hu150, hcur, hdata, hvs, hvn, hcap, hbuf, hlen, hslice, hrem, hblk, hnr, hce, hse, hcp, hdir,
    hin, [hep, hu330, hu428, hu458], hsret, hh]
  ipm have exists epBytes, exists H_ep, [pure hrel, hsrc, hH] consuming hep by
    relocatable_chainEpochPBOwn block ep (ab 0 + 0x2c0#64)
      (add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 112) (by omega))
  rcases hrel with ⟨hep_len, hmk_ep⟩
  obtain ⟨qs, hqs_eq⟩ := ptsTo_112_exists_q128 epBytes hep_len
  let dst : BitVec 64 := bufPtr' + BitVec.ofNat 64 curCh.links.length * 0x70#64
  have hmadd : dst = bufPtr' + BitVec.ofNat 64 (curCh.links.length * 112) := by
    dsimp only [dst]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hdst_bnd : dst.toNat + 112 ≤ 2 ^ 64 := by
    rw [hmadd]
    have : curCh.links.length * 112 + 112 ≤ cap' * 112 := by
      calc curCh.links.length * 112 + 112 = (curCh.links.length + 1) * 112 := by omega
        _ ≤ cap' * 112 := Nat.mul_le_mul_right 112 hcap_lt
    exact add_off_bnd hbbnd this
  have hrem_split : ptsToUninit (bufPtr' + BitVec.ofNat 64 (curCh.links.length * 112))
      ((cap' - curCh.links.length) * 112) =
      (ptsToUninit dst 112 ∗ ptsToUninit (dst + BitVec.ofNat 64 112)
        ((cap' - (curCh.links.length + 1)) * 112)) := by
    rw [← hmadd]
    have hmul : (cap' - curCh.links.length) * 112 = 112 + (cap' - (curCh.links.length + 1)) * 112 := by
      have : cap' - curCh.links.length = 1 + (cap' - (curCh.links.length + 1)) := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [hmul]; exact ptsToUninit_split_len dst 112 _ (by omega)
  ipm have [hq0, hq1, hq2, hq3, hq4, hq5, hq6] consuming hsrc by
    Entails.of_eq (hqs_eq (ab 0) 0x2c0).symm
  ipm have [[hd0, hd1, hd2, hd3, hd4, hd5, hd6], hremTail] consuming hrem by
    Entails.of_eq (hrem_split.trans (congrArg (· ∗ _) (uninit_112_q128 dst)))
  ipm have hbuf consuming hbuf by Entails.of_eq (rfl : ptsToU64 (ab 0 + 0x198#64) .full bufPtr' = ptsTo (ab 0 + 0x198#64) .full (leBytes64 bufPtr'))
  ipm have hlen consuming hlen by Entails.of_eq (rfl : ptsToU64 (ab 0 + 0x1a0#64) .full (BitVec.ofNat 64 curCh.links.length) = ptsTo (ab 0 + 0x1a0#64) .full (leBytes64 (BitVec.ofNat 64 curCh.links.length)))
  ipm exit
  prog_steps_block
  ipm enter as [hlen, hd2, hd1, hd0, hd6, hd5, hd4, hd3, _, [[[[[[[[[[[[[[[[[[[[[[[[[[[[hu150, hcur], hdata], hvs], hvn], hcap], hslice], hblk], hnr], hce], hse], hcp], hdir], hin], hu330], hu428], hu458], hsret], hh], hH], hq0], hq1], hq2], hq3], hq4], hq5], hq6], hremTail], hbuf]]
  ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 30 _
    ⟨_, _, _, _, _, _, _, rfl⟩
  ipm have hsrc_raw consuming [hq0, hq1, hq2, hq3, hq4, hq5, hq6] by
    Entails.of_eq (hqs_eq (ab 0) 0x2c0)
  ipm update hu70 consuming hsrc_raw by bupd_uninit_pts (ab 0 + 0x2c0#64) epBytes 112 hep_len
  ipm update intro
  have hdst_eq : (ptsTo dst .full (leBytes128 (qs 0)) ∗
      ptsTo (dst + 0x10#64) .full (leBytes128 (qs 1)) ∗
      ptsTo (dst + 0x20#64) .full (leBytes128 (qs 2)) ∗
      ptsTo (dst + 0x30#64) .full (leBytes128 (qs 3)) ∗
      ptsTo (dst + 0x40#64) .full (leBytes128 (qs 4)) ∗
      ptsTo (dst + 0x50#64) .full (leBytes128 (qs 5)) ∗
      ptsTo (dst + 0x60#64) .full (leBytes128 (qs 6))) = ptsTo dst .full epBytes := by
    simpa only [q128Pts7, BitVec.add_zero, Nat.zero_add] using hqs_eq dst 0
  ipm have hdst_raw consuming [hd0, hd1, hd2, hd3, hd4, hd5, hd6] by Entails.of_eq hdst_eq
  ipm have hep_dst consuming [hdst_raw, hH] by hmk_ep dst hdst_bnd
  ipm have hep_dst consuming hep_dst by Entails.of_eq (congrArg (fun a => ChainEpochPBOwn block a .full ep) hmadd)
  ipm have hslice' consuming [hslice, hep_dst] by
    chainEpochPBSliceOwn_append_singleton block .full curCh.links ep bufPtr'
  have hlen_inc : BitVec.ofNat 64 curCh.links.length + 1#64 =
      BitVec.ofNat 64 (curCh.links ++ [ep]).length := by
    rw [List.length_append, List.length_singleton]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdst_next : dst + BitVec.ofNat 64 112 =
      bufPtr' + BitVec.ofNat 64 ((curCh.links ++ [ep]).length * 112) := by
    rw [hmadd, List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  ipm goal apply by hok30 ep rest_f' pa' sa' v8' hmf hlt_rf hv8' hlin_bud hcan_bud
  dsimp only [ChLivePre]; rw [uninit_2c0_split4 (ab 0)]; ipm frame!
  dsimp only [ChainFlexOwn]
  ipm goal exists cap', bufPtr'
  have hcap_nz : cap' ≠ 0 := by omega
  have hlen_app : (curCh.links ++ [ep]).length = curCh.links.length + 1 := by simp
  simp only [hcap_nz, ↓reduceIte, hlen_app]
  ipm goal split
  · exact ⟨add_bnd_v5 (p := ab 0) (off := 0x190) (sz := 0x50) (by omega),
      by omega, hcap63, hbnz, hbal, hbbnd, fun hc => by simp [hexact' hc]⟩
  · rw [← hlen_app, ← hlen_inc, ← hdst_next,
        show (ab 0 + 0x190#64) + 8#64 = ab 0 + 0x198#64 by bv_omega,
        show (ab 0 + 0x190#64) + 0x10#64 = ab 0 + 0x1a0#64 by bv_omega,
        show (ab 0 + 0x190#64) + 0x18#64 = ab 0 + 0x1a8#64 by bv_omega,
        show (ab 0 + 0x190#64) + 0x30#64 = ab 0 + 0x1c0#64 by bv_omega,
        show (ab 0 + 0x190#64) + 0x38#64 = ab 0 + 0x1c8#64 by bv_omega,
        show (ab 0 + 0x190#64) + 0x40#64 = ab 0 + 0x1d0#64 by bv_omega,
        show (ab 0 + 0x190#64) + 0x4c#64 = ab 0 + 0x1dc#64 by bv_omega]
    dsimp only [ptsToU64, Val.encodeLE]
    simp only [hlen_app]; ipm frame!

/-- `B42` + `B90`: check `links.len == links.cap`, grow if full, then `wp_ds_43`. -/
private theorem wp_ds_42 (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (ep : ChainEpochPB) (rest_f rest_f' : List (BitVec 8))
    (limit_ch : BitVec 64) (pa_ep sa_ep : Nat) (v8' : BitVec 128)
    (hab : DsAllocaOk ab) (hv8' : v8'.truncate 64 = 1#64)
    (hmf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
      .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f'))
    (hlt_rf : rest_f'.length < rest_f.length) (hmax_cap : curCh.links.length ≤ deps.maxEpochCap)
    (hlin_bud : mode = .linear →
      deps.growEpochPhys ≤ pa_ep ∧ deps.growEpochSlots ≤ sa_ep ∧
      physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa_ep - deps.growEpochPhys ∧
      slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa_ep - deps.growEpochSlots)
    (hcan_bud : mode = .canon →
      curCh.links.length < 4 ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) ≤ pa_ep ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) ≤ sa_ep)
    (hok30 : ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      curM epBaseP epBaseS fr curCh rest_f limit_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f' pa_ep sa_ep ∗
      EpScratch (block := block) ab ep) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      42 (dsEpBaseArgs ab sretPtr v8' limit_ch) := by
  have hab0 := hab.1
  have hstk := deps.calleeStackU_bounds
  dsimp only [ChLivePre]
  ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hsc]
  ipm have exists cap, exists bufPtr,
    [pure hchp, hcap, hbuf, hlen, hbody, hnr, hce, hse, hcp, hdir] consuming hch by
    chainFlex_open (mode == .canon) fr block (ab 0) curCh
  rcases hchp with ⟨hb190, hle_cap, hcap63, hbnz, hbal, hbbnd, hexact⟩
  v5_ipm_do prog_steps_block
  v5_branch heq
  · have hcap_eq : curCh.links.length = cap :=
      (ofNat_eq_iff (by omega) (by omega)).mp (by simpa using heq)
    subst hcap_eq
    have hcan_nil : mode = .canon → curCh.links = [] := by
      intro hm; subst hm
      have hcap0 := hexact rfl; have hlt4 := (hcan_bud rfl).1
      exact List.eq_nil_of_length_eq_zero (by split_ifs at hcap0 <;> omega)
    have ⟨hgp, hgs⟩ : growEpochCostP mode deps.growEpochPhys ≤ pa_ep ∧
        growEpochCostS mode deps.growEpochSlots ≤ sa_ep := by
      cases mode with
      | linear => exact ⟨(hlin_bud rfl).1, (hlin_bud rfl).2.1⟩
      | canon =>
        have hlen0 : curCh.links.length = 0 := by rw [hcan_nil rfl]; rfl
        have ⟨_, hp, hs⟩ := hcan_bud rfl; simp only [hlen0, ↓reduceIte] at hp hs
        dsimp only [growEpochCostP, growEpochCostS]; exact ⟨by omega, by omega⟩
    have hbody_eq : (if curCh.links.length = 0 then emp
        else ChainEpochPBSliceOwn block bufPtr .full curCh.links ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (curCh.links.length * 112)) ((curCh.links.length - curCh.links.length) * 112) ∗
             block bufPtr (curCh.links.length * 112)) =
        (if curCh.links.length = 0 then emp
         else ChainEpochPBSliceOwn block bufPtr .full curCh.links ∗ block bufPtr (curCh.links.length * 112)) := by
      simp only [Nat.sub_self, Nat.zero_mul, ptsToUninit_zero, emp_sepConj]
    ipm have hbody consuming hbody by Entails.of_eq hbody_eq
    have hgr := ds_call_growEpoch (mcs := deps.calleeStackU) (ab 0 + 0x190#64) bufPtr curCh.links
      pa_ep sa_ep (growEpochCostP mode deps.growEpochPhys) (growEpochCostS mode deps.growEpochSlots)
      deps.growEpochStack hstk.2.2.2.2.1
      (deps.grow_epoch_ok (ab 0 + 0x190#64) bufPtr curCh.links pa_ep sa_ep hmax_cap hcan_nil)
    v5_ipm_do prog_steps_block
    ipm exit
    prog_ext_call hgr with (ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_f' ∗
        ptsTo dataPtr dq bs ∗ VecShell ∗
        OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
        ptsTo (ab 0 + 0x1a0#64) .full (leBytes64 (BitVec.ofNat 64 curCh.links.length)) ∗
        MaybeZeroCapByteVecOwn fr block (ab 0 + 0x1a8#64) curCh.nextRoot ∗
        ptsToU64 (ab 0 + 0x1c0#64) .full curCh.currentEpoch ∗
        ptsToU64 (ab 0 + 0x1c8#64) .full curCh.sendEpoch ∗
        OptChainParamsPBOwn (ab 0 + 0x1d0#64) .full curCh.params ∗
        ptsToU32 (ab 0 + 0x1dc#64) .full curCh.direction ∗
        OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
        EpScratch (block := block) ab ep ∗ ptsToUninit sretPtr 0x160)
    · ipm enter as [_, [[[[[[[[[[[[[[[[[hbody, hdir], hcp], hse], hce], hnr], hlen], hbuf], hcap], hsc], hh], hsret], hin], hvn], hvs], hdata], hcur], hu150]]
      ipm goal split left [hcap, hbuf, hbody, hh]
      · dsimp only [mkV4GprSpec, matchGprList, ptsToU64]
        ipm goal split
        · exact ⟨by bv_omega, add_bnd_v5 (p := ab 0) (off := 0x190) (sz := 24) (by omega), hbnz, hbbnd, hgp, hgs⟩
        · rw [show (ab 0 + 0x190#64) + 8#64 = ab 0 + 0x198#64 by bv_omega]; ipm frame!
      · ipm frame!
    · intro rets; rcases rets with _ | ⟨_, _⟩
      · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.nil_append]
        ipm enter as [[exists newCap, exists newPtr, exists pa', exists sa',
            [pure hgp', hcap', hbuf', hslice', hrem', hblk', hh']],
          [hu150, hcur, hdata, hvs, hvn, hlen, hnr, hce, hse, hcp, hdir, hin, hsc, hsret]]
        rcases hgp' with ⟨hlt_new, hnew_eq4, hnew63, hnz_new, hal_new, hbnd_new, hpa_sub, hsa_sub⟩
        v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
        v5_ipm_do (dsimp only [wpOps, wpTerm])
        have hexact' : (mode == .canon) = true → newCap = 4 := by
          cases mode with
          | linear => intro h; cases h
          | canon => intro _; exact hnew_eq4 (by rw [hcan_nil rfl]; rfl)
        have hlin' : mode = .linear →
            physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
            slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa' := by
          intro hm; subst hm; have ⟨_, _, hp, hs⟩ := hlin_bud rfl
          dsimp only [growEpochCostP, growEpochCostS] at hpa_sub hsa_sub; exact ⟨by omega, by omega⟩
        have hcan' : mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa' := by
          intro hm; subst hm; have hlen0 : curCh.links.length = 0 := by rw [hcan_nil rfl]; rfl
          have ⟨_, hp, hs⟩ := hcan_bud rfl; simp only [hlen0, ↓reduceIte] at hp hs
          dsimp only [growEpochCostP, growEpochCostS] at hpa_sub hsa_sub; exact ⟨by omega, by omega⟩
        ipm have hbuf' consuming hbuf' by
          Entails.of_eq (congrArg (fun a => ptsToU64 a .full newPtr) (show (ab 0 + 0x190#64) + 8#64 = ab 0 + 0x198#64 by bv_omega))
        ipm goal apply by wp_ds_43 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          curM epBaseP epBaseS fr curCh ep rest_f rest_f' limit_ch newCap newPtr pa' sa' v8_new
          hab (hv8_eq.trans hv8') hmf hlt_rf hlt_new hnew63 hnz_new hal_new hbnd_new
          hexact' hlin' hcan' hok30
        dsimp only [ptsToU64]; ipm frame!
      · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
  · have hcap_ne : curCh.links.length ≠ cap := by rintro rfl; simp at heq
    have hcap_lt : curCh.links.length < cap := by omega
    have hcap_nz : cap ≠ 0 := by omega
    have hbody_eq : (if cap = 0 then emp
        else ChainEpochPBSliceOwn block bufPtr .full curCh.links ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (curCh.links.length * 112)) ((cap - curCh.links.length) * 112) ∗
             block bufPtr (cap * 112)) =
        (ChainEpochPBSliceOwn block bufPtr .full curCh.links ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (curCh.links.length * 112)) ((cap - curCh.links.length) * 112) ∗
         block bufPtr (cap * 112)) := by simp only [hcap_nz, ↓reduceIte]
    ipm have [hslice, [hrem, hblk]] consuming hbody by Entails.of_eq hbody_eq
    have hexact' : (mode == .canon) = true → cap = 4 := by
      cases mode with
      | linear => intro h; cases h
      | canon =>
        intro hc; have hcap0 := hexact hc
        split_ifs at hcap0 with h0
        · exact absurd hcap0 hcap_nz
        · exact hcap0
    have hlin' : mode = .linear →
        physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa_ep ∧
        slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa_ep := by
      intro hm; subst hm; have ⟨_, _, hp, hs⟩ := hlin_bud rfl; exact ⟨by omega, by omega⟩
    have hcan' : mode = .canon → epBaseP ≤ pa_ep ∧ epBaseS ≤ sa_ep := by
      intro hm; subst hm; have hcap0 := hexact rfl
      have hlen_nz : curCh.links.length ≠ 0 := by intro h0; simp [h0] at hcap0; exact hcap_nz hcap0
      have ⟨_, hp, hs⟩ := hcan_bud rfl; simp only [hlen_nz, ↓reduceIte] at hp hs; exact ⟨by omega, by omega⟩
    ipm goal apply by wp_ds_43 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      curM epBaseP epBaseS fr curCh ep rest_f rest_f' limit_ch cap bufPtr pa_ep sa_ep v8'
      hab hv8' hmf hlt_rf hcap_lt hcap63 hbnz hbal hbbnd hexact' hlin' hcan' hok30
    dsimp only [ptsToU64]; ipm frame!

/-! ## 5. Inlined `ChainEpochPB::merge` Field Handlers & Loop (`B70..B89`, `B39..B41`, `B68..B69`) -/

section EpInner

variable (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
  (hab : DsAllocaOk ab)
  (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
  (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB)
  (rest_f rest_ep0 : List (BitVec 8)) (len_ep limit_ch : BitVec 64) (epFuel : Nat)
  (ih : EpB71Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
    curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch epFuel)
  (herr_to_dec : ∀ e, mergeMessage ChainEpochPB.mergeField .lengthDelimited default rest_f 99 = .error e →
    spqrDecodeState bs = .error .stateDecode)
  (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
  (hdv0 : decodeVarint rest_f = .ok (len_ep, rest_ep0)) (hlen_le : len_ep.toNat ≤ rest_ep0.length)

include hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep
  limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le

/-- `B70`: unknown `ChainEpoch` field -> `skipField(..., 98)` -> `B71` / `B152`. -/
private theorem wp_ds_70
    (curEp : ChainEpochPB) (cur_ep rest_e : List (BitVec 8)) (tag : BitVec 32)
    (wt_e : WireType) (keyVal : BitVec 64) (pa_ep sa_ep : Nat) (v8' : BitVec 128)
    (hfuel : rest_e.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_e.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ep = .ok ((tag, wt_e), rest_e)) (ht1 : tag ≠ 1#32) (ht2 : tag ≠ 2#32)
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_e pa_ep sa_ep ∗
      EpScratch (block := block) ab curEp) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      70 [.int .w64 (keyVal &&& 7#64), .int .w64 sretPtr, .int .w64 (ab 1 + 8#64),
          .int .w64 0x8000000000000006#64, .int .w64 (ab 0 + 0x160#64), .int .w64 vecNoneNicheWord,
          .int .w64 (ab 0 + 0x1e0#64), .int .w64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
          .int .w64 nicheMinus2Word, .int .w64 1#64, .v128 v8', .int .w64 limit_ch,
          .int .w64 (BitVec.zeroExtend 64 tag), .int .w64 (ab 0 + 0x2c0#64)] := by
  have hab0 := hab.1
  have hlin : mode = .linear := epLoopBudgetU_lin_of_skip hgt hdk ht1 ht2 hbud
  subst hlin
  have hsk_stk : deps.codec.skipStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl
    have h2 := deps.codec.baseCalleeStack_bounds.2.1; omega
  have hre_max : rest_e.length ≤ deps.codec.maxWireLen := by omega
  rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
  have hslack_p := ep_linear_slack_k (C := deps.codec.stepPhys) (G := deps.growEpochPhys)
    (E := deps.codec.errPhys) (remLen := rest_e.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by omega)
    hphys_in hpa_ep
  have hslack_s := ep_linear_slack_k (C := deps.codec.stepSlots) (G := deps.growEpochSlots)
    (E := deps.codec.errSlots) (remLen := rest_e.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by omega)
    hslots_in hsa_ep
  have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hsk := ds_call_skipField (mcs := deps.calleeStackU) wt_e tag 98 (ab 1) (ab 0 + 0x150#64)
    dataPtr dq bs rest_e pa_ep sa_ep deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack hsk_stk
    (sub_skip_field_u_ok deps.codec rfl wt_e tag 98 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_e
      pa_ep sa_ep hre_max)
  prog_steps_block
  prog_ext_call hsk with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
      OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
      ChainFlexOwn false fr block (ab 0 + 0x190#64) curCh ∗
      OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
      ptsToUninit sretPtr 0x160 ∗ EpScratch (block := block) ab curEp)
  · dsimp only [ChLivePre, mkV4GprSpec, matchGprList]
    ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hsc]
    ipm goal split left [hcur, hdata, hh]
    · ipm goal split
      · exact ⟨hwt_tr8.symm, by bv_omega, by bv_omega, by decide, by decide, by omega, by omega⟩
      · ipm frame!
    · ipm frame!
  · intro rets; rcases rets with _ | ⟨v, rest⟩
    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
    · cases v with
      | int w retSk =>
        cases w with
        | w64 =>
          rcases rest with _ | ⟨_, _⟩
          · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
            rcases hsk_r : skipField wt_e tag rest_e 98 with e_sk | rest_e'
            · dsimp only
              ipm enter as [[exists pa', exists sa', [pure hpe, h1_p, hu150_16, hdata', herr, hh']],
                [hu150, hvs, hvn, hch, hin, hsret, hsc]]
              rcases hpe with ⟨hpa', hsa'⟩
              ipm have [pure hne0, herr] consuming herr by err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)
              have hmf : ChainEpochPB.mergeField curEp tag wt_e rest_e 98 = .error e_sk := by
                simp [ChainEpochPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2, hsk_r, Bind.bind, Except.bind]
              obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainEpochPB_mergeField
                hdv0 hlen_le hgt hdk hmf hloop_eq
              v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
              v5_ipm_do prog_steps_block
              v5_branch hnz
              · ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 152 _
                  ⟨_, _, _, _, _, _, _, rfl⟩
                ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                ipm update intro
                have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                    ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                ipm have hvec consuming [hdata', hvs] by hreclose_vec
                ipm have hpq consuming [hvn, hch, hin] by
                  pq_reclose_chain_flex false fr block (ab 0) curM curCh
                    (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                ipm goal apply by wp_ds_152 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                  { curM with chain := some curCh } curEp retSk 0 pa' sa' rfl (by decide)
                  (herr_to_dec em hem) hab hsret_b (by omega) (by omega)
                  (by dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys]; omega)
                  (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots]; omega)
                dsimp only [ChErrPre, EpScratch]; rw [← hu160_m]; ipm frame!
              · exfalso; exact hne0 (by simpa using hnz)
            · dsimp only
              ipm enter as [[pure hret0, hcur', hdata', hh'], [hu150, hvs, hvn, hch, hin, hsret, hsc]]
              have ⟨hle_sk, _⟩ := skipField_suffix hsk_r
              have hmf : ChainEpochPB.mergeField curEp tag wt_e rest_e 98 = .ok (curEp, rest_e') := by
                simp [ChainEpochPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2, hsk_r, Bind.bind, Except.bind]
              have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainEpochPB_mergeField hgt hdk hmf hloop_eq
              have hbud' : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
                  curCh curEp rest_e' pa_ep sa_ep := by
                have hm1 := Nat.mul_le_mul_left deps.codec.stepPhys (show rest_ep0.length - cur_ep.length ≤ rest_ep0.length - rest_e'.length by omega)
                have hm2 := Nat.mul_le_mul_left deps.codec.stepSlots (show rest_ep0.length - cur_ep.length ≤ rest_ep0.length - rest_e'.length by omega)
                exact ⟨hphys_in, hslots_in, by omega, by omega⟩
              v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
              v5_ipm_do prog_steps_block
              v5_branch hnz
              · exfalso; simp [hret0] at hnz
              · ipm goal apply by ih curEp rest_e' pa_ep sa_ep v8_new (by omega) (by omega) (hv8_eq.trans hv8') hloop' hbud'
                dsimp only [ChLivePre]; ipm frame!
          · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

set_option hygiene false in
/-- Unified V5 generator for `B80` (`recv`) & `B84` (`send`) `EpochDirection::merge` calls. -/
local macro "def_ds_ed_merge" name:ident isSendNum:num : command => do
  let isSend := isSendNum.getNat != 0
  let tagVal ← if isSend then `(term| 1#32) else `(term| 2#32)
  let bidLit := Lean.Syntax.mkNumLit (if isSend then "84" else "80")
  let isSendTerm ← if isSend then `(term| true) else `(term| false)
  let fldOff ← if isSend then `(term| 0x2c0#64) else `(term| 0x2f8#64)
  let othOff ← if isSend then `(term| 0x2f8#64) else `(term| 0x2c0#64)
  let othOpt ← if isSend then `(term| recvOpt) else `(term| sendOpt)
  let depsId := Lean.mkIdent `deps
  let errSteps ← if isSend then `(tactic| v5_ipm_do prog_steps_block) else `(tactic| (v5_ipm_do prog_steps_block; v5_ipm_do prog_steps_block))
  `(
    private theorem $name
        (sendOpt recvOpt : Option EpochDirectionPB) (ed0 : EpochDirectionPB)
        (cur_ep rest_e : List (BitVec 8)) (wt_e : WireType) (keyVal : BitVec 64)
        (pa_ep sa_ep : Nat) (v8' : BitVec 128)
        (hed0 : ed0 = (if $isSendTerm then sendOpt else recvOpt).getD default)
        (hfuel : rest_e.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel)
        (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
        (hlt_dv : rest_e.length < cur_ep.length) (hv8' : v8'.truncate 64 = 1#64)
        (hwt_tr8 : wt_e.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur_ep = .ok (($tagVal, wt_e), rest_e))
        (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
            default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
          mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
            ⟨sendOpt, recvOpt⟩ cur_ep (rest_ep0.length - len_ep.toNat) 98)
        (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
          curCh ⟨sendOpt, recvOpt⟩ cur_ep pa_ep sa_ep) :
        (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_e pa_ep sa_ep ∗
         EpochDirFlexOwn (mode == .canon, mode == .canon) block (ab 0 + $fldOff) ed0 ∗
         OptEpochDirectionPBOwn block (ab 0 + $othOff) .full $othOpt ∗
         ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
         ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
        DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          $bidLit [.int .w64 (keyVal &&& 7#64), .int .w64 sretPtr, .int .w64 (ab 1 + 8#64),
              .int .w64 0x8000000000000006#64, .int .w64 (ab 0 + 0x160#64), .int .w64 vecNoneNicheWord,
              .int .w64 (ab 0 + 0x1e0#64), .int .w64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
              .int .w64 nicheMinus2Word, .int .w64 1#64, .v128 v8',
              .int .w64 limit_ch, .int .w64 (ab 0 + 0x2c0#64)] := by
      have hab0 := hab.1
      have h1312 := dsAllocaOk_1312 hab
      have h428_eq : (ab 1 + 8#64) + 0xffffffffffffff08#64 = ab 0 + 0x428#64 := by rw [← h1312]; bv_omega
      have hstk := ($depsId).calleeStackU_bounds
      have hmax_lt := ($depsId).codec.h_maxWireLen_lt
      have hre_max : rest_e.length ≤ ($depsId).codec.maxWireLen := by omega
      have ⟨hp_need, hs_need, hcan_ed⟩ :=
        epLoopBudgetU_ed_step $isSendTerm hed0 hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk hbud
      have hcan_ed' : mode = .canon →
          (mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e
            (mode == .canon, mode == .canon) ed0 rest_e 98).isSome = true := by
        intro hm; subst hm; rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl]; exact (hcan_ed rfl).2
      have hed := ds_call_subMessageMerge (sym := 7) (mcs := ($depsId).calleeStackU)
        (msgOwnIn := fun b p _ m => EpochDirFlexOwn (mode == .canon, mode == .canon) b p m)
        (msgOwnOut := EpochDirectionPBOwn) (mergeField := EpochDirectionPB.mergeField)
        wt_e 98 1 (ab 0 + $fldOff) (ab 1) (ab 0 + 0x150#64) dataPtr dq ed0 bs rest_e pa_ep sa_ep
        (msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon ($depsId).codec.stepPhys ($depsId).codec.errPhys 1
          wt_e (mode == .canon, mode == .canon) ed0 rest_e 98)
        (msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon ($depsId).codec.stepSlots ($depsId).codec.errSlots 1
          wt_e (mode == .canon, mode == .canon) ed0 rest_e 98)
        (($depsId).codec.stackNeedU 0 5360) hstk.2.1
        (sub_message_merge_u_ok (basePtr := dataPtr) (baseBs := bs)
          (merge_epoch_direction_unified_atom_ok ($depsId).codec
            (ab 0 + $fldOff) (ab 1) (ab 0 + 0x150#64)
            (dataPtr + BitVec.ofNat 64 (bs.length - rest_e.length)) dq (mode == .canon, mode == .canon)
            ed0 rest_e pa_ep sa_ep wt_e hre_max hcan_ed' ($depsId).h_code_ed ($depsId).h_ven_ed))
      prog_steps_block
      prog_ext_call hed with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
          OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
          ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) curCh ∗
          OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
          ptsToUninit sretPtr 0x160 ∗
          OptEpochDirectionPBOwn block (ab 0 + $othOff) .full $othOpt ∗
          ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
          ptsToUninit (ab 0 + 0x458#64) 0xb8)
      · dsimp only [ChLivePre, mkV4GprSpec, matchGprList]
        ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hed_o, hother, hu330, hu428, hu458]
        ipm goal split left [hed_o, hcur, hdata, hh]
        · ipm goal split
          · exact ⟨hwt_tr8.symm, by bv_omega, by bv_omega, by decide, Nat.lt_of_le_of_lt hre_max hmax_lt, hp_need, hs_need⟩
          · ipm frame!
        · ipm frame!
      · intro rets; rcases rets with _ | ⟨v, rest⟩
        · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        · cases v with
          | int w retEd =>
            cases w with
            | w64 =>
              rcases rest with _ | ⟨_, _⟩
              · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
                rcases hm_ed : mergeMessage EpochDirectionPB.mergeField wt_e ed0 rest_e 98 with e_ed | ⟨ed', rest_e'⟩
                · dsimp only
                  ipm enter as [[exists edErr, exists pa', exists sa', [pure hpe, hedErr, h1_p, hu150_16, hdata', herr, hh']],
                    [hu150, hvs, hvn, hch, hin, hsret, hother, hu330, hu428, hu458]]
                  rcases hpe with ⟨hpa_sub, hsa_sub⟩
                  ipm have [pure hbox_ne, herr] consuming herr by err_ptr_ne_zero (block := block) (errPtr := retEd) (k := 1)
                  have hm_ed' := hm_ed; rw [hed0] at hm_ed'; simp only [Bool.false_eq_true, ↓reduceIte] at hm_ed'
                  have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ $tagVal wt_e rest_e 98 = .error e_ed := by
                    simp [ChainEpochPB.mergeField, mergeOptMessage_err hm_ed', Bind.bind, Except.bind]
                  have hlin : mode = .linear := epLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
                  clear hcan_ed hcan_ed'; subst hlin
                  rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
                  have hep_b := ($depsId).codec.errPhys_bounds; have hes_b := ($depsId).codec.errSlots_bounds
                  obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainEpochPB_mergeField
                    hdv0 hlen_le hgt hdk hmf hloop_eq
                  have hslack_p := ep_linear_slack_k (C := ($depsId).codec.stepPhys) (G := ($depsId).growEpochPhys)
                    (E := ($depsId).codec.errPhys) (remLen := rest_e.length) (k := 3) hrf_lt_bs hr0_lt hcur_le (by omega) hphys_in hpa_ep
                  have hslack_s := ep_linear_slack_k (C := ($depsId).codec.stepSlots) (G := ($depsId).growEpochSlots)
                    (E := ($depsId).codec.errSlots) (remLen := rest_e.length) (k := 3) hrf_lt_bs hr0_lt hcur_le (by omega) hslots_in hsa_ep
                  dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
                  rw [hm_ed] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
                  v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                  v5_ipm_do prog_steps_block
                  v5_branch hbr <;> first
                  | (exfalso; first | exact hbox_ne (by simpa using hbr) | exact hbr (bne_iff_ne.mpr hbox_ne); done)
                  | (ipm have [hu428_8, hu428_40] consuming hu428 by
                       Entails.of_eq ((uninit_428_err48 (ab 0)).trans (congrArg (fun a => ptsToUninit a 8 ∗ _) h428_eq.symm))
                     $errSteps
                     ipm goal apply by dsWp_205_bupd ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _
                     ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                     ipm update intro
                     have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                         ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                     ipm have hvec consuming [hdata', hvs] by hreclose_vec
                     ipm have hpq consuming [hvn, hch, hin] by
                       pq_reclose_chain_flex false fr block (ab 0) curM curCh
                         (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                     ipm have hep_err consuming [hedErr, hother] by
                       chainEpoch_fold_dir $isSendTerm (ab 0) sendOpt recvOpt edErr
                         (add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 0x70) (by omega))
                     ipm goal apply by wp_ds_205 ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                       { curM with chain := some curCh }
                       (if $isSendTerm then { send := some edErr, recv := recvOpt } else { send := sendOpt, recv := some edErr })
                       retEd _ _ 1 pa' sa' rfl (by decide) (herr_to_dec em hem) hab hsret_b
                       (by omega) (by omega)
                       (by dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys]; omega)
                       (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots]; omega)
                     dsimp only [ChErrPre, Val.encodeLE]; rw [← hu160_m, ← h428_eq]; ipm frame!)
                · dsimp only
                  ipm enter as [[exists pa', exists sa', [pure hpok, hed', hcur', hdata', hh']],
                    [hu150, hvs, hvn, hch, hin, hsret, hother, hu330, hu428, hu458]]
                  rcases hpok with ⟨hret0, hpa_sub, hsa_sub⟩
                  have ⟨hlt_ed, _⟩ := mergeMessage_suffix hm_ed
                  have hm_ed' := hm_ed; rw [hed0] at hm_ed'; simp only [Bool.false_eq_true, ↓reduceIte] at hm_ed'
                  have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ $tagVal wt_e rest_e 98 =
                      .ok (if $isSendTerm then ⟨some ed', recvOpt⟩ else ⟨sendOpt, some ed'⟩, rest_e') := by
                    simp [ChainEpochPB.mergeField, mergeOptMessage_ok hm_ed', Bind.bind, Except.bind]
                  have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainEpochPB_mergeField hgt hdk hmf hloop_eq
                  have hbud' := epLoopBudgetU_ed_advance (isSend := $isSendTerm) hed0 hcur_le hgt hlt_dv (Nat.le_of_lt hlt_ed)
                    hdk hm_ed hpa_sub hsa_sub hbud
                  v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                  v5_ipm_do prog_steps_block
                  v5_branch hbr <;> first
                  | (exfalso; simp [hret0] at hbr; done)
                  | (v5_ipm_do prog_steps_block
                     ipm have hep' consuming [hed', hother] by
                       chainEpoch_fold_dir $isSendTerm (ab 0) sendOpt recvOpt ed'
                         (add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 0x70) (by omega))
                     ipm goal apply by ih (if $isSendTerm then ⟨some ed', recvOpt⟩ else ⟨sendOpt, some ed'⟩)
                       rest_e' pa' sa' v8_new (by omega) (by omega) (hv8_eq.trans hv8') hloop' hbud'
                     dsimp only [ChLivePre, EpScratch]; ipm frame!)
              · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
            | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
  )

def_ds_ed_merge wp_ds_80 0
def_ds_ed_merge wp_ds_84 1

/-- `B78..B79` (`isSend = false`) & `B82..B83` (`isSend = true`): optional init -> `wp_ds_ed_merge`. -/
private theorem wp_ds_ed_init (isSend : Bool)
    (curEp : ChainEpochPB) (cur_ep rest_e : List (BitVec 8)) (wt_e : WireType) (keyVal : BitVec 64)
    (pa_ep sa_ep : Nat) (v8' : BitVec 128)
    (hfuel : rest_e.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_e.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ep = .ok (((if isSend then 1#32 else 2#32), wt_e), rest_e))
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_e pa_ep sa_ep ∗
      EpScratch (block := block) ab curEp) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      (if isSend then 82 else 78)
      [.int .w64 (keyVal &&& 7#64), .int .w64 sretPtr, .int .w64 (ab 1 + 8#64),
       .int .w64 0x8000000000000006#64, .int .w64 (ab 0 + 0x160#64), .int .w64 vecNoneNicheWord,
       .int .w64 (ab 0 + 0x1e0#64), .int .w64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
       .int .w64 nicheMinus2Word, .int .w64 1#64, .v128 v8',
       .int .w64 limit_ch, .int .w64 (ab 0 + 0x2c0#64)] := by
  dsimp only [EpScratch]
  ipm enter as [hlive, [hep, hu330, hu428, hu458]]
  ipm have [pure hbp, hsend, hrecv] consuming hep by chainEpoch_open block (ab 0) curEp
  rcases curEp with ⟨sendOpt, recvOpt⟩
  cases isSend with
  | false =>
    dsimp only [↓reduceIte, Bool.false_eq_true] at hdk ⊢
    cases recvOpt with
    | none =>
      ipm have exists tail, [pure htp, h0, h8] consuming hrecv by optEd_none_open block (ab 0) 0x2f8
      rcases htp with ⟨hb56, htail⟩
      v5_ipm_do prog_steps_block
      v5_branch hne
      · exfalso; revert hne; decide
      · v5_ipm_do (prog_enter; prog_pure_n 12)
        ipm goal apply by wpOps_progStore_bupd
        ipm update [hu0, [hu8, [hu10, [hu20, [hu28, [hu30, hpad]]]]]] consuming [h0, h8] by
          optEd_none_prep_bupd_at (ab 0) 0x2f8 htail
        ipm update intro
        have hdef := epochDirectionFlex_default_of_writes (mode == .canon) block (ab 0 + 0x2f8#64) (pad := tail.drop 44) hb56 (by simp [htail])
        have h10_eq : (ab 0 + 0x2c0#64) + 0x48#64 = ab 0 + 0x308#64 := by bv_omega
        ipm have hu10 consuming hu10 by Entails.of_eq (congrArg (fun a => ptsToUninit a 16)
          (show ab 0 + BitVec.ofNat 64 (0x2f8 + 0x10) = (ab 0 + 0x2c0#64) + 0x48#64 by bv_omega))
        v5_ipm_do prog_steps_block
        ipm goal apply by wp_ds_80 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch
          epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le sendOpt none default cur_ep rest_e wt_e
          keyVal pa_ep sa_ep v8' rfl hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk hloop_eq hbud
        ipm frame
        ipm goal apply by hdef
        rw [show (ab 0 + 0x2f8#64) + 8#64 = ab 0 + 0x300#64 by bv_omega,
            show (ab 0 + 0x2f8#64) + 0x10#64 = ab 0 + 0x308#64 by bv_omega,
            show (ab 0 + 0x2f8#64) + 0x20#64 = ab 0 + 0x318#64 by bv_omega,
            show (ab 0 + 0x2f8#64) + 0x28#64 = ab 0 + 0x320#64 by bv_omega,
            show (ab 0 + 0x2f8#64) + 0x30#64 = ab 0 + 0x328#64 by bv_omega,
            show (ab 0 + 0x2f8#64) + 0x34#64 = ab 0 + 0x32c#64 by bv_omega]
        dsimp only [Val.encodeLE]
        rw [leBytes128_zero_eq, ← h10_eq]; ipm frame!
    | some rpb =>
      have hlin : mode = .linear := by cases hm : mode with | linear => rfl | canon => subst hm; have ⟨_, _, hcan⟩ := epLoopBudgetU_ed_step (isSend := false) rfl hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk hbud; cases (hcan rfl).1
      subst hlin
      ipm have hrecv_ed consuming hrecv by optEd_some_open block (ab 0 + 0x2f8#64) rpb
      ipm have exists cap, exists R_ed, [pure hcap63, h0, hR, pure hback] consuming hrecv_ed by
        epochDirection_expose_cap block (ab 0 + 0x2f8#64) rpb
      v5_ipm_do prog_steps_block
      v5_branch hne
      · ipm have hrecv' consuming [h0, hR] by hback
        ipm goal apply by wp_ds_80 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch
          epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le sendOpt (some rpb) rpb cur_ep rest_e wt_e
          keyVal pa_ep sa_ep v8' rfl hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk hloop_eq hbud
        simp only [show (BudgetMode.linear == BudgetMode.canon) = false from rfl, epochDirFlexOwn_false]
        ipm frame!
      · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hne)
  | true =>
    dsimp only [↓reduceIte] at hdk ⊢
    cases sendOpt with
    | none =>
      ipm have exists tail, [pure htp, h0, h8] consuming hsend by optEd_none_open block (ab 0) 0x2c0
      rcases htp with ⟨hb56, htail⟩
      v5_ipm_do prog_steps_block
      v5_branch hne
      · exfalso; revert hne; decide
      · v5_ipm_do (prog_enter; prog_pure_n 12)
        ipm goal apply by wpOps_progStore_bupd
        ipm update [hu0, [hu8, [hu10, [hu20, [hu28, [hu30, hpad]]]]]] consuming [h0, h8] by
          optEd_none_prep_bupd_at (ab 0) 0x2c0 htail
        ipm update intro
        have hdef := epochDirectionFlex_default_of_writes (mode == .canon) block (ab 0 + 0x2c0#64) (pad := tail.drop 44) hb56 (by simp [htail])
        have h10_eq : (ab 0 + 0x2c0#64) + 0x10#64 = ab 0 + 0x2d0#64 := by bv_omega
        ipm have hu10 consuming hu10 by Entails.of_eq (congrArg (fun a => ptsToUninit a 16)
          (show ab 0 + BitVec.ofNat 64 (0x2c0 + 0x10) = (ab 0 + 0x2c0#64) + 0x10#64 by bv_omega))
        v5_ipm_do prog_steps_block
        ipm goal apply by wp_ds_84 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch
          epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le none recvOpt default cur_ep rest_e wt_e
          keyVal pa_ep sa_ep v8' rfl hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk hloop_eq hbud
        ipm frame
        ipm goal apply by hdef
        rw [show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by bv_omega,
            show (ab 0 + 0x2c0#64) + 0x20#64 = ab 0 + 0x2e0#64 by bv_omega,
            show (ab 0 + 0x2c0#64) + 0x28#64 = ab 0 + 0x2e8#64 by bv_omega,
            show (ab 0 + 0x2c0#64) + 0x30#64 = ab 0 + 0x2f0#64 by bv_omega,
            show (ab 0 + 0x2c0#64) + 0x34#64 = ab 0 + 0x2f4#64 by bv_omega]
        dsimp only [Val.encodeLE]
        rw [leBytes128_zero_eq]; ipm frame!
    | some spb =>
      have hlin : mode = .linear := by cases hm : mode with | linear => rfl | canon => subst hm; have ⟨_, _, hcan⟩ := epLoopBudgetU_ed_step (isSend := true) rfl hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk hbud; cases (hcan rfl).1
      subst hlin
      ipm have hsend_ed consuming hsend by optEd_some_open block (ab 0 + 0x2c0#64) spb
      ipm have exists cap, exists R_ed, [pure hcap63, h0, hR, pure hback] consuming hsend_ed by
        epochDirection_expose_cap block (ab 0 + 0x2c0#64) spb
      v5_ipm_do prog_steps_block
      v5_branch hne
      · ipm have hsend' consuming [h0, hR] by hback
        ipm goal apply by wp_ds_84 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch
          epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le (some spb) recvOpt spb cur_ep rest_e wt_e
          keyVal pa_ep sa_ep v8' rfl hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk hloop_eq hbud
        simp only [show (BudgetMode.linear == BudgetMode.canon) = false from rfl, epochDirFlexOwn_false]
        ipm frame!
      · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hne)

/-- `B73..B77`: validate decoded `ChainEpoch` key and dispatch to `send` (`B82`), `recv` (`B78`), or `skipField` (`B70`). -/
private theorem wp_ds_73
    (curEp : ChainEpochPB) (cur_ep rest_e : List (BitVec 8)) (keyVal : BitVec 64)
    (pa_ep sa_ep : Nat) (v8' : BitVec 128)
    (hfuel : rest_e.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hdv_k : decodeVarint cur_ep = .ok (keyVal, rest_e)) (hlt_dv : rest_e.length < cur_ep.length)
    (hv8' : v8'.truncate 64 = 1#64)
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_e pa_ep sa_ep ∗
      EpScratch (block := block) ab curEp) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      73 [.int .w64 sretPtr, .int .w64 (ab 1 + 8#64), .int .w64 0x8000000000000006#64,
          .int .w64 (ab 0 + 0x160#64), .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1e0#64),
          .int .w64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
          .int .w64 nicheMinus2Word, .int .w64 1#64, .v128 v8',
          .int .w64 limit_ch, .int .w64 keyVal, .int .w64 (ab 0 + 0x2c0#64)] := by
  have hab0 := hab.1
  have h1312 := dsAllocaOk_1312 hab
  have h430_eq : (ab 1 + 8#64) + 0xffffffffffffff10#64 = ab 0 + 0x430#64 := by rw [← h1312]; bv_omega
  have hlin_err_bud : mode = .linear →
      3 * prostErrStepPhys ≤ pa_ep ∧ 3 * prostErrStepSlots ≤ sa_ep ∧
      physAvail - deps.physNeedU bs ≤ pa_ep - 3 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ep - 3 * prostErrStepSlots := by
    intro hm; subst hm; rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
    have := ep_linear_slack_k (C := deps.codec.stepPhys) (G := deps.growEpochPhys)
      (E := deps.codec.errPhys) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by omega) hphys_in hpa_ep
    have := ep_linear_slack_k (C := deps.codec.stepSlots) (G := deps.growEpochSlots)
      (E := deps.codec.errSlots) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by omega) hslots_in hsa_ep
    have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU,
      SpqrDecodeStateDepsU.topStepPhys, SpqrDecodeStateDepsU.topStepSlots]
    exact ⟨by omega, by omega, by omega, by omega⟩
  dsimp only [ChLivePre, EpScratch]
  ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], [hep, hu330, hu428, hu458]]
  v5_ipm_do prog_steps_block
  v5_branch hhi
  · have hdk_err := decodeKey_err_of_hi32 hdv_k (by simpa using hhi)
    have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
    subst hlin; have ⟨hp3, hs3, hpa_rem, hsa_rem⟩ := hlin_err_bud rfl
    obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
    ipm have [hu428_8, [hu430_8, hu438_32]] consuming hu428 by
      Entails.of_eq ((uninit_428_err48 (ab 0)).trans (congrArg (ptsToUninit (ab 0 + 0x428#64) 8 ∗ ·)
        ((u_split (ab 0) 0x430 8 32 40).trans (congrArg (fun a => ptsToUninit a 8 ∗ _) h430_eq.symm))))
    v5_ipm_do prog_steps_block
    ipm goal apply by dsWp_151_bupd deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _
    ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs rest_e
    ipm update intro
    ipm have hvec consuming [hdata, hvs] by hreclose_vec
    ipm have hpq consuming [hvn, hch, hin] by
      pq_reclose_chain_flex false fr block (ab 0) curM curCh (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
    ipm goal apply by wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab { curM with chain := some curCh } curEp 4 (leBytes64 keyVal) pa_ep sa_ep rfl (herr_to_dec em hem) hab hsret_b (by decide) (by rw [length_leBytes64]; decide) hp3 hs3 hpa_rem hsa_rem
    dsimp only [ChErrPre, Val.encodeLE]
    rw [length_leBytes64, show (ab 0 + 0x430#64) + BitVec.ofNat 64 8 = ab 0 + 0x438#64 by bv_omega, ← h430_eq]
    ipm frame!
  · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi
    v5_ipm_do prog_steps_block
    v5_branch hwt6
    · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (BitVec.ule_iff_le.mp hwt6))
      have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
      subst hlin; have ⟨hp3, hs3, hpa_rem, hsa_rem⟩ := hlin_err_bud rfl
      obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
      ipm have [hu428_8, [hu430_8, hu438_32]] consuming hu428 by
        Entails.of_eq ((uninit_428_err48 (ab 0)).trans
          (congrArg (ptsToUninit (ab 0 + 0x428#64) 8 ∗ ·)
            ((u_split (ab 0) 0x430 8 32 40).trans (congrArg (fun a => ptsToUninit a 8 ∗ _) h430_eq.symm))))
      v5_ipm_do prog_steps_block
      ipm goal apply by dsWp_151_bupd deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _
      ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs rest_e
      ipm update intro
      ipm have hvec consuming [hdata, hvs] by hreclose_vec
      ipm have hpq consuming [hvn, hch, hin] by
        pq_reclose_chain_flex false fr block (ab 0) curM curCh (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
      ipm goal apply by wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab { curM with chain := some curCh } curEp 3 (leBytes64 (keyVal &&& 7#64)) pa_ep sa_ep rfl (herr_to_dec em hem) hab hsret_b (by decide) (by rw [length_leBytes64]; decide) hp3 hs3 hpa_rem hsa_rem
      dsimp only [ChErrPre, Val.encodeLE]
      rw [length_leBytes64, show (ab 0 + 0x430#64) + BitVec.ofNat 64 8 = ab 0 + 0x438#64 by bv_omega, ← h430_eq]
      ipm frame!
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (fun h => hwt6 (BitVec.ule_iff_le.mpr h))
      v5_ipm_do prog_steps_block
      v5_branch htag0
      · have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)
        have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
        subst hlin; have ⟨hp3, hs3, hpa_rem, hsa_rem⟩ := hlin_err_bud rfl
        obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
        ipm have [hu428_8, hu430_40] consuming hu428 by Entails.of_eq (uninit_428_err48 (ab 0))
        v5_ipm_do prog_steps_block
        ipm goal apply by dsWp_151_bupd deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _
        ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs rest_e
        ipm update intro
        ipm have hvec consuming [hdata, hvs] by hreclose_vec
        ipm have hpq consuming [hvn, hch, hin] by
          pq_reclose_chain_flex false fr block (ab 0) curM curCh (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
        ipm goal apply by wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab { curM with chain := some curCh } curEp 5 [] pa_ep sa_ep rfl (herr_to_dec em hem) hab hsret_b (by decide) (by decide) hp3 hs3 hpa_rem hsa_rem
        dsimp only [ChErrPre]; simp only [AtomSep.ptsTo_nil, List.length_nil, BitVec.add_zero, Nat.sub_zero]; ipm frame!
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by simpa using htag0
        obtain ⟨wt_e, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        let tag : BitVec 32 := (keyVal.truncate 32) >>> 3
        have htag_tr : (BitVec.zeroExtend 64 tag).truncate 32 = tag := by bv_omega
        v5_ipm_do prog_steps_block
        v5_branch ht1
        · have ht1_eq : tag = 1#32 := by simpa [tag] using ht1
          have hdk1 : decodeKey cur_ep = .ok ((1#32, wt_e), rest_e) := by rwa [← ht1_eq]
          ipm goal apply by wp_ds_ed_init deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
            hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep
            limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le true curEp cur_ep rest_e wt_e
            keyVal pa_ep sa_ep v8' hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk1 hloop_eq hbud
          dsimp only [ChLivePre, EpScratch]; ipm frame!
        · have ht1_ne : tag ≠ 1#32 := by simpa [tag] using ht1
          v5_ipm_do prog_steps_block
          v5_branch ht2
          · have ht2_ne : tag ≠ 2#32 := by simpa [tag] using ht2
            ipm goal apply by wp_ds_70 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep
              limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le curEp cur_ep rest_e tag wt_e
              keyVal pa_ep sa_ep v8' hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk ht1_ne ht2_ne hloop_eq hbud
            dsimp only [ChLivePre, EpScratch]; ipm frame!
          · have ht2_eq : tag = 2#32 := by simpa [tag] using ht2
            have hdk2 : decodeKey cur_ep = .ok ((2#32, wt_e), rest_e) := by rwa [← ht2_eq]
            ipm goal apply by wp_ds_ed_init deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep
              limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le false curEp cur_ep rest_e wt_e
              keyVal pa_ep sa_ep v8' hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk2 hloop_eq hbud
            dsimp only [ChLivePre, EpScratch]; ipm frame!

end EpInner

/-- `B71`: inductive `ChainEpochPB::merge` loop (`B71 -> B72 -> B73` / `B88 -> B42` or `B89 -> B209`). -/
private theorem wp_ds_71 (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB)
    (rest_f rest_ep0 : List (BitVec 8)) (len_ep limit_ch : BitVec 64)
    (herr_to_dec : ∀ e, mergeMessage ChainEpochPB.mergeField .lengthDelimited default rest_f 99 = .error e →
      spqrDecodeState bs = .error .stateDecode)
    (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
    (hr0_drop : rest_ep0 = bs.drop (bs.length - rest_ep0.length))
    (hdv0 : decodeVarint rest_f = .ok (len_ep, rest_ep0)) (hlen_le : len_ep.toNat ≤ rest_ep0.length)
    (hmax_cap : curCh.links.length ≤ deps.maxEpochCap)
    (hok30 : ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      curM epBaseP epBaseS fr curCh rest_f limit_ch) :
    ∀ epFuel : Nat,
      EpB71Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
        curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch epFuel := by
  intro epFuel
  induction epFuel using Nat.strongRecOn with
  | ind epFuel ih_strong =>
    intro curEp cur_ep pa_ep sa_ep v8' hfuel hcur_le hv8' hloop_eq hbud
    have hab0 := hab.1
    have hstk := deps.calleeStackU_bounds
    have hmax_lt := deps.codec.h_maxWireLen_lt
    have hcur_max : cur_ep.length ≤ deps.codec.maxWireLen := by omega
    dsimp only [ChLivePre]
    ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hsc]
    ipm have exists R_cur, [pure hcur_drop, h158, hRcur, pure hcur_back] consuming hcur by
      subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs cur_ep
    have ha158 : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by bv_omega
    ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur_ep.length))) ha158)
    v5_ipm_do prog_steps_block
    v5_branch hls
    · have hle_lim : cur_ep.length ≤ rest_ep0.length - len_ep.toNat := by
        have h : (BitVec.ofNat 64 cur_ep.length ≤ BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)) :=
          BitVec.ule_iff_le.mp hls
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; exact h
      v5_ipm_do prog_steps_block
      v5_branch heq
      · have heq_lim : cur_ep.length = rest_ep0.length - len_ep.toNat :=
          (ofNat_eq_iff (by omega) (by omega)).mp (by simpa using heq)
        have hcur_eq_drop : cur_ep = rest_ep0.drop len_ep.toNat :=
          sub_cursor_eq_drop hcur_drop hr0_drop (by omega) hlen_le heq_lim
        have hmm := mergeMessage_ok_of_exit protoPrefixStep_chainEpochPB_mergeField
          hdv0 hlen_le heq_lim hloop_eq
        have hmf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
            .ok ({ curCh with links := curCh.links ++ [curEp] }, rest_ep0.drop len_ep.toNat) := by
          simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeRepeatedMessage,
            hmm, Bind.bind, Except.bind]
        have ⟨hlin_bud, hcan_bud⟩ := epLoopBudgetU_exit hrf_lt_bs hr0_lt hlen_le heq_lim hbud
        ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur_ep.length))) ha158.symm)
        ipm have hcur' consuming [h158, hRcur] by hcur_back
        rw [hcur_eq_drop]
        ipm goal apply by wp_ds_42 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          curM epBaseP epBaseS fr curCh curEp rest_f (rest_ep0.drop len_ep.toNat) limit_ch
          pa_ep sa_ep v8' hab hv8' hmf (by rw [List.length_drop]; omega) hmax_cap
          hlin_bud hcan_bud hok30
        dsimp only [ChLivePre]; ipm frame!
      · have hne_lim : cur_ep.length ≠ rest_ep0.length - len_ep.toNat := fun h => by rw [h] at heq; simp at heq
        have hlin : mode = .linear := epLoopBudgetU_lin_of_eof hle_lim hne_lim hbud
        subst hlin; rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
        have := ep_linear_slack_k (C := deps.codec.stepPhys) (G := deps.growEpochPhys)
          (E := deps.codec.errPhys) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by omega) hphys_in hpa_ep
        have := ep_linear_slack_k (C := deps.codec.stepSlots) (G := deps.growEpochSlots)
          (E := deps.codec.errSlots) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by omega) hslots_in hsa_ep
        have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
        obtain ⟨em, hem⟩ := mergeMessage_err_of_eof protoPrefixStep_chainEpochPB_mergeField
          hdv0 hlen_le hle_lim hne_lim hloop_eq
        v5_ipm_do prog_steps_block
        v5_ipm_do prog_steps_block
        ipm goal apply by dsWp_151_bupd deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _
        ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur_ep.length))) ha158.symm)
        ipm have hcur' consuming [h158, hRcur] by hcur_back
        ipm update [hu160, ha1] consuming [hu150, hcur'] by forget_sub_cursor ab dataPtr bs cur_ep
        ipm update intro
        ipm have hvec consuming [hdata, hvs] by hreclose_vec
        ipm have hpq consuming [hvn, hch, hin] by
          pq_reclose_chain_flex false fr block (ab 0) curM curCh
            (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
        ipm have [hep, hu330, hu428, hu458] consuming hsc by Entails.rfl
        ipm have [hu428_8, hu430_40] consuming hu428 by Entails.of_eq (uninit_428_err48 (ab 0))
        ipm goal apply by wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          { curM with chain := some curCh } curEp 8 [] pa_ep sa_ep rfl (herr_to_dec em hem)
          hab hsret_b (by decide) (by decide) (by omega) (by omega)
          (by dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys]; omega)
          (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots]; omega)
        dsimp only [ChErrPre]
        simp only [AtomSep.ptsTo_nil, List.length_nil, BitVec.add_zero, Nat.sub_zero]; ipm frame!
    · have hgt : rest_ep0.length - len_ep.toNat < cur_ep.length := by
        have h : ¬ (BitVec.ofNat 64 cur_ep.length ≤ BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)) :=
          fun hle => hls (BitVec.ule_iff_le.mpr hle)
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur_ep.length))) ha158.symm)
      ipm have hcur' consuming [h158, hRcur] by hcur_back
      have ⟨hdv_p, hdv_s, hdv_ok⟩ := epLoopBudgetU_has_varint hrf_lt_bs hr0_lt hcur_le hgt hbud
      have hdv := ds_call_decodeVarint (mcs := deps.calleeStackU) (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur_ep
        pa_ep sa_ep deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack hstk.2.2.1
        (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur_ep
          pa_ep sa_ep hcur_max hdv_ok)
      v5_ipm_do prog_steps_block
      ipm exit
      prog_ext_call hdv with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
          OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
          ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) curCh ∗
          OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
          ptsToUninit sretPtr 0x160 ∗ EpScratch (block := block) ab curEp)
      · ipm enter as [_, [[[[[[[[[hcur', hsc], hh], hsret], hin], hch], hvn], hvs], hdata], hu150]]
        ipm goal split left [hcur', hdata, hh]
        · dsimp only [mkV4GprSpec, matchGprList]
          ipm goal split; · exact ⟨by bv_omega, hdv_p, hdv_s⟩
          · ipm frame!
        · ipm frame!
      · intro rets; rcases rets with _ | ⟨v0, rest0⟩
        · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        · cases v0 with
          | int w0 ret0 =>
            cases w0 with
            | w64 =>
              rcases rest0 with _ | ⟨v1, rest1⟩
              · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
              · cases v1 with
                | int w1 ret1 =>
                  cases w1 with
                  | w64 =>
                    rcases rest1 with _ | ⟨_, _⟩
                    · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
                      rcases hdv_k : decodeVarint cur_ep with edv | ⟨keyVal, rest_e⟩
                      · dsimp only
                        ipm enter as [[exists pa', exists sa', [pure hpe, h1_p, hu150_16, hdata', herr, hh']],
                          [hu150, hvs, hvn, hch, hin, hsret, hsc]]
                        rcases hpe with ⟨hret0_1, hpa', hsa'⟩
                        have hdk_none : (decodeKey cur_ep).toOption = none := by
                          unfold decodeKey; simp [hdv_k, Bind.bind, Except.bind, Except.toOption]
                        have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_none hbud
                        subst hlin; rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
                        have := ep_linear_slack_k (C := deps.codec.stepPhys) (G := deps.growEpochPhys)
                          (E := deps.codec.errPhys) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by omega) hphys_in hpa_ep
                        have := ep_linear_slack_k (C := deps.codec.stepSlots) (G := deps.growEpochSlots)
                          (E := deps.codec.errSlots) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by omega) hslots_in hsa_ep
                        have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
                        obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField
                          hdv0 hlen_le hgt hdk_none hloop_eq
                        v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                        v5_ipm_do prog_steps_block
                        v5_branch hbit
                        · ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 152 _
                            ⟨_, _, _, _, _, _, _, rfl⟩
                          ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                          ipm update intro
                          have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                              ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                          ipm have hvec consuming [hdata', hvs] by hreclose_vec
                          ipm have hpq consuming [hvn, hch, hin] by
                            pq_reclose_chain_flex false fr block (ab 0) curM curCh
                              (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                          ipm goal apply by wp_ds_152 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                            { curM with chain := some curCh } curEp ret1 0 pa' sa' rfl (by decide)
                            (herr_to_dec em hem) hab hsret_b (by omega) (by omega)
                            (by dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys]; omega)
                            (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots]; omega)
                          dsimp only [ChErrPre]; rw [← hu160_m]; ipm frame!
                        · exfalso; simp [hret0_1] at hbit
                      · dsimp only
                        ipm enter as [[pure hpok, hcur'', hdata', hh'], [hu150, hvs, hvn, hch, hin, hsret, hsc]]
                        rcases hpok with ⟨hret0_0, hret1_kv⟩
                        have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
                        v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                        v5_ipm_do prog_steps_block
                        v5_branch hbit
                        · exfalso; simp [hret0_0] at hbit
                        · subst hret1_kv
                          have ih' := ih_strong (cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1) (by omega)
                          ipm goal apply by wp_ds_73 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                            hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch
                            (cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1) ih' herr_to_dec
                            hrf_lt_bs hr0_lt hdv0 hlen_le curEp cur_ep rest_e ret1 pa_ep sa_ep v8_new
                            (by omega) hcur_le hgt hdv_k hlt_dv (hv8_eq.trans hv8') hloop_eq hbud
                          dsimp only [ChLivePre]; ipm frame!
                    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                  | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
            | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-- `B39..B41`, `B68..B69`: Tag 3 (`Chain.links`) entry -> `wp_ds_71` (or `B197` / `B152` / `B207`). -/
public theorem wp_ds_39 (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB)
    (rest_f : List (BitVec 8)) (wt_f : WireType) (keyVal limit_ch : BitVec 64)
    (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hrf_lt_bs : rest_f.length < bs.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hmax_cap : curCh.links.length ≤ deps.maxEpochCap)
    (hbud : LinksEntryBudgetU deps bs physAvail slotsAvail epBaseP epBaseS curCh wt_f rest_f pa_ch sa_ch)
    (herr_to_dec : ∀ e, mergeMessage ChainEpochPB.mergeField wt_f default rest_f 99 = .error e →
      spqrDecodeState bs = .error .stateDecode)
    (hok30 : wt_f = .lengthDelimited → ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      curM epBaseP epBaseS fr curCh rest_f limit_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      39 (.int .w64 (keyVal &&& 7#64) :: dsEpBaseArgs ab sretPtr v8' limit_ch) := by
  have hab0 := hab.1
  have hstk := deps.calleeStackU_bounds
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  have hlin_err : mode = .linear →
      3 * prostErrStepPhys ≤ pa_ch ∧ 3 * prostErrStepSlots ≤ sa_ch ∧
      deps.codec.varintPhys + 2 * prostErrStepPhys ≤ pa_ch ∧
      deps.codec.varintSlots + 2 * prostErrStepSlots ≤ sa_ch ∧
      physAvail - deps.physNeedU bs ≤ pa_ch - 3 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ch - 3 * prostErrStepSlots ∧
      physAvail - deps.physNeedU bs ≤ pa_ch - deps.codec.varintPhys - 2 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ch - deps.codec.varintSlots - 2 * prostErrStepSlots := by
    intro hm; subst hm; rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
    have := top_linear_slack (sLen := rest_f.length + 1) (by omega) hp_in hpa
    have := top_linear_slack (sLen := rest_f.length + 1) (by omega) hs_in hsa
    have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
    have := deps.codec.stepPhys_bounds; have := deps.codec.stepSlots_bounds
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU,
      SpqrDecodeStateDepsU.topStepPhys, SpqrDecodeStateDepsU.topStepSlots] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  dsimp only [ChLivePre]
  ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hu2c0]
  v5_ipm_do prog_steps_block
  v5_branch hne2
  · have hwt_ne : wt_f ≠ .lengthDelimited := by
      intro h; subst h
      have htr : (keyVal &&& 7#64).truncate 8 = 2#8 := by simpa [WireType.toU32] using hwt_tr8.symm
      have heq2 : (keyVal &&& 7#64) = 2#64 := (and7_eq2_iff_truncate8 keyVal).mpr htr
      rw [heq2] at hne2; simp at hne2
    have hlin : mode = .linear := linksEntryBudgetU_lin_of_wt hwt_ne hbud
    subst hlin; have ⟨hp3, hs3, _, _, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
    have hdec := herr_to_dec (.unexpectedWireType .lengthDelimited wt_f)
      (mergeMessage_err_of_wt ChainEpochPB.mergeField default rest_f 99 hwt_ne)
    ipm goal apply by dsWp_197_bupd deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _
    ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs rest_f
    ipm update intro
    ipm have hvec consuming [hdata, hvs] by hreclose_vec
    ipm have hpq consuming [hvn, hch, hin] by
      pq_reclose_chain_flex false fr block (ab 0) curM curCh
        (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
    ipm goal apply by wp_ds_197 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      { curM with chain := some curCh } (keyVal &&& 7#64) pa_ch sa_ch rfl hdec hab hsret_b
      hp3 hs3 hpa_rem hsa_rem
    dsimp only [ChErrPre]; ipm frame!
  · have heq2 : (keyVal &&& 7#64) = 2#64 := by simpa using hne2
    have hwt_ld : wt_f = .lengthDelimited := by
      have htr : wt_f.toU32.truncate 8 = 2#8 := hwt_tr8.trans ((and7_eq2_iff_truncate8 keyVal).mp heq2)
      cases wt_f <;> first | rfl | (exfalso; revert htr; decide)
    subst hwt_ld
    have ⟨hdv_p, hdv_s, hdv_ok⟩ := linksEntryBudgetU_has_dv hrf_lt_bs hbud
    ipm have [[hu2c0_8, [hu2c8_48, [hu2f8_8, hu300_48]]], [hu330, [hu428, hu458]]] consuming hu2c0 by
      Entails.of_eq (show ptsToUninit (ab 0 + 0x2c0#64) 0x250 =
          ((ptsToUninit (ab 0 + 0x2c0#64) 8 ∗ ptsToUninit (ab 0 + 0x2c8#64) 48 ∗
            ptsToUninit (ab 0 + 0x2f8#64) 8 ∗ ptsToUninit (ab 0 + 0x300#64) 48) ∗
           ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
           ptsToUninit (ab 0 + 0x458#64) 0xb8) by
        rw [uninit_2c0_split4 (ab 0),
            u_split (ab 0) 0x2c0 8 0x68 0x70, u_split (ab 0) 0x2c8 48 0x38 0x68,
            u_split (ab 0) 0x2f8 8 48 0x38])
    have hdv := ds_call_decodeVarint (mcs := deps.calleeStackU) (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f
      pa_ch sa_ch deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack hstk.2.2.1
      (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f
        pa_ch sa_ch hrf_max hdv_ok)
    v5_ipm_do prog_steps_block
    ipm exit
    refine Entails.trans ?_ (wpOps_progCall_materialize_uninit (ab 0 + 0x2c8#64) 48
      (ptsToUninit (ab 0 + 0x300#64) 48 ∗
       ptsTo (ab 0 + 0x2c0#64) .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
       ptsTo (ab 0 + 0x2f8#64) .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
       ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_f ∗
       ptsTo dataPtr dq bs ∗ VecShell ∗
       OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
       ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) curCh ∗
       OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
       ptsToUninit sretPtr 0x160 ∗ heap pa_ch sa_ch ∗
       ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
       ptsToUninit (ab 0 + 0x458#64) 0xb8)
      fun t1 ht1 =>
      Entails.trans ?_ (wpOps_progCall_materialize_uninit (ab 0 + 0x300#64) 48
        (ptsTo (ab 0 + 0x2c8#64) .full t1 ∗
         ptsTo (ab 0 + 0x2c0#64) .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
         ptsTo (ab 0 + 0x2f8#64) .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
         ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_f ∗
         ptsTo dataPtr dq bs ∗ VecShell ∗
         OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
         ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) curCh ∗
         OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
         ptsToUninit sretPtr 0x160 ∗ heap pa_ch sa_ch ∗
         ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
         ptsToUninit (ab 0 + 0x458#64) 0xb8)
        fun t2 ht2 => ?_))
    · ipm enter as [_, [[[[[[[[[[[[[[[h0, h1], h2], h3], h4], h5], h6], h7], h8], h9], h10], h11], h12], h13], h14], h15]]
      ipm frame!
    · sep_perm
    · have hmk_ep0 :
          (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 vecNoneNicheWord) ∗
           ptsTo (ab 0 + 0x2c8#64) .full t1 ∗
           ptsTo (ab 0 + 0x2f8#64) .full (leBytes64 vecNoneNicheWord) ∗
           ptsTo (ab 0 + 0x300#64) .full t2) ⊢
          ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full default := by
        have hdef_ep : (default : ChainEpochPB) = ⟨none, none⟩ := rfl
        rw [hdef_ep]
        dsimp only [ChainEpochPBOwn, OptEpochDirectionPBOwn, ptsToU64]
        rw [show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by bv_omega,
            show (ab 0 + 0x2c0#64) + 0x38#64 = ab 0 + 0x2f8#64 by bv_omega,
            show (ab 0 + 0x2f8#64) + 8#64 = ab 0 + 0x300#64 by bv_omega]
        ipm enter as [h0, h1, h2, h3]
        ipm goal split; · exact add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 0x70) (by omega)
        · ipm goal split left [h0, h1]
          · ipm goal exists t1; ipm goal split; · exact ⟨add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 0x38) (by omega), ht1⟩
            · ipm frame!
          · ipm goal exists t2; ipm goal split; · exact ⟨add_bnd_v5 (p := ab 0) (off := 0x2f8) (sz := 0x38) (by omega), ht2⟩
            · ipm frame!
      prog_ext_call hdv with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
          OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
          ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) curCh ∗
          OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
          ptsToUninit sretPtr 0x160 ∗ ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full default ∗
          ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
          ptsToUninit (ab 0 + 0x458#64) 0xb8)
      · dsimp only [mkV4GprSpec, matchGprList, Val.encodeLE]
        ipm enter as [h300, h2c8, h2c0, h2f8, hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh, hu330, hu428, hu458]
        ipm have hep0 consuming [h2c0, h2c8, h2f8, h300] by hmk_ep0
        ipm goal split left [hcur, hdata, hh]
        · ipm goal split; · exact ⟨by bv_omega, hdv_p, hdv_s⟩
          · ipm frame!
        · ipm frame!
      · intro rets; rcases rets with _ | ⟨v0, rest0⟩
        · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        · cases v0 with
          | int w0 ret0 =>
            cases w0 with
            | w64 =>
              rcases rest0 with _ | ⟨v1, rest1⟩
              · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
              · cases v1 with
                | int w1 ret1 =>
                  cases w1 with
                  | w64 =>
                    rcases rest1 with _ | ⟨_, _⟩
                    · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
                      rcases hdv0 : decodeVarint rest_f with edv | ⟨len_ep, rest_ep0⟩
                      · dsimp only
                        ipm enter as [[exists pa', exists sa', [pure hpe, h1_p, hu150_16, hdata', herr, hh']],
                          [hu150, hvs, hvn, hch, hin, hsret, hep0, hu330, hu428, hu458]]
                        rcases hpe with ⟨hret0_1, hpa', hsa'⟩
                        ipm have [pure hne0, herr] consuming herr by err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)
                        have hlin : mode = .linear := linksEntryBudgetU_lin_of_dv_err hdv0 hbud
                        subst hlin; have ⟨_, _, hp_v2, hs_v2, _, _, hpa_v, hsa_v⟩ := hlin_err rfl
                        have hdec := herr_to_dec edv (mergeMessage_err_of_dv ChainEpochPB.mergeField default 98 hdv0)
                        v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                        v5_ipm_do prog_steps_block
                        v5_branch hbz
                        · exfalso; simp [hret0_1] at hbz
                        · v5_ipm_do prog_steps_block
                          v5_branch hnz
                          · ipm goal apply by dsWp_bupd_of_pure_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 152 _
                              ⟨_, _, _, _, _, _, _, rfl⟩
                            ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                            ipm update intro
                            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                                ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                            ipm have hvec consuming [hdata', hvs] by hreclose_vec
                            ipm have hpq consuming [hvn, hch, hin] by
                              pq_reclose_chain_flex false fr block (ab 0) curM curCh
                                (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                            ipm goal apply by wp_ds_152 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                              { curM with chain := some curCh } default ret1 0 pa' sa' rfl (by decide) hdec
                              hab hsret_b (by omega) (by omega) (by omega) (by omega)
                            dsimp only [ChErrPre, EpScratch]; rw [← hu160_m]; ipm frame!
                          · exfalso; exact hne0 (by simpa using hnz)
                      · dsimp only
                        ipm enter as [[pure hpok, hcur', hdata', hh'],
                          [hu150, hvs, hvn, hch, hin, hsret, hep0, hu330, hu428, hu458]]
                        rcases hpok with ⟨hret0_0, hret1_len⟩
                        have ⟨hr0_lt, _⟩ := decodeVarint_suffix hdv0
                        subst hret1_len
                        v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                        v5_ipm_do prog_steps_block
                        v5_branch hbz
                        · ipm have exists R_cur, [pure hr0_drop, h158, hRcur, pure hcur_back] consuming hcur' by
                            subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_ep0
                          have ha158 : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by bv_omega
                          ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 rest_ep0.length))) ha158)
                          v5_ipm_do prog_steps_block
                          v5_branch hcs
                          · have hlen_le : ret1.toNat ≤ rest_ep0.length := by
                              have h : ret1 ≤ BitVec.ofNat 64 rest_ep0.length := BitVec.ule_iff_le.mp hcs
                              rw [BitVec.le_def, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (show rest_ep0.length < 2 ^ 64 by omega)] at h; exact h
                            have hsub_eq : BitVec.ofNat 64 rest_ep0.length - ret1 =
                                BitVec.ofNat 64 (rest_ep0.length - ret1.toNat) := sub_len_bv (by omega) hlen_le
                            ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 rest_ep0.length))) ha158.symm)
                            ipm have hcur'' consuming [h158, hRcur] by hcur_back
                            v5_ipm_do (rw [hsub_eq])
                            ipm goal apply by wp_ds_71 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                              hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 ret1 limit_ch
                              herr_to_dec hrf_lt_bs hr0_lt hr0_drop hdv0 hlen_le hmax_cap (hok30 rfl)
                              (rest_ep0.length - (rest_ep0.length - ret1.toNat))
                              default rest_ep0 pa_ch sa_ch v8_new (Nat.le_refl _) (Nat.le_refl _)
                              (hv8_eq.trans hv8') rfl (linksEntryBudgetU_to_epLoop hdv0 hbud)
                            dsimp only [ChLivePre, EpScratch]; ipm frame!
                          · have hgt_len : rest_ep0.length < ret1.toNat := by
                              have h : ¬ (ret1 ≤ BitVec.ofNat 64 rest_ep0.length) :=
                                fun hle => hcs (BitVec.ule_iff_le.mpr hle)
                              rw [BitVec.le_def, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (show rest_ep0.length < 2 ^ 64 by omega)] at h; omega
                            have hlin : mode = .linear := linksEntryBudgetU_lin_of_underflow hdv0 hgt_len hbud
                            subst hlin; have ⟨hp3, hs3, _, _, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
                            have hdec := herr_to_dec .bufferUnderflow
                              (mergeMessage_err_of_underflow ChainEpochPB.mergeField default 98 hdv0 hgt_len)
                            v5_ipm_do prog_steps_block
                            v5_ipm_do prog_steps_block
                            ipm goal apply by dsWp_151_bupd deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _
                            ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 rest_ep0.length))) ha158.symm)
                            ipm have hcur'' consuming [h158, hRcur] by hcur_back
                            ipm update [hu160, ha1] consuming [hu150, hcur''] by forget_sub_cursor ab dataPtr bs rest_ep0
                            ipm update intro
                            ipm have hvec consuming [hdata', hvs] by hreclose_vec
                            ipm have hpq consuming [hvn, hch, hin] by
                              pq_reclose_chain_flex false fr block (ab 0) curM curCh
                                (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                            ipm have [hu428_8, hu430_40] consuming hu428 by Entails.of_eq (uninit_428_err48 (ab 0))
                            ipm goal apply by wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                              { curM with chain := some curCh } default 7 [] pa_ch sa_ch rfl hdec hab hsret_b
                              (by decide) (by decide) hp3 hs3 hpa_rem hsa_rem
                            dsimp only [ChErrPre]
                            simp only [AtomSep.ptsTo_nil, List.length_nil, BitVec.add_zero, Nat.sub_zero]; ipm frame!
                        · exfalso; simp [hret0_0] at hbz
                    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                  | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
            | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

end ChainEpochBlocks

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch
