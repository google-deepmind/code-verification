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
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import GeneratedLean.VDec.SpqrV5DecodeStateDecomp
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `spqr::decode_state` V5 Tag 3 (`V1State`) & Tag 1 (`VersionNegotiation`) (`ProtoDecodeStateVN`)

ProofLib V5 (`ProofLib.Arm64.V5` + `ipm` + `prog_steps_block`) proofs for:
- Tag 3 (`wp_ds_21`): `B21..B24, B27..B28, B121` (`PqRatchetState.mergeField curM 3#32 wt rest 100`)
- Tag 1 (`wp_ds_9`): `B9..B14, B91..B120, B125..B126, B137..B141, B147, B169..B176, B208`
  (`PqRatchetState.mergeField curM 1#32 wt rest 100`, inlined `VersionNegotiationPB::merge`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp emp_sepConj
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left bupd_mono bupd_intro
  ptsTo_append ptsTo_split_at ptsTo_uninit_of_full
  length_leBytes16 length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps wpTerm wpBlockStep wpBlockTerm)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx)
open ProofLib.Core.V5 (MidProg progArch)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB VersionNegotiationPB V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr RECURSION_LIMIT spqrDecodeState
  checkWireType decodeVarint decodeKey skipField mergeBytes mergeMessage mergeOptMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  decodeVarint_length_lt mergeLoopBin protoPrefixStep_versionNegotiationPB_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn VersionNegotiationPBOwn
  OptVersionNegotiationPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedCt1SampledPBOwn V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  ChainParamsPBOwn ProstSubCursorOwn prostSubCursorOwn_split prostSubCursorOwn_advance
  prostSubCursorOwn_rejoin_ptsTo prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  mergePhysNeed mergeSlotsNeed mergePhysNeed_le_linear
  mergeBytes_suffix skipField_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (LoopBudget)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (
  ofNat_le_iff ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6 w_lsr3_eq
  err_ptr_ne_zero cap_add_one_ne_zero
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (
  mergeInt32_ne mergeInt32_err mergeInt32_ok mergeOptMessage_err mergeOptMessage_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_v1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf (merge_chain_params_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk ptsToQ ptsTo_eq_ptsToQ)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeLoopCanon mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  msgCanon_entry_props loopBudgetU_init loopBudgetU_has_step_lin
  loopBudgetU_decode_varint_ok_or_lin loopU_exit_ok loopU_err_of_eof
  loopU_err_of_dk loopU_err_of_field loopU_step_not_canon loopU_step_canon_info
  loopU_ok_of_field MaybeZeroCapByteVecOwn maybeZeroCapByteVec_of_words
  maybeZeroCapByteVec_to_spqrByteVecOwn bytesCostP bytesCostS
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok
  sub_bytes_merge_u_ok sub_skip_field_u_ok sub_message_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  loopBudgetU_varint_le entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear
  chainParamsStepCanon vnStepCanon v1StateStepCanon pqRatchetStepCanon
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (
  sub_msg_need_le_u sub_msg_ok_loopU bytes_step_budget_u bytes_step_ok_loopU
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDepsU TopLoopBudgetU topLoopBudgetU_step_peel
  v1MaxVecLen pqMaxVecLen pqChainLinksLen
  spqrDecodeState_err_of_loopBin topLoopBin_step_ok topLoopBin_err_of_field
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (
  add_bnd_v5 ptsToUninit_split_len ptsTo_u64_to_uninit
  dsExt dsProg DsAllocaOk dsAllocaOk_1312 dsPost DsWp dsLoopArgs
  wpOps_progCall_bupd wpOps_progStore_bupd wpOps_progLoad_bupd
  wpOps_progCall_materialize_uninit
  ds_call_dropInner ds_call_errFrom ds_call_errPush ds_call_decodeVarint
  ds_call_skipField ds_call_bytesMerge ds_call_subMessageMerge ds_call_prostMessageMerge
  forget_sub_cursor DsB2Cont wp_ds_122 wp_ds_123 wp_ds_146 wp_ds_177
)
open GeneratedLean.VDec.SpqrV5DecodeStateDecomp (spqrDecodeState_l2)

/-! ## 1. Local V5 Stepping Helpers, Pure Ownership, Q128 Copy, & Budget Helpers -/

private theorem entails_ite_right {c : Prop} [Decidable c] {P Q1 Q2 : SepProp}
    (ht : c → P ⊢ Q1) (hf : ¬c → P ⊢ Q2) : P ⊢ (if c then Q1 else Q2) := by
  split_ifs with h
  · exact ht h
  · exact hf h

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

private theorem wpOps_pures_bupd {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    (pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId))
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (hK : ∀ env', (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest env' k) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest env' k) :
    (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (pures.map (fun x => .pure x.1 x.2) ++ rest) env k) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (pures.map (fun x => .pure x.1 x.2) ++ rest) env k := by
  induction pures generalizing env with
  | nil => exact hK env
  | cons hd tl ih => exact wpOps_progPure_bupd fun env' => ih (env := env')

private theorem dsWp_bupd_of_pures_store {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (bid : Nat) (args : List Val)
    (hBlk : ∃ ps, ∃ pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId), ∃ w av vv rest t,
      spqrDecodeState_l2.blocks[bid]? =
      some { params := ps, ops := pures.map (fun x => .pure x.1 x.2) ++ .store w av vv :: rest, term := t }) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  rcases hBlk with ⟨ps, pures, w, av, vv, rest, t, hEq⟩
  rw [hEq, A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  exact wpOps_pures_bupd pures fun _ => wpOps_progStore_bupd

private theorem dsWp_bupd_of_pures_load {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (bid : Nat) (args : List Val)
    (hBlk : ∃ ps, ∃ pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId), ∃ w av rest t,
      spqrDecodeState_l2.blocks[bid]? =
      some { params := ps, ops := pures.map (fun x => .pure x.1 x.2) ++ .load w av :: rest, term := t }) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  rcases hBlk with ⟨ps, pures, w, av, rest, t, hEq⟩
  rw [hEq, A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  exact wpOps_pures_bupd pures fun _ => wpOps_progLoad_bupd

private theorem dsWp_bupd_of_pures_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (bid : Nat) (args : List Val)
    (hBlk : ∃ ps, ∃ pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId), ∃ sym cc cargs rest t,
      spqrDecodeState_l2.blocks[bid]? =
      some { params := ps, ops := pures.map (fun x => .pure x.1 x.2) ++ .call sym cc cargs :: rest, term := t }) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  rcases hBlk with ⟨ps, pures, sym, cc, cargs, rest, t, hEq⟩
  rw [hEq, A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  exact wpOps_pures_bupd pures fun _ => wpOps_progCall_bupd

private theorem leBytes16_insert8_2 (w : BitVec 64) :
    leBytes16 (((BitVec.zeroExtend 16 (w.truncate 8)) &&& ~~~((255#16) <<< 8)) |||
      (((BitVec.zeroExtend 16 (2#8)) &&& 255#16) <<< 8)) =
      [w.truncate 8, 2#8] := by
  generalize w.truncate 8 = b
  revert b; decide

private theorem peek_u64_ne3 {ptr w0 : BitVec 64} {R P : SepProp}
    (hneq : w0 + 3#64 ≠ 0#64) (hre : (ptsToU64 ptr .full w0 ∗ R) ⊢ P) :
    (ptsToU64 ptr .full w0 ∗ R) ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜w + 3#64 ≠ 0#64 ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ P)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left ⟨hneq, hre⟩ Entails.rfl

private theorem cap_lt63_add3_ne0 {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 3#64 ≠ 0#64 := fun heq => by
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (3#64 : BitVec 64).toNat = 3 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem byteVec_peek_word0 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) {Tail P : SepProp}
    (hre : (SpqrByteVecOwn block ptr .full bs ∗ Tail) ⊢ P) :
    (SpqrByteVecOwn block ptr .full bs ∗ Tail) ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜w + 3#64 ≠ 0#64 ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ P)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  conv_lhs => unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
  rw [sepConj_assoc]
  refine peek_u64_ne3 (cap_lt63_add3_ne0 hp.2.2.1) (Entails.trans ?_ hre)
  rw [← sepConj_assoc]; apply sepConj_mono_left
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hp Entails.rfl

private theorem v1StatePBOwn_peek_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : V1State) :
    V1StatePBOwn block ptr .full v ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜w + 3#64 ≠ 0#64 ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ V1StatePBOwn block ptr .full v)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  rcases hin : v.innerState with _ | st
  · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
    refine peek_u64_ne3 (by decide) ?_
    ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split; · exact hp
    · ipm frame!
  · rcases st with ku | ks | hs | cr | escr | nhr | hr | cs | ercs | ca | c2s
    all_goals dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!
    · dsimp only [ChunkedCt1SampledPBOwn]; apply pure_sepConj_elim_left; intro hb_e0
      rcases huc : cs.uc with _ | u
      · dsimp only [OptUnchunkedCt1SentPBOwn]
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro tail
        simp only [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
        refine peek_u64_ne3 (by decide) ?_
        ipm enter as [ha, [hb, hc]]
        ipm goal split; · exact hb_e0
        · ipm goal exists tail; ipm goal split; · exact hp
          · ipm frame!
      · dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
        rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hb_80; rw [sepConj_assoc]
        refine byteVec_peek_word0 block ptr u.hdr ?_
        ipm enter as [ha, [hb, hc]]
        ipm goal split; · exact hb_e0
        · ipm goal split; · exact hb_80
          · ipm frame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; ipm enter as [ha, hb]; ipm goal exists tail; ipm goal split
      · exact hp
      · ipm frame!

private abbrev q128Pts14 (base : BitVec 64) (off : Nat) (qs : Fin 14 → BitVec 128) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (qs 0)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (qs 1)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes128 (qs 2)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 48)) .full (leBytes128 (qs 3)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 64)) .full (leBytes128 (qs 4)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 80)) .full (leBytes128 (qs 5)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 96)) .full (leBytes128 (qs 6)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 112)) .full (leBytes128 (qs 7)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 128)) .full (leBytes128 (qs 8)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 144)) .full (leBytes128 (qs 9)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 160)) .full (leBytes128 (qs 10)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 176)) .full (leBytes128 (qs 11)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 192)) .full (leBytes128 (qs 12)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 208)) .full (leBytes128 (qs 13))

private abbrev q128Pts14_p2 (ab1 : BitVec 64) (qs : Fin 14 → BitVec 128) : SepProp :=
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 240)) .full (leBytes128 (qs 0)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 224)) .full (leBytes128 (qs 1)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 208)) .full (leBytes128 (qs 2)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 192)) .full (leBytes128 (qs 3)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 176)) .full (leBytes128 (qs 4)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 160)) .full (leBytes128 (qs 5)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 144)) .full (leBytes128 (qs 6)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 128)) .full (leBytes128 (qs 7)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 112)) .full (leBytes128 (qs 8)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 96)) .full (leBytes128 (qs 9)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 80)) .full (leBytes128 (qs 10)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 64)) .full (leBytes128 (qs 11)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 48)) .full (leBytes128 (qs 12)) ∗
  ptsTo (ab1 + BitVec.ofInt 64 (-Int.ofNat 32)) .full (leBytes128 (qs 13))

private abbrev q128Pts14_b22 (base : BitVec 64) (qs : Fin 14 → BitVec 128) : SepProp :=
  ptsTo (base + 704#64) .full (leBytes128 (qs 0)) ∗
  ptsTo (base + 720#64) .full (leBytes128 (qs 1)) ∗
  ptsTo (base + 736#64) .full (leBytes128 (qs 2)) ∗
  ptsTo (base + 752#64) .full (leBytes128 (qs 3)) ∗
  ptsTo (base + 768#64) .full (leBytes128 (qs 4)) ∗
  ptsTo (base + 784#64) .full (leBytes128 (qs 5)) ∗
  ptsTo (base + 800#64) .full (leBytes128 (qs 6)) ∗
  ptsTo (base + 816#64) .full (leBytes128 (qs 7)) ∗
  ptsTo (base + 832#64) .full (leBytes128 (qs 8)) ∗
  ptsTo (base + 848#64) .full (leBytes128 (qs 9)) ∗
  ptsTo (base + 864#64) .full (leBytes128 (qs 10)) ∗
  ptsTo (base + 880#64) .full (leBytes128 (qs 11)) ∗
  ptsTo (base + 896#64) .full (leBytes128 (qs 12)) ∗
  ptsTo (base + 912#64) .full (leBytes128 (qs 13))

private abbrev q128Pts14_b121 (base : BitVec 64) (qs : Fin 14 → BitVec 128) : SepProp :=
  ptsTo (base + 480#64) .full (leBytes128 (qs 0)) ∗
  ptsTo (base + 496#64) .full (leBytes128 (qs 1)) ∗
  ptsTo (base + 512#64) .full (leBytes128 (qs 2)) ∗
  ptsTo (base + 528#64) .full (leBytes128 (qs 3)) ∗
  ptsTo (base + 544#64) .full (leBytes128 (qs 4)) ∗
  ptsTo (base + 560#64) .full (leBytes128 (qs 5)) ∗
  ptsTo (base + 576#64) .full (leBytes128 (qs 6)) ∗
  ptsTo (base + 592#64) .full (leBytes128 (qs 7)) ∗
  ptsTo (base + 608#64) .full (leBytes128 (qs 8)) ∗
  ptsTo (base + 624#64) .full (leBytes128 (qs 9)) ∗
  ptsTo (base + 640#64) .full (leBytes128 (qs 10)) ∗
  ptsTo (base + 656#64) .full (leBytes128 (qs 11)) ∗
  ptsTo (base + 672#64) .full (leBytes128 (qs 12)) ∗
  ptsTo (base + 688#64) .full (leBytes128 (qs 13))

private theorem q128Pts14_1064_eq_p2 {ab : AllocaId → BitVec 64} (hab : DsAllocaOk ab)
    (qs : Fin 14 → BitVec 128) :
    q128Pts14 (ab 0) 1064 qs = q128Pts14_p2 (ab 1) qs := by
  rw [← hab.2.2]
  dsimp only [q128Pts14, q128Pts14_p2]
  simp only [BitVec.add_assoc]; rfl

private theorem q128Pts14_b22_eq (base : BitVec 64) (qs : Fin 14 → BitVec 128) :
    q128Pts14_b22 base qs = q128Pts14 base 0x2c0 qs := rfl

private theorem q128Pts14_b121_eq (base : BitVec 64) (qs : Fin 14 → BitVec 128) :
    q128Pts14_b121 base qs = q128Pts14 base 0x1e0 qs := rfl

private theorem uninit_224_b22 (base : BitVec 64) :
    ptsToUninit (base + 0x2c0#64) 224 =
      (ptsToUninit (base + 704#64) 16 ∗
       ptsToUninit (base + 720#64) 16 ∗
       ptsToUninit (base + 736#64) 16 ∗
       ptsToUninit (base + 752#64) 16 ∗
       ptsToUninit (base + 768#64) 16 ∗
       ptsToUninit (base + 784#64) 16 ∗
       ptsToUninit (base + 800#64) 16 ∗
       ptsToUninit (base + 816#64) 16 ∗
       ptsToUninit (base + 832#64) 16 ∗
       ptsToUninit (base + 848#64) 16 ∗
       ptsToUninit (base + 864#64) 16 ∗
       ptsToUninit (base + 880#64) 16 ∗
       ptsToUninit (base + 896#64) 16 ∗
       ptsToUninit (base + 912#64) 16) := by
  rw [show (224 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))))))) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem matchGprList_1_frame {rets : List Val} {k : List (BitVec 64) → SepProp}
    {F Q : SepProp} (h : ∀ r0 : BitVec 64, rets = [.int .w64 r0] → (k [r0] ∗ F) ⊢ Q) :
    (ProofLib.Arm64.V4.Bridges.matchGprList 1 rets k ∗ F) ⊢ Q := by
  cases rets with
  | nil => exact pure_sepConj_elim_left fun hf => False.elim hf
  | cons v0 vs =>
    cases v0 with
    | int w r0 =>
      cases w with
      | w64 =>
        cases vs with
        | nil => exact h r0 rfl
        | cons _ _ => exact pure_sepConj_elim_left fun hf => False.elim hf
      | _ => exact pure_sepConj_elim_left fun hf => False.elim hf
    | v128 _ => exact pure_sepConj_elim_left fun hf => False.elim hf
    | bool _ => exact pure_sepConj_elim_left fun hf => False.elim hf

private theorem matchGprList_2_frame {rets : List Val} {k : List (BitVec 64) → SepProp}
    {F Q : SepProp}
    (h : ∀ r0 r1 : BitVec 64, rets = [.int .w64 r0, .int .w64 r1] → (k [r0, r1] ∗ F) ⊢ Q) :
    (ProofLib.Arm64.V4.Bridges.matchGprList 2 rets k ∗ F) ⊢ Q := by
  cases rets with
  | nil => exact pure_sepConj_elim_left fun hf => False.elim hf
  | cons v0 vs =>
    cases v0 with
    | int w0 r0 =>
      cases w0 with
      | w64 =>
        cases vs with
        | nil => exact pure_sepConj_elim_left fun hf => False.elim hf
        | cons v1 vs2 =>
          cases v1 with
          | int w1 r1 =>
            cases w1 with
            | w64 =>
              cases vs2 with
              | nil => exact h r0 r1 rfl
              | cons _ _ => exact pure_sepConj_elim_left fun hf => False.elim hf
            | _ => exact pure_sepConj_elim_left fun hf => False.elim hf
          | v128 _ => exact pure_sepConj_elim_left fun hf => False.elim hf
          | bool _ => exact pure_sepConj_elim_left fun hf => False.elim hf
      | _ => exact pure_sepConj_elim_left fun hf => False.elim hf
    | v128 _ => exact pure_sepConj_elim_left fun hf => False.elim hf
    | bool _ => exact pure_sepConj_elim_left fun hf => False.elim hf

private theorem uninit_224_b121 (base : BitVec 64) :
    ptsToUninit (base + 0x1e0#64) 224 =
      (ptsToUninit (base + 480#64) 16 ∗
       ptsToUninit (base + 496#64) 16 ∗
       ptsToUninit (base + 512#64) 16 ∗
       ptsToUninit (base + 528#64) 16 ∗
       ptsToUninit (base + 544#64) 16 ∗
       ptsToUninit (base + 560#64) 16 ∗
       ptsToUninit (base + 576#64) 16 ∗
       ptsToUninit (base + 592#64) 16 ∗
       ptsToUninit (base + 608#64) 16 ∗
       ptsToUninit (base + 624#64) 16 ∗
       ptsToUninit (base + 640#64) 16 ∗
       ptsToUninit (base + 656#64) 16 ∗
       ptsToUninit (base + 672#64) 16 ∗
       ptsToUninit (base + 688#64) 16) := by
  rw [show (224 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))))))) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsTo_224_q128_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hbs : bs.length = 224) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      q128Pts14 base off (fun i => qChunk bs i.val) := by
  have h := ptsTo_eq_ptsToQ (base + BitVec.ofNat 64 off) bs 14 (by decide) hbs
  dsimp only [ptsToQ, q128Pts14] at h ⊢
  simp only [sepConj_emp, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact h

private theorem ptsTo_224_exists_q128 (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hbs : bs.length = 224) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs ⊢
      ∃ₛ qs : Fin 14 → BitVec 128,
        ⌜∀ (b : BitVec 64) (o : Nat), q128Pts14 b o qs = ptsTo (b + BitVec.ofNat 64 o) .full bs⌝ ∗
        q128Pts14 base off qs := by
  refine Entails.trans (Entails.of_eq (ptsTo_224_q128_off base off bs hbs)) ?_
  refine Entails.trans (pure_sepConj_intro_left (fun b o => (ptsTo_224_q128_off b o bs hbs).symm) Entails.rfl) ?_
  exact sepExists_intro
    (fun qs : Fin 14 → BitVec 128 =>
      ⌜∀ (b : BitVec 64) (o : Nat), q128Pts14 b o qs = ptsTo (b + BitVec.ofNat 64 o) .full bs⌝ ∗
      q128Pts14 base off qs)
    (fun i : Fin 14 => qChunk bs i.val)

private theorem q128Pts14_to_uninit (base : BitVec 64) (off : Nat) (qs : Fin 14 → BitVec 128)
    (raw : List (BitVec 8)) (hrawLen : raw.length = 224)
    (hqs : q128Pts14 base off qs = ptsTo (base + BitVec.ofNat 64 off) .full raw) :
    q128Pts14 base off qs ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 off) 224 := by
  rw [hqs, ← hrawLen]
  exact ptsTo_uninit_of_full (base + BitVec.ofNat 64 off) raw

private theorem top_v1_canon_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((3#32, wt), rest))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    curM.inner = none ∧
    ∃ totP totS subP subS rp rs v' rest',
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 =
        some ((), totP, totS) ∧
      mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100 =
        some ((), subP, subS) ∧
      mergeMessage V1State.mergeField wt default rest 100 = .ok (v', rest') ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon rest'.length ()
          { curM with inner := some (.v1 v') } rest' 0 100 = some ((), rp, rs) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + (subP + rp) ≤ curPhys ∧ slotsAvail - totS + (subS + rs) ≤ curSlots := by
  obtain ⟨totP, totS, cp, cs, rp, rs, nextM, rest', htot, hsc, hmf, hnext, htP, htS, hcp, hcs⟩ :=
    topLoopBudgetU_step_peel hne hdk hb
  unfold pqRatchetStepCanon at hsc
  simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hsc
  rcases hin : curM.inner with _ | inn
  · simp only [hin, Option.isNone_none, ↓reduceIte] at hsc
    rcases hmc : mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100 with
      _ | ⟨u, sp, ss⟩
    · simp [hmc] at hsc
    · cases u; simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
      rcases hsc with ⟨_, rfl, rfl⟩
      simp only [PqRatchetState.mergeField, show (3#32 == 1#32) = false from rfl,
        show (3#32 == 2#32) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        PqRatchetState.Inner.merge, hin, Bind.bind, Except.bind] at hmf
      rcases hmv : mergeMessage V1State.mergeField wt default rest 100 with _ | ⟨v', r'⟩
      · simp [hmv] at hmf
      · simp only [hmv, Except.ok.injEq, Prod.mk.injEq] at hmf
        rcases hmf with ⟨rfl, rfl⟩
        exact ⟨rfl, totP, totS, sp, ss, rp, rs, v', r', htot, rfl, rfl, hnext, htP, htS, hcp, hcs⟩
  · simp [hin] at hsc

private def VersionNegotiationFlexOwn (fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (vn : VersionNegotiationPB) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    MaybeZeroCapByteVecOwn fr block p vn.authKey ∗
    OptChainParamsPBOwn (p + 0x18#64) .full vn.chainParams ∗
    ptsToU32 (p + 0x24#64) .full vn.direction ∗
    ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
    ptsTo (p + 0x2c#64) .full pad

private theorem vnFlexOwn_false (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) :
    VersionNegotiationFlexOwn false block p vn = VersionNegotiationPBOwn block p .full vn := rfl

private theorem vnFlexOwn_to_vnOwn (fr : Bool) (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) :
    VersionNegotiationFlexOwn fr block p vn ⊢ VersionNegotiationPBOwn block p .full vn := by
  unfold VersionNegotiationFlexOwn VersionNegotiationPBOwn
  refine sepExists_elim fun pad => Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp
    (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr block p vn.authKey))

private theorem top_step_budget_bounds {topC subC E bsLen curLen restLen avail curB : Nat}
    (hsub_le : subC ≤ topC) (hr_lt : restLen < curLen) (hc_le : curLen ≤ bsLen)
    (htop : topC * bsLen + 6 * E ≤ avail) (hcur : avail - topC * (bsLen - curLen) ≤ curB) :
    (subC * restLen + 4 * E ≤ curB) ∧
    (∀ pa', curB - (subC * restLen + 4 * E) ≤ pa' → avail - (topC * bsLen + 6 * E) ≤ pa') ∧
    (∀ restLen' pa', restLen' ≤ restLen → curB - subC * (restLen - restLen') ≤ pa' →
      avail - topC * (bsLen - restLen') ≤ pa') := by
  have hsplit_bs : topC * bsLen = topC * (bsLen - curLen) + topC * curLen := by
    conv_lhs => rw [show bsLen = (bsLen - curLen) + curLen by omega, Nat.mul_add]
  have hsub_rest : subC * restLen ≤ topC * curLen :=
    Nat.le_trans (Nat.mul_le_mul_left subC (by omega)) (Nat.mul_le_mul_right curLen hsub_le)
  refine ⟨by omega, fun _ _ => by omega, fun restLen' _ hle' _ => ?_⟩
  have hsplit' : topC * (bsLen - restLen') = topC * (bsLen - curLen) + topC * (curLen - restLen') := by
    conv_lhs => rw [show bsLen - restLen' = (bsLen - curLen) + (curLen - restLen') by omega, Nat.mul_add]
  have hsub' : subC * (restLen - restLen') ≤ topC * (curLen - restLen') :=
    Nat.le_trans (Nat.mul_le_mul_left subC (by omega)) (Nat.mul_le_mul_right (curLen - restLen') hsub_le)
  omega

private theorem loopBudget_err4 {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E pa : Nat} {m0 curM : M} {bs0 cur : List (BitVec 8)} {limit depth depth' curPhys : Nat}
    (hnone : mergeLoopBin mf (cur.length - limit) curM cur limit depth' = none)
    (hb : LoopBudget mf C E 3 pa m0 bs0 depth curM cur limit depth' curPhys) :
    4 * E ≤ curPhys ∧ pa - mergePhysNeed mf C E 3 .lengthDelimited m0 bs0 depth ≤ curPhys - 4 * E := by
  unfold LoopBudget at hb; rw [hnone] at hb; dsimp only at hb; exact ⟨by omega, by omega⟩

private theorem top_vn_canon_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((1#32, wt), rest))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    curM.versionNegotiation = none ∧
    ∃ totP totS subP subS rp rs finF vn' rest',
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 =
        some ((), totP, totS) ∧
      mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon wt true default rest 100 =
        some (finF, subP, subS) ∧
      mergeMessage VersionNegotiationPB.mergeField wt default rest 100 = .ok (vn', rest') ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon rest'.length ()
          { curM with versionNegotiation := some vn' } rest' 0 100 = some ((), rp, rs) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + (subP + rp) ≤ curPhys ∧ slotsAvail - totS + (subS + rs) ≤ curSlots := by
  obtain ⟨totP, totS, cp, cs, rp, rs, nextM, rest', htot, hsc, hmf, hnext, htP, htS, hcp, hcs⟩ :=
    topLoopBudgetU_step_peel hne hdk hb
  unfold pqRatchetStepCanon at hsc; simp only [beq_self_eq_true, Bool.true_and] at hsc
  rcases hvn : curM.versionNegotiation with _ | vn
  · simp only [hvn, Option.isNone_none, ↓reduceIte] at hsc
    rcases hmc : mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon wt true default rest 100 with
      _ | ⟨finF, sp, ss⟩
    · simp [hmc] at hsc
    · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc; rcases hsc with ⟨_, rfl, rfl⟩
      simp only [PqRatchetState.mergeField, beq_self_eq_true, ↓reduceIte, hvn,
        mergeOptMessage, Option.getD_none, Bind.bind, Except.bind] at hmf
      rcases hmm : mergeMessage VersionNegotiationPB.mergeField wt default rest 100 with _ | ⟨vn', r'⟩
      · simp [hmm] at hmf
      · simp only [hmm, Except.ok.injEq, Prod.mk.injEq] at hmf; rcases hmf with ⟨rfl, rfl⟩
        exact ⟨rfl, totP, totS, sp, ss, rp, rs, finF, vn', r', htot, rfl, rfl, hnext, htP, htS, hcp, hcs⟩
  · simp [hvn] at hsc

private theorem top_vn_exit_u {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur rest rest' : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots pa' sa' : Nat}
    {curM : PqRatchetState} {vn' : VersionNegotiationPB}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
    (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length) (hle' : rest'.length ≤ rest.length)
    (hmm : mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
      (curM.versionNegotiation.getD default) rest 100 = .ok (vn', rest'))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots)
    (hpa_sub : curPhys - msgPhysNeedU mode VersionNegotiationPB.mergeField vnStepCanon
      d.codec.stepPhys d.codec.errPhys 3 .lengthDelimited (mode == .canon)
      (curM.versionNegotiation.getD default) rest 100 ≤ pa')
    (hsa_sub : curSlots - msgSlotsNeedU mode VersionNegotiationPB.mergeField vnStepCanon
      d.codec.stepSlots d.codec.errSlots 3 .lengthDelimited (mode == .canon)
      (curM.versionNegotiation.getD default) rest 100 ≤ sa') :
    TopLoopBudgetU d bs physAvail slotsAvail { curM with versionNegotiation := some vn' } rest' pa' sa' := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
    rw [hmm] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    have ⟨_, _, hp_ok_b⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
    have ⟨_, _, hs_ok_b⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
    exact ⟨hp_need, hs_need, hp_ok_b rest'.length pa' hle' hpa_sub, hs_ok_b rest'.length sa' hle' hsa_sub⟩
  | canon =>
    obtain ⟨hvn0, totP, totS, subP, subS, rp, rs, _, _, _, htot, hmc, hmm1, hnext, htP, htS, hcp, hcs⟩ :=
      top_vn_canon_peel hne hdk hb
    rw [hvn0, Option.getD_none] at hmm hpa_sub hsa_sub
    rw [hmm] at hmm1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmm1; rcases hmm1 with ⟨rfl, rfl⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
    rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc] at hpa_sub hsa_sub
    dsimp only at hpa_sub hsa_sub
    exact ⟨totP, totS, rp, rs, htot, hnext, htP, htS, by omega, by omega⟩

private theorem takeExact_err_of_lt :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length < n →
      CryptoVerification.LibsignalSpqrV1.Proto.takeExact n bs = .error .bufferUnderflow
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _ => rfl
  | n + 1, _ :: tl, h => by
    rw [CryptoVerification.LibsignalSpqrV1.Proto.takeExact,
      takeExact_err_of_lt n tl (Nat.lt_of_succ_lt_succ h)]; rfl

private theorem optVn_none_prep_bupd (ab0 : BitVec 64) {tail40 : List (BitVec 8)}
    (ht40 : tail40.length = 40) :
    (ptsTo (ab0 + 0x160#64) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo ((ab0 + 0x160#64) + 8#64) .full tail40) ⊢
      |==> (ptsToUninit (ab0 + 0x160#64) 8 ∗
        ptsToUninit ((ab0 + 0x160#64) + 8#64) 8 ∗
        ptsToUninit (ab0 + 0x170#64) 8 ∗
        ptsToUninit (ab0 + 0x178#64) 4 ∗
        ptsTo (ab0 + 0x17c#64) .full ((tail40.drop 20).take 8) ∗
        ptsToUninit (ab0 + 0x184#64) 4 ∗
        ptsToUninit (ab0 + 0x188#64) 4 ∗
        ptsTo (ab0 + 0x18c#64) .full (tail40.drop 36)) := by
  have hsp1 := ptsTo_split_at (addr := (ab0 + 0x160#64) + 8#64) (dq := .full) (bs := tail40) (n := 8) (by omega) (by omega)
  have hsp2 := ptsTo_split_at (addr := ab0 + 0x170#64) (dq := .full) (bs := tail40.drop 8) (n := 8) (by simp [ht40]) (by simp [ht40])
  have hsp3 := ptsTo_split_at (addr := ab0 + 0x178#64) (dq := .full) (bs := tail40.drop 16) (n := 4) (by simp [ht40]) (by simp [ht40])
  have hsp4 := ptsTo_split_at (addr := ab0 + 0x17c#64) (dq := .full) (bs := tail40.drop 20) (n := 8) (by simp [ht40]) (by simp [ht40])
  have hsp5 := ptsTo_split_at (addr := ab0 + 0x184#64) (dq := .full) (bs := tail40.drop 28) (n := 4) (by simp [ht40]) (by simp [ht40])
  have hsp6 := ptsTo_split_at (addr := ab0 + 0x188#64) (dq := .full) (bs := tail40.drop 32) (n := 4) (by simp [ht40]) (by simp [ht40])
  simp only [List.drop_drop] at hsp2 hsp3 hsp4 hsp5 hsp6
  rw [show ((ab0 + 0x160#64) + 8#64) + BitVec.ofNat 64 8 = ab0 + 0x170#64 by bv_omega] at hsp1
  rw [show (ab0 + 0x170#64) + BitVec.ofNat 64 8 = ab0 + 0x178#64 by bv_omega] at hsp2
  rw [show (ab0 + 0x178#64) + BitVec.ofNat 64 4 = ab0 + 0x17c#64 by bv_omega] at hsp3
  rw [show (ab0 + 0x17c#64) + BitVec.ofNat 64 8 = ab0 + 0x184#64 by bv_omega] at hsp4
  rw [show (ab0 + 0x184#64) + BitVec.ofNat 64 4 = ab0 + 0x188#64 by bv_omega] at hsp5
  rw [show (ab0 + 0x188#64) + BitVec.ofNat 64 4 = ab0 + 0x18c#64 by bv_omega] at hsp6
  rw [hsp1, hsp2, hsp3, hsp4, hsp5, hsp6]
  ipm enter as [h0, [h8, [h170, [h178, [h17c, [h184, [h188, h18c]]]]]]]
  ipm update hu0 consuming h0 by ptsTo_u64_to_uninit (ab0 + 0x160#64) vecNoneNicheWord
  ipm update hu8 consuming h8 by ptsTo_uninit_of_full ((ab0 + 0x160#64) + 8#64) (tail40.take 8)
  ipm update hu170 consuming h170 by ptsTo_uninit_of_full (ab0 + 0x170#64) ((tail40.drop 8).take 8)
  ipm update hu178 consuming h178 by ptsTo_uninit_of_full (ab0 + 0x178#64) ((tail40.drop 16).take 4)
  ipm update hu184 consuming h184 by ptsTo_uninit_of_full (ab0 + 0x184#64) ((tail40.drop 28).take 4)
  ipm update hu188 consuming h188 by ptsTo_uninit_of_full (ab0 + 0x188#64) ((tail40.drop 32).take 4)
  have hl8 : (tail40.take 8).length = 8 := by simp [ht40]
  have hl170 : ((tail40.drop 8).take 8).length = 8 := by simp [ht40]
  have hl178 : ((tail40.drop 16).take 4).length = 4 := by simp [ht40]
  have hl184 : ((tail40.drop 28).take 4).length = 4 := by simp [ht40]
  have hl188 : ((tail40.drop 32).take 4).length = 4 := by simp [ht40]
  rw [hl8, hl170, hl178, hl184, hl188]
  ipm update intro; ipm frame!

private theorem optChainParams_none_prep_bupd (ab0 : BitVec 64) {cpTail : List (BitVec 8)}
    (hcpTail8 : cpTail.length = 8) :
    (ptsTo (ab0 + 0x178#64) .full (leBytes32 0#32) ∗
     ptsTo ((ab0 + 0x178#64) + 4#64) .full cpTail) ⊢
      |==> (ptsToUninit (ab0 + 0x178#64) 8 ∗ ptsToUninit (ab0 + 0x180#64) 4) := by
  ipm enter as [htag, htail]
  ipm update hu178 consuming htag by ptsTo_uninit_of_full (ab0 + 0x178#64) (leBytes32 0#32)
  ipm update hu17c consuming htail by ptsTo_uninit_of_full ((ab0 + 0x178#64) + 4#64) cpTail
  rw [length_leBytes32, hcpTail8]
  have hu12 : (ptsToUninit (ab0 + 0x178#64) 4 ∗ ptsToUninit ((ab0 + 0x178#64) + 4#64) 8) =
      (ptsToUninit (ab0 + 0x178#64) 8 ∗ ptsToUninit (ab0 + 0x180#64) 4) := by
    have h1 := (ptsToUninit_split_len (ab0 + 0x178#64) 4 8 (by decide)).symm
    have h2 := ptsToUninit_split_len (ab0 + 0x178#64) 8 4 (by decide)
    rw [show (ab0 + 0x178#64) + BitVec.ofNat 64 8 = ab0 + 0x180#64 by bv_omega] at h2
    exact h1.trans h2
  ipm update intro; rw [← hu12]; ipm frame!

/-! ## 2. Tag 3 (`V1State::merge`, `B21..B24, B27..B28, B121`) -/

private abbrev VnLivePre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (_deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (VecShell : SepProp)
    (curM : PqRatchetState) (fr : Bool) (vnCur : VersionNegotiationPB)
    (curIn : List (BitVec 8)) (paIn saIn : Nat) : SepProp :=
  ptsToUninit (ab 0) 0x150 ∗
    ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs curIn ∗
    ptsTo dataPtr dq bs ∗ VecShell ∗
    VersionNegotiationFlexOwn fr block (ab 0 + 0x160#64) vnCur ∗
    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
    OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
    ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160 ∗ heap paIn saIn

section Tag3AndVN

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)

private theorem wp_ds_27 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (v0 : V1State) (cur rest : List (BitVec 8)) (wt : WireType)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hlin : mode = .linear) (hinner : curM.inner = some (.v1 v0))
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hrest_bs : rest.length ≤ bs.length) (hdata_b : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((3#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    let curDataPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    (ptsToUninit (ab 0) 0x150 ∗
     ProstBufCursorOwn (ab 1) (ab 0 + 0x150#64) curDataPtr rest ∗
     ptsTo curDataPtr dq rest ∗
     ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
     VecShell ∗
     OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     V1StatePBOwn block (ab 0 + 0x1e0#64) .full v0 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      27 (.int .w64 (wt.toU32.setWidth 64) :: dsLoopArgs ab sretPtr v8) := by
  subst hlin
  intro curDataPtr
  have hab0 := hab.1
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hbs_lt : bs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbs_max hmax_lt) (by decide)
  have hrest_lt62 : rest.length < 2 ^ 62 := Nat.lt_of_le_of_lt hrest_max hmax_lt
  have hstk := deps.calleeStackU_bounds
  have hstep_p : deps.codec.stepPhys ≤ deps.topStepPhys := Nat.le_add_right _ _
  have hstep_s : deps.codec.stepSlots ≤ deps.topStepSlots := Nat.le_add_right _ _
  have hwt_tr : (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by cases wt <;> rfl
  have hpqb : (ab 0 + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 := add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)
  have h190_addr : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by bv_omega
  have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by bv_omega
  have hv0_vec : v1MaxVecLen v0 + rest.length ≤ deps.codec.maxVecCap := by
    dsimp only [pqMaxVecLen] at hvec_cur; rw [hinner] at hvec_cur; dsimp only at hvec_cur; omega
  rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
  dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_need hs_need
  have hsum_p : deps.topStepPhys * (bs.length - cur.length) + deps.codec.stepPhys * rest.length ≤ deps.topStepPhys * bs.length := by
    have := Nat.mul_le_mul_right rest.length hstep_p
    have h2 : deps.topStepPhys * (bs.length - cur.length) + deps.topStepPhys * rest.length ≤ deps.topStepPhys * bs.length := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsum_s : deps.topStepSlots * (bs.length - cur.length) + deps.codec.stepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
    have := Nat.mul_le_mul_right rest.length hstep_s
    have h2 : deps.topStepSlots * (bs.length - cur.length) + deps.topStepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have ⟨_, _, hp_b⟩ := top_step_budget_bounds hstep_p hrest_lt hcur_le hp_need hp_cur
  have ⟨_, _, hs_b⟩ := top_step_budget_bounds hstep_s hrest_lt hcur_le hs_need hs_cur
  have hp_v1 : msgPhysNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4
      wt () v0 rest 100 ≤ curPhys := by
    dsimp only [msgPhysNeedU]
    exact Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega)
  have hs_v1 : msgSlotsNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4
      wt () v0 rest 100 ≤ curSlots := by
    dsimp only [msgSlotsNeedU, mergeSlotsNeed]
    exact Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega)
  have hv1_call := ds_call_prostMessageMerge (sym := 2) (mcs := deps.calleeStackU)
    wt 100 4 (ab 0 + 0x1e0#64) (ab 1) (ab 0 + 0x150#64) curDataPtr dq v0 rest curPhys curSlots
    (msgPhysNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () v0 rest 100)
    (msgSlotsNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () v0 rest 100)
    deps.v1MergeStack hstk.2.2.2.2.2.1
    (deps.merge_v1_ok wt (ab 0 + 0x1e0#64) (ab 1) (ab 0 + 0x150#64)
      curDataPtr dq v0 rest curPhys curSlots hrest_max hv0_vec (fun h => nomatch h))
  let F27 : SepProp :=
    ptsToUninit (ab 0) 0x150 ∗ ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ VecShell ∗
    OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
    ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160
  prog_enter; prog_pure_n 4
  prog_ext_call hv1_call with F27
  · ipm enter as [hu150, hbuf, hrest_p, htake, hvs, hvn, hch, hv0_own, hu2c0, hsret, hh]
    ipm goal split left [hv0_own, hbuf, hrest_p, hh]
    · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm goal split
      · exact ⟨hwt_tr, by bv_omega, by bv_omega, by decide, hrest_lt62, hp_v1, hs_v1⟩
      · ipm frame!
    · dsimp only [F27]; ipm frame!
  · intro rets
    dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    refine matchGprList_1_frame (rets := rets) fun retB hrets => ?_
    subst hrets
    refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8' hv8'_eq => by
        ipm enter as [hpostB, [hu150, htake, hvs, hvn, hch, hu2c0, hsret]]
        rcases hmv : mergeMessage V1State.mergeField wt v0 rest 100 with e | ⟨v', rest'⟩
        · dsimp only
          ipm have exists vErr, exists pa1, exists sa1, [pure hpErr, hvErr, h1_p, hu150_16, hrest_p', hErrObj, hh1] from hyp hpostB
          rcases hpErr with ⟨hpa1, hsa1⟩
          have herr_b := deps.codec.errPhys_bounds.1; have herr_s := deps.codec.errSlots_bounds.1
          ipm have [pure hretB_ne, hErrObj] consuming hErrObj by err_ptr_ne_zero (block := block) (errPtr := retB) (k := 4)
          v5_ipm_do prog_steps_block
          v5_branch hcbz
          · exfalso; exact hretB_ne (by simpa using hcbz)
          · v5_ipm_do prog_steps_block
            ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 146 _
              ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
            ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
            ipm update intro
            ipm have hdata' consuming [hrest_p', htake] by
              prostSubCursorOwn_rejoin_ptsTo dataPtr dq bs rest hrest_bs hdata_b hrest_drop
            ipm have hvec consuming [hdata', hvs] by hreclose_vec
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
              (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            have hmf_err : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT = .error e := by
              simp only [PqRatchetState.mergeField, RECURSION_LIMIT,
                show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
            have hdec := spqrDecodeState_err_of_loopBin hbs_ne
              (hloop_top.trans (topLoopBin_err_of_field hcur_ne hdk_top hmf_err))
            dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa1 hsa1
            rw [hmv] at hpa1 hsa1; dsimp only at hpa1 hsa1
            ipm goal apply by wp_ds_146 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              { curM with inner := some (.v1 vErr) } retB 4 pa1 sa1 rfl (by decide)
              hdec hab hsret_b (by omega) (by omega)
              (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega)
              (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega)
            rw [← hu160_m]; ipm frame
            dsimp only [PqRatchetStatePBOwn, OptPqRatchetInnerPBOwn]
            ipm goal split; · exact hpqb
            · rw [h190_addr, h1e0_addr]; ipm frame!
        · dsimp only
          ipm have exists pa1, exists sa1, [pure hpOk, hv', hbuf', hrest_p', hh1] from hyp hpostB
          rcases hpOk with ⟨hretB_0, hpa1, hsa1⟩
          obtain ⟨hrest'_lt, hrest'_drop⟩ := mergeMessage_suffix hmv
          have hmf_ok : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT =
              .ok ({ curM with inner := some (.v1 v') }, rest') := by
            simp only [PqRatchetState.mergeField, RECURSION_LIMIT,
              show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
          v5_ipm_do prog_steps_block
          v5_branch hcbz
          · ipm have [hcur', hdata'] consuming [hbuf', hrest_p', htake] by
              prostSubCursorOwn_advance (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest rest'
                hrest_bs hdata_b hrest_drop (Nat.le_of_lt hrest'_lt) hrest'_drop
            dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa1 hsa1
            rw [hmv] at hpa1 hsa1; dsimp only at hpa1 hsa1
            have hbud_next : TopLoopBudgetU deps bs physAvail slotsAvail
                { curM with inner := some (.v1 v') } rest' pa1 sa1 :=
              ⟨hp_need, hs_need, hp_b rest'.length pa1 (Nat.le_of_lt hrest'_lt) hpa1,
               hs_b rest'.length sa1 (Nat.le_of_lt hrest'_lt) hsa1⟩
            have hvec_next : pqMaxVecLen { curM with inner := some (.v1 v') } + rest'.length ≤ deps.codec.maxVecCap := by
              have hmv_b := LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec.merge_v1_vec_le hmv
              dsimp only [pqMaxVecLen] at hvec_cur ⊢
              rw [hinner] at hvec_cur; dsimp only at hvec_cur; omega
            have hlinks_next : pqChainLinksLen { curM with inner := some (.v1 v') } + rest'.length ≤ deps.maxEpochCap := by
              dsimp only [pqChainLinksLen] at hlinks_cur ⊢; omega
            have hrest'_bs_drop : rest' = bs.drop (bs.length - rest'.length) := by
              have h1 := congrArg (fun l => l.drop (rest.length - rest'.length)) hrest_drop
              rw [List.drop_drop] at h1
              conv_lhs => rw [hrest'_drop, h1]
              congr 1; omega
            ipm goal apply by wp_ds_122 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
              hB2 hreclose_vec hab hbs_ne hbs_lt hsret_b { curM with inner := some (.v1 v') } rest' pa1 sa1 v8'
              (by omega) (by omega) hrest'_bs_drop hvec_next hlinks_next (hv8'_eq.trans hv8) hbud_next
              (hloop_top.trans (topLoopBin_step_ok hcur_ne hdk_top hmf_ok))
            ipm frame
            dsimp only [PqRatchetStatePBOwn, OptPqRatchetInnerPBOwn]
            ipm goal split; · exact hpqb
            · rw [h190_addr, h1e0_addr]; ipm frame!
          · exfalso; exact hcbz (by simp [hretB_0])

private theorem wp_ds_121 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest rest' : List (BitVec 8)) (wt : WireType)
    (v' : V1State) (curPhys curSlots pa1 sa1 : Nat) (v8' : BitVec 128)
    (raw' : List (BitVec 8)) (Hv' : SepProp) (qs : Fin 14 → BitVec 128) (inTail : List (BitVec 8))
    (hinner : curM.inner = none) (hmv : mergeMessage V1State.mergeField wt default rest 100 = .ok (v', rest'))
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hrest_bs : rest.length ≤ bs.length) (hdata_b : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8' : v8'.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((3#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
    (hpa1 : curPhys - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () default rest 100 ≤ pa1)
    (hsa1 : curSlots - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () default rest 100 ≤ sa1)
    (hrawLen : raw'.length = 224)
    (hrawRb : ∀ p : BitVec 64, p.toNat + 224 ≤ 2 ^ 64 → (ptsTo p .full raw' ∗ Hv') ⊢ V1StatePBOwn block p .full v')
    (hqs_eq : ∀ (b : BitVec 64) (o : Nat), q128Pts14 b o qs = ptsTo (b + BitVec.ofNat 64 o) .full raw')
    (hinTail_len : inTail.length = 216) :
    let curDataPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    (ptsToUninit (ab 0) 0x150 ∗
     ProstBufCursorOwn (ab 1) (ab 0 + 0x150#64) (curDataPtr + BitVec.ofNat 64 (rest.length - rest'.length)) rest' ∗
     ptsTo curDataPtr dq rest ∗
     ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
     VecShell ∗
     OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
     ptsTo ((ab 0 + 0x1e0#64) + 8#64) .full inTail ∗
     q128Pts14_b22 (ab 0) qs ∗
     ptsTo (ab 0 + 0x3a0#64) .full (leBytes64 (ab 0 + 480#64)) ∗
     ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗
     q128Pts14 (ab 0) 1064 qs ∗
     ptsToUninit (ab 0 + 0x508#64) 8 ∗
     Hv' ∗
     ptsToUninit sretPtr 0x160 ∗
     heap pa1 sa1) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      121 (.int .w64 0#64 :: dsLoopArgs ab sretPtr v8') := by
  intro curDataPtr
  have hab0 := hab.1
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hbs_lt : bs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbs_max deps.codec.h_maxWireLen_lt) (by decide)
  have hstep_p : deps.codec.stepPhys ≤ deps.topStepPhys := by dsimp only [SpqrDecodeStateDepsU.topStepPhys]; omega
  have hstep_s : deps.codec.stepSlots ≤ deps.topStepSlots := by dsimp only [SpqrDecodeStateDepsU.topStepSlots]; omega
  have hpqb : (ab 0 + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 := add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)
  have h190_addr : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by bv_omega
  have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by bv_omega
  obtain ⟨hrest'_lt, hrest'_drop⟩ := mergeMessage_suffix hmv
  have hmf_ok : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT =
      .ok ({ curM with inner := some (.v1 v') }, rest') := by
    simp only [PqRatchetState.mergeField, RECURSION_LIMIT,
      show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
  ipm enter as [hu150, hbuf', hrest_p', htake, hvs, hvn, hch, hin0, hin8, hu_2c0', hu_3a0, hu_3a8, hq_all, hu_508, hHv', hsret, hh1]
  v5_ipm_do (prog_enter; prog_pure_n 2)
  ipm goal apply by wpOps_progLoad_bupd
  ipm update hu_1e0 consuming hin0 by ptsTo_u64_to_uninit (ab 0 + 0x1e0#64) nicheMinus3Word
  ipm update hu_1e8 consuming hin8 by ptsTo_uninit_of_full ((ab 0 + 0x1e0#64) + 8#64) inTail
  ipm update hu_2c0' consuming hu_2c0' by
    Entails.trans (Entails.of_eq (q128Pts14_b22_eq (ab 0) qs))
      (q128Pts14_to_uninit (ab 0) 0x2c0 qs raw' hrawLen (hqs_eq (ab 0) 0x2c0))
  rw [hinTail_len]
  ipm update intro
  have hu1e0_m : (ptsToUninit (ab 0 + 0x1e0#64) 8 ∗ ptsToUninit ((ab 0 + 0x1e0#64) + 8#64) 216) =
      ptsToUninit (ab 0 + 0x1e0#64) 224 := (ptsToUninit_split_len (ab 0 + 0x1e0#64) 8 216 (by decide)).symm
  ipm have hu_1e0_all consuming [hu_1e0, hu_1e8] by Entails.of_eq hu1e0_m
  ipm have [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13] consuming hu_1e0_all by
    Entails.of_eq (uninit_224_b121 (ab 0))
  ipm have hq_p2 consuming hq_all by Entails.of_eq (q128Pts14_1064_eq_p2 hab qs)
  dsimp only [q128Pts14_p2]
  ipm have [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13] from hyp hq_p2
  v5_ipm_do prog_steps_block
  · ipm goal apply by dsWp_bupd_of_pures_load deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 122 _
      ⟨_, [(_, _)], _, _, _, _, rfl⟩
    ipm have hq_1064 consuming [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13] by
      Entails.of_eq (q128Pts14_1064_eq_p2 hab qs).symm
    ipm have h428_raw consuming hq_1064 by Entails.of_eq (hqs_eq (ab 0) 1064)
    ipm update hu_3a0' consuming hu_3a0 by ptsTo_u64_to_uninit (ab 0 + 0x3a0#64) (ab 0 + 480#64)
    ipm update hu_428' consuming h428_raw by ptsTo_uninit_of_full (ab 0 + 1064#64) raw'
    rw [hrawLen]
    ipm update intro
    have hu250_m :
        (ptsToUninit (ab 0 + 0x2c0#64) 224 ∗ ptsToUninit (ab 0 + 0x3a0#64) 8 ∗
         ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗ ptsToUninit (ab 0 + 1064#64) 224 ∗
         ptsToUninit (ab 0 + 0x508#64) 8) = ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
      rw [show (0x250 : Nat) = 224 + (8 + (0x80 + (224 + 8))) from rfl]
      repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
      simp only [BitVec.add_assoc]; rfl
    ipm have [hcur', hdata'] consuming [hbuf', hrest_p', htake] by
      prostSubCursorOwn_advance (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest rest'
        hrest_bs hdata_b hrest_drop (Nat.le_of_lt hrest'_lt) hrest'_drop
    have hbud_next : TopLoopBudgetU deps bs physAvail slotsAvail
        { curM with inner := some (.v1 v') } rest' pa1 sa1 := by
      cases mode with
      | linear =>
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa1 hsa1
        rw [hmv] at hpa1 hsa1; dsimp only at hpa1 hsa1
        have ⟨_, _, hp_b⟩ := top_step_budget_bounds hstep_p hrest_lt hcur_le hp_need hp_cur
        have ⟨_, _, hs_b⟩ := top_step_budget_bounds hstep_s hrest_lt hcur_le hs_need hs_cur
        exact ⟨hp_need, hs_need, hp_b rest'.length pa1 (Nat.le_of_lt hrest'_lt) hpa1,
          hs_b rest'.length sa1 (Nat.le_of_lt hrest'_lt) hsa1⟩
      | canon =>
        obtain ⟨_, totP, totS, subP, subS, rp, rs, v1', r1', htot, hmc, hmv1, hnext, htP, htS, hcp, hcs⟩ :=
          top_v1_canon_peel hcur_ne hdk_top hbud_top
        rw [hmv] at hmv1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmv1; rcases hmv1 with ⟨rfl, rfl⟩
        dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa1 hsa1
        rw [hmc] at hpa1 hsa1; dsimp only at hpa1 hsa1
        exact ⟨totP, totS, rp, rs, htot, hnext, htP, htS, by omega, by omega⟩
    have hvec_next : pqMaxVecLen { curM with inner := some (.v1 v') } + rest'.length ≤ deps.codec.maxVecCap := by
      have hmv_b := LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec.merge_v1_vec_le hmv
      have hdef0 : v1MaxVecLen default = 0 := rfl
      rw [hdef0, Nat.zero_add] at hmv_b
      dsimp only [pqMaxVecLen] at hvec_cur ⊢
      rw [hinner] at hvec_cur; dsimp only at hvec_cur ⊢; omega
    have hlinks_next : pqChainLinksLen { curM with inner := some (.v1 v') } + rest'.length ≤ deps.maxEpochCap := by
      dsimp only [pqChainLinksLen] at hlinks_cur ⊢; omega
    have hrest'_bs_drop : rest' = bs.drop (bs.length - rest'.length) := by
      have h1 := congrArg (fun l => l.drop (rest.length - rest'.length)) hrest_drop
      rw [List.drop_drop] at h1
      conv_lhs => rw [hrest'_drop, h1]
      congr 1; omega
    ipm goal apply by wp_ds_122 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
      hB2 hreclose_vec hab hbs_ne hbs_lt hsret_b { curM with inner := some (.v1 v') } rest' pa1 sa1 v8'
      (by omega) (by omega) hrest'_bs_drop hvec_next hlinks_next hv8' hbud_next
      (hloop_top.trans (topLoopBin_step_ok hcur_ne hdk_top hmf_ok))
    rw [← hu250_m]
    ipm frame
    dsimp only [PqRatchetStatePBOwn, OptPqRatchetInnerPBOwn]
    ipm goal split; · exact hpqb
    · rw [h190_addr, h1e0_addr]; ipm frame
      ipm goal apply by hrawRb (ab 0 + 0x1e0#64) (add_bnd_v5 (p := ab 0) (off := 0x1e0) (sz := 224) (by omega))
      ipm frame
      rw [← hqs_eq (ab 0) 0x1e0, ← q128Pts14_b121_eq (ab 0) qs]
      dsimp only [q128Pts14_b121, Val.encodeLE]
      ipm frame!

/-- Verified V5 proof of Tag 3 (`B21..B24, B27..B28, B121`, `PqRatchetState.mergeField curM 3#32 wt rest 100`). -/
public theorem wp_ds_21 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (wt : WireType)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((3#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      21 (.int .w64 (wt.toU32.setWidth 64) :: dsLoopArgs ab sretPtr v8) := by
  have hab0 := hab.1
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hbs_lt : bs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbs_max deps.codec.h_maxWireLen_lt) (by decide)
  have hrest_lt62 : rest.length < 2 ^ 62 := Nat.lt_of_le_of_lt hrest_max deps.codec.h_maxWireLen_lt
  have hstk := deps.calleeStackU_bounds
  have hstep_p : deps.codec.stepPhys ≤ deps.topStepPhys := by dsimp only [SpqrDecodeStateDepsU.topStepPhys]; omega
  have hstep_s : deps.codec.stepSlots ≤ deps.topStepSlots := by dsimp only [SpqrDecodeStateDepsU.topStepSlots]; omega
  have hlin_slack : mode = .linear →
      deps.codec.stepPhys * rest.length + 6 * deps.codec.errPhys ≤ curPhys ∧
      deps.codec.stepSlots * rest.length + 6 * deps.codec.errSlots ≤ curSlots ∧
      deps.topStepPhys * (bs.length - cur.length) + deps.codec.stepPhys * rest.length ≤ deps.topStepPhys * bs.length ∧
      deps.topStepSlots * (bs.length - cur.length) + deps.codec.stepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
    intro hm; subst hm
    rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_need hs_need
    have hsp : deps.topStepPhys * (bs.length - cur.length) + deps.codec.stepPhys * rest.length ≤ deps.topStepPhys * bs.length := by
      have := Nat.mul_le_mul_right rest.length hstep_p
      have h2 : deps.topStepPhys * (bs.length - cur.length) + deps.topStepPhys * rest.length ≤ deps.topStepPhys * bs.length := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hss : deps.topStepSlots * (bs.length - cur.length) + deps.codec.stepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
      have := Nat.mul_le_mul_right rest.length hstep_s
      have h2 : deps.topStepSlots * (bs.length - cur.length) + deps.topStepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    exact ⟨by omega, by omega, hsp, hss⟩
  have hwt_tr : (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by cases wt <;> rfl
  have h190_addr : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by bv_omega
  have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by bv_omega
  have hp2_428 : (ab 1 + 8#64) + 0xffffffffffffff08#64 = ab 0 + 1064#64 := by
    rw [← dsAllocaOk_1312 hab, BitVec.add_assoc]; rfl
  have hp2_sub_f8 : (ab 1 + 8#64) - 0xf8#64 = ab 0 + 1064#64 := by
    rw [← dsAllocaOk_1312 hab]; bv_omega
  ipm enter as [hu150, hcur, hdata, hvs, hpq, hu2c0, hsret, hh]
  ipm have [pure hsplitp, hbuf, hrest_p, htake] consuming [hcur, hdata] by
    prostSubCursorOwn_split (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
  rcases hsplitp with ⟨hrest_bs, hdata_b, hrest_drop⟩
  let curDataPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
  dsimp only [PqRatchetStatePBOwn]
  ipm have [pure hpqb, hvn, hch, hin] from hyp hpq
  ipm have hch consuming hch by Entails.of_eq (congrArg (fun a => OptChainPBOwn block a .full curM.chain) h190_addr)
  ipm have hin consuming hin by Entails.of_eq (congrArg (fun a => OptPqRatchetInnerPBOwn block a .full curM.inner) h1e0_addr)
  rcases hinner : curM.inner with _ | ⟨⟨v0⟩⟩
  · -- Case A: `curM.inner = none`
    dsimp only [OptPqRatchetInnerPBOwn, ptsToU64]
    ipm have exists inTail, [pure hinp, hin0, hin8] from hyp hin
    rcases hinp with ⟨_, hinTail_len⟩
    v5_ipm_do prog_steps_block
    v5_branch hne3
    · exfalso; simp only [nicheMinus3Word] at hne3; revert hne3; decide
    · -- B22: initialize default V1State at `ab 0 + 0x428` (`ab 0 + 1064`) and call `merge_v1_ok`
      have hv1_vec : v1MaxVecLen (default : V1State) + rest.length ≤ deps.codec.maxVecCap := by
        change 0 + rest.length ≤ deps.codec.maxVecCap; rw [Nat.zero_add]
        exact Nat.le_trans hrest_max deps.h_maxWire_le_vec
      have ⟨hp_v1, hs_v1, hcan_v1⟩ :
          msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4
            wt () default rest 100 ≤ curPhys ∧
          msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4
            wt () default rest 100 ≤ curSlots ∧
          (mode = .canon → (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100).isSome = true) := by
        cases mode with
        | linear =>
          have ⟨hp_lin, hs_lin, _, _⟩ := hlin_slack rfl
          dsimp only [msgPhysNeedU, msgSlotsNeedU]
          exact ⟨Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega),
            Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega), fun h => nomatch h⟩
        | canon =>
          obtain ⟨_, _, _, subP, subS, rp, rs, _, _, _, hmc, _, _, _, _, hcp, hcs⟩ :=
            top_v1_canon_peel hcur_ne hdk_top hbud_top
          dsimp only [msgPhysNeedU, msgSlotsNeedU]; rw [hmc]; dsimp only
          exact ⟨by omega, by omega, fun _ => rfl⟩
      have hu2c0_sp : ptsToUninit (ab 0 + 0x2c0#64) 0x250 =
          (ptsToUninit (ab 0 + 0x2c0#64) 224 ∗ ptsToUninit (ab 0 + 0x3a0#64) 8 ∗
           ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗ ptsToUninit (ab 0 + 1064#64) 8 ∗
           ptsToUninit (ab 0 + 0x430#64) 216 ∗ ptsToUninit (ab 0 + 0x508#64) 8) := by
        rw [show (0x250 : Nat) = 224 + (8 + (0x80 + (8 + (216 + 8)))) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      ipm have [hu_2c0, hu_3a0, hu_3a8, hu_428, hu_430, hu_508] consuming hu2c0 by Entails.of_eq hu2c0_sp
      ipm have hu_428 consuming hu_428 by Entails.of_eq (congrArg (fun a => ptsToUninit a 8) hp2_428.symm)
      v5_ipm_do (prog_enter; prog_pure_n 6; prog_store)
      ipm exit
      refine Entails.trans ?_ (wpOps_progCall_materialize_uninit (ab 0 + 0x430#64) 216
        (ptsToUninit (ab 0) 0x150 ∗
         ProstBufCursorOwn (ab 1) (ab 0 + 0x150#64) curDataPtr rest ∗
         ptsTo curDataPtr dq rest ∗
         ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
         VecShell ∗
         OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
         OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
         ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
         ptsTo ((ab 0 + 0x1e0#64) + 8#64) .full inTail ∗
         ptsToUninit (ab 0 + 0x2c0#64) 224 ∗
         ptsToUninit (ab 0 + 0x3a0#64) 8 ∗
         ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗
         ptsTo ((ab 1 + 8#64) + 0xffffffffffffff08#64) .full (leBytes64 nicheMinus2Word) ∗
         ptsToUninit (ab 0 + 0x508#64) 8 ∗
         ptsToUninit sretPtr 0x160 ∗
         heap curPhys curSlots)
        fun v1Tail0 hv1Tail0 => ?_)
      · sep_perm
      · have hv1_def : (ptsTo ((ab 1 + 8#64) + 0xffffffffffffff08#64) .full (leBytes64 nicheMinus2Word) ∗
            ptsTo (ab 0 + 0x430#64) .full v1Tail0) ⊢ V1StatePBOwn block (ab 0 + 1064#64) .full default := by
          rw [hp2_428]; dsimp only [V1StatePBOwn]
          have hdef : (default : V1State).innerState = none := rfl
          rw [hdef]; dsimp only [ptsToU64]
          ipm enter as [ha, hb]; ipm goal exists v1Tail0; ipm goal split
          · exact ⟨add_bnd_v5 (p := ab 0) (off := 1064) (sz := 224) (by omega), hv1Tail0⟩
          · rw [show (ab 0 + 1064#64) + 8#64 = ab 0 + 0x430#64 by bv_omega]; ipm frame!
        have hv1_call := ds_call_prostMessageMerge (sym := 2) (mcs := deps.calleeStackU)
          wt 100 4 (ab 0 + 1064#64) (ab 1) (ab 0 + 0x150#64) curDataPtr dq default rest curPhys curSlots
          (msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () default rest 100)
          (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () default rest 100)
          deps.v1MergeStack hstk.2.2.2.2.2.1
          (deps.merge_v1_ok wt (ab 0 + 1064#64) (ab 1) (ab 0 + 0x150#64)
            curDataPtr dq default rest curPhys curSlots hrest_max hv1_vec hcan_v1)
        let F22 : SepProp :=
          ptsToUninit (ab 0) 0x150 ∗ ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ VecShell ∗
          OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
          OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
          ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
          ptsTo ((ab 0 + 0x1e0#64) + 8#64) .full inTail ∗
          ptsToUninit (ab 0 + 0x2c0#64) 224 ∗ ptsToUninit (ab 0 + 0x3a0#64) 8 ∗
          ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗ ptsToUninit (ab 0 + 0x508#64) 8 ∗
          ptsToUninit sretPtr 0x160
        prog_ext_call hv1_call with F22
        · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, F22]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨hwt_tr, hp2_sub_f8, by bv_omega, by decide, hrest_lt62, hp_v1, hs_v1⟩
            (sepConj_mono_left _ hv1_def)))
          sep_perm
        · intro rets
          dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
          refine matchGprList_1_frame (rets := rets) fun retA hrets => ?_
          subst hrets
          refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8' hv8'_eq => by
              ipm enter as [hpostA, [hu150, htake, hvs, hvn, hch, hin0, hin8, hu_2c0, hu_3a0, hu_3a8, hu_508, hsret]]
              rcases hmv : mergeMessage V1State.mergeField wt default rest 100 with e | ⟨v', rest'⟩
              · -- Case A `.error e` -> copy to `0x2c0`, branch to `B23` -> `drop_opt_inner_ok` -> `B24` -> `B146`
                dsimp only
                ipm have exists vErr, exists pa1, exists sa1, [pure hpErr, hvErr, h1_p, hu150_16, hrest_p', hErrObj, hh1] from hyp hpostA
                rcases hpErr with ⟨hpa1, hsa1⟩
                have hlin : mode = .linear := by
                  cases mode with
                  | linear => rfl
                  | canon =>
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmv1, _⟩ := top_v1_canon_peel hcur_ne hdk_top hbud_top
                    rw [hmv] at hmv1; cases hmv1
                subst hlin
                have ⟨_, _, hsum_p, hsum_s⟩ := hlin_slack rfl
                rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
                have herr_b := deps.codec.errPhys_bounds.1; have herr_s := deps.codec.errSlots_bounds.1
                ipm have [pure hretA_ne, hErrObj] consuming hErrObj by
                  err_ptr_ne_zero (block := block) (errPtr := retA) (k := 4)
                ipm have exists rawErr, exists HvErr, [pure hrawp, hraw_p, hHvErr] consuming hvErr by
                  relocatable_v1StatePBOwn block vErr (ab 0 + 1064#64)
                    (add_bnd_v5 (p := ab 0) (off := 1064) (sz := 224) (by omega))
                rcases hrawp with ⟨hrawLen, hrawRb⟩
                ipm have exists qs, [pure hqs_eq, hq_all] consuming hraw_p by
                  ptsTo_224_exists_q128 (ab 0) 1064 rawErr hrawLen
                ipm have hq_p2 consuming hq_all by Entails.of_eq (q128Pts14_1064_eq_p2 hab qs)
                dsimp only [q128Pts14_p2]
                ipm have [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13] from hyp hq_p2
                ipm have [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13] consuming hu_2c0 by
                  Entails.of_eq (uninit_224_b22 (ab 0))
                v5_ipm_do prog_steps_block
                v5_branch hcbz
                · exfalso; exact hretA_ne (by simpa using hcbz)
                · -- B23: `drop_opt_inner_ok` at `ab 0 + 0x2c0`
                  have hdrop_stk : deps.dropInnerStack ≤ deps.calleeStackU := hstk.2.2.2.2.2.2.2.2 rfl
                  have hdi_call := ds_call_dropInner (mcs := deps.calleeStackU)
                    (ab 0 + 0x2c0#64) 224 (V1StatePBOwn block (ab 0 + 0x2c0#64) .full vErr)
                    pa1 sa1 deps.dropInnerStack hdrop_stk
                    (deps.drop_opt_inner_ok rfl (ab 0 + 0x2c0#64) vErr pa1 sa1)
                  let F23 : SepProp :=
                    ptsToUninit (ab 0) 0x150 ∗ ptsToU64 (ab 1) .full (ab 0 + 0x150#64) ∗
                    ptsToUninit (ab 0 + 0x150#64) 16 ∗ ptsTo curDataPtr dq rest ∗
                    ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ VecShell ∗
                    OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
                    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
                    ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
                    ptsTo ((ab 0 + 0x1e0#64) + 8#64) .full inTail ∗
                    ptsTo (ab 0 + 0x3a0#64) .full (leBytes64 (ab 0 + 480#64)) ∗
                    ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗
                    q128Pts14 (ab 0) 1064 qs ∗ ptsToUninit (ab 0 + 0x508#64) 8 ∗
                    ProstDecodeErrOwn block retA 4 ∗ ptsToUninit sretPtr 0x160
                  ipm exit
                  prog_enter; prog_pure_n 3
                  prog_ext_call hdi_call with F23
                  · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, F23, ptsToU64]
                    rw [q128Pts14_1064_eq_p2 hab qs]
                    dsimp only [q128Pts14_p2]
                    have hvErr_2c0 : (q128Pts14_b22 (ab 0) qs ∗ HvErr) ⊢ V1StatePBOwn block (ab 0 + 0x2c0#64) .full vErr := by
                      rw [q128Pts14_b22_eq, hqs_eq (ab 0) 0x2c0]
                      exact hrawRb (ab 0 + 0x2c0#64) (add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 224) (by omega))
                    dsimp only [q128Pts14_b22] at hvErr_2c0
                    dsimp only [Val.encodeLE]
                    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
                      ⟨rfl, add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 224) (by omega)⟩
                      (sepConj_mono_left _ hvErr_2c0)))
                    sep_perm
                  · intro rets2
                    dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
                    rcases rets2 with _ | _
                    · dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
                      refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8'' _ => ?_
                      ipm enter as [hpostDi, [hu150, h1_p, hu150_16, hrest_p', htake, hvs, hvn, hch, hin0, hin8, hu_3a0, hu_3a8, hq_all, hu_508, hErrObj, hsret]]
                      ipm have exists pa2, [pure hpa2, hu_2c0', hh2] from hyp hpostDi
                      v5_ipm_do prog_steps_block
                      v5_branch hcbz2
                      · exfalso; exact hretA_ne (by simpa using hcbz2)
                      · v5_ipm_do prog_steps_block
                        ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 146 _
                          ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                        ipm have hraw_full consuming hq_all by Entails.of_eq (hqs_eq (ab 0) 1064)
                        ipm update hu_3a0' consuming hu_3a0 by ptsTo_u64_to_uninit (ab 0 + 0x3a0#64) (ab 0 + 480#64)
                        ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                        ipm update hu_428' consuming hraw_full by ptsTo_uninit_of_full (ab 0 + 1064#64) rawErr
                        rw [hrawLen]
                        ipm update intro
                        ipm have hdata' consuming [hrest_p', htake] by
                          prostSubCursorOwn_rejoin_ptsTo dataPtr dq bs rest hrest_bs hdata_b hrest_drop
                        ipm have hvec consuming [hdata', hvs] by hreclose_vec
                        have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
                          (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                        have hu250_m :
                            (ptsToUninit (ab 0 + 0x2c0#64) 224 ∗ ptsToUninit (ab 0 + 0x3a0#64) 8 ∗
                             ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗ ptsToUninit (ab 0 + 1064#64) 224 ∗
                             ptsToUninit (ab 0 + 0x508#64) 8) = ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
                          rw [show (0x250 : Nat) = 224 + (8 + (0x80 + (224 + 8))) from rfl]
                          repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
                          simp only [BitVec.add_assoc]; rfl
                        have hmf_err : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT = .error e := by
                          simp only [PqRatchetState.mergeField, RECURSION_LIMIT,
                            show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
                            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
                        have hdec := spqrDecodeState_err_of_loopBin hbs_ne
                          (hloop_top.trans (topLoopBin_err_of_field hcur_ne hdk_top hmf_err))
                        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa1 hsa1
                        rw [hmv] at hpa1 hsa1; dsimp only at hpa1 hsa1
                        ipm goal apply by wp_ds_146 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM retA 4
                          pa2 sa1 rfl (by decide) hdec hab hsret_b (by omega) (by omega)
                          (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega)
                          (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega)
                        rw [← hu160_m, ← hu250_m]; ipm frame
                        dsimp only [PqRatchetStatePBOwn, OptPqRatchetInnerPBOwn, ptsToU64]
                        ipm goal split; · exact hpqb
                        · rw [h190_addr, h1e0_addr, hinner]; ipm frame
                          dsimp only; ipm goal exists inTail; ipm goal split
                          · exact ⟨add_bnd_v5 (p := ab 0) (off := 0x1e0) (sz := 224) (by omega), hinTail_len⟩
                          · ipm frame!
                    · dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left fun h => False.elim h
              · -- Case A `.ok (v', rest')` -> copy to `0x2c0`, branch to `B121`
                dsimp only
                ipm have exists pa1, exists sa1, [pure hpOk, hv', hbuf', hrest_p', hh1] from hyp hpostA
                rcases hpOk with ⟨hretA_0, hpa1, hsa1⟩
                subst hretA_0
                ipm have exists raw', exists Hv', [pure hrawp, hraw_p, hHv'] consuming hv' by
                  relocatable_v1StatePBOwn block v' (ab 0 + 1064#64)
                    (add_bnd_v5 (p := ab 0) (off := 1064) (sz := 224) (by omega))
                rcases hrawp with ⟨hrawLen, hrawRb⟩
                ipm have exists qs, [pure hqs_eq, hq_all] consuming hraw_p by
                  ptsTo_224_exists_q128 (ab 0) 1064 raw' hrawLen
                ipm have hq_p2 consuming hq_all by Entails.of_eq (q128Pts14_1064_eq_p2 hab qs)
                dsimp only [q128Pts14_p2]
                ipm have [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13] from hyp hq_p2
                ipm have [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13] consuming hu_2c0 by
                  Entails.of_eq (uninit_224_b22 (ab 0))
                v5_ipm_do prog_steps_block
                ipm goal apply by wp_ds_121 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell fuel
                  hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest' wt v' curPhys curSlots pa1 sa1 v8'
                  raw' Hv' qs inTail hinner hmv hrest_fuel hrest_lt hcur_le hrest_bs hdata_b hrest_drop
                  hvec_cur hlinks_cur (hv8'_eq.trans hv8) hdk_top hbud_top hloop_top hpa1 hsa1
                  hrawLen hrawRb hqs_eq hinTail_len
                rw [q128Pts14_1064_eq_p2 hab qs]
                dsimp only [q128Pts14_b22, q128Pts14_p2, Val.encodeLE]
                ipm frame!
  · -- Case B: `curM.inner = some (.v1 v0)` -> `B27`
    have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        have hnone := (top_v1_canon_peel hcur_ne hdk_top hbud_top).1
        rw [hinner] at hnone; cases hnone
    subst hlin
    dsimp only [OptPqRatchetInnerPBOwn]
    ipm have exists w0, exists Rest0, [pure hpeek, hw0, hRest0] consuming hin by
      v1StatePBOwn_peek_word0 block (ab 0 + 0x1e0#64) v0
    rcases hpeek with ⟨hw0_ne3, hRest0_rb⟩
    dsimp only [ptsToU64]
    v5_ipm_do prog_steps_block
    v5_branch hne3
    · ipm have hv0_own consuming [hw0, hRest0] by hRest0_rb
      ipm goal apply by wp_ds_27 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell fuel
        hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM v0 cur rest wt curPhys curSlots v8
        rfl hinner hrest_fuel hrest_lt hcur_le hrest_bs hdata_b hrest_drop hvec_cur hlinks_cur hv8
        hdk_top hbud_top hloop_top
      ipm frame!
    · exfalso; exact hw0_ne3 (by simpa using hne3)

/-! ## 3. Tag 1 (`VersionNegotiation`) Error-Funnel Helpers (`B137..B141, B147, B169..B176, B208`) -/

private theorem uninit_2c0_split8_v5 (p : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 = (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 0x248) := by
  have h := ptsToUninit_split_len (p + 0x2c0#64) 8 0x248 (by decide)
  rwa [show (p + 0x2c0#64) + BitVec.ofNat 64 8 = p + 0x2c8#64 by bv_omega] at h

private theorem uninit_2c0_split16_v5 (p w : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 =
      (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 8 ∗
       ptsToUninit (p + BitVec.ofNat 64 (0x2c8 + (leBytes64 w).length)) (40 - (leBytes64 w).length) ∗
       ptsToUninit (p + 0x2f0#64) 0x220) := by
  rw [length_leBytes64, show (40 - 8 : Nat) = 32 from rfl, show (0x250 : Nat) = 8 + (8 + (32 + 0x220)) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_2c0_split10_v5 (p : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 =
      (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 1 ∗
       ptsToUninit (p + 0x2c9#64) 1 ∗ ptsToUninit (p + 0x2ca#64) 38 ∗
       ptsToUninit (p + 0x2f0#64) 0x220) := by
  rw [show (0x250 : Nat) = 8 + (1 + (1 + (38 + 0x220))) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_2c0_split_w16_v5 (p : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 =
      (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 2 ∗
       ptsToUninit (p + 0x2ca#64) 38 ∗ ptsToUninit (p + 0x2f0#64) 0x220) := by
  rw [show (0x250 : Nat) = 8 + (2 + (38 + 0x220)) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem vn_mf_err_to_dec {curM : PqRatchetState} {cur rest : List (BitVec 8)}
    {wt : WireType} {e : DecodeErr} (hbs_ne : bs ≠ []) (hcur_ne : cur ≠ [])
    (hdk_top : decodeKey cur = .ok ((1#32, wt), rest))
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
    (hmm : mergeMessage VersionNegotiationPB.mergeField wt (curM.versionNegotiation.getD default) rest 100 = .error e) :
    spqrDecodeState bs = .error .stateDecode := by
  have hmf : PqRatchetState.mergeField curM 1#32 wt rest RECURSION_LIMIT = .error e := by
    simp only [PqRatchetState.mergeField, RECURSION_LIMIT, show (1#32 == 1#32) = true from rfl,
      ↓reduceIte, mergeOptMessage_err hmm, Bind.bind, Except.bind]
  exact spqrDecodeState_err_of_loopBin hbs_ne (hloop_top.trans (topLoopBin_err_of_field hcur_ne hdk_top hmf))

omit [SepPersistent ctx] in
private theorem vn_dk_budget {curM : PqRatchetState} {rest rest0 curIn : List (BitVec 8)}
    {len : BitVec 64} {curPhys curSlots paIn saIn : Nat} {fr : Bool} {vnCur : VersionNegotiationPB}
    (hdv0 : decodeVarint rest = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < curIn.length)
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn)
    (hdk_err : (decodeKey curIn).toOption = none) :
    mode = .linear ∧
    ∃ e, mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
        (curM.versionNegotiation.getD default) rest 100 = .error e ∧
      4 * deps.codec.errPhys ≤ paIn ∧
      curPhys - (deps.codec.stepPhys * rest.length + 4 * deps.codec.errPhys) ≤ paIn - 4 * deps.codec.errPhys ∧
      4 * deps.codec.errSlots ≤ saIn ∧
      curSlots - (deps.codec.stepSlots * rest.length + 4 * deps.codec.errSlots) ≤ saIn - 4 * deps.codec.errSlots := by
  obtain ⟨hlin, e, hmm, _, _, _, _⟩ :=
    loopU_err_of_dk protoPrefixStep_versionNegotiationPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq hbud
  subst hlin
  have hnone : mergeLoopBin VersionNegotiationPB.mergeField
      (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 = none := by
    obtain ⟨f', hf'⟩ : ∃ f', curIn.length - (rest0.length - len.toNat) = f' + 1 :=
      ⟨curIn.length - (rest0.length - len.toNat) - 1, by omega⟩
    rw [hf', mergeLoopBin.eq_def]; simp [show ¬ (curIn.length ≤ rest0.length - len.toNat) by omega, hdk_err]
  have ⟨hp4, hpa_rem⟩ := loopBudget_err4 hnone hbud.1
  have ⟨hs4, hsa_rem⟩ := loopBudget_err4 hnone hbud.2
  unfold mergePhysNeed at hpa_rem hsa_rem; rw [hmm] at hpa_rem hsa_rem; dsimp only at hpa_rem hsa_rem
  exact ⟨rfl, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩

private theorem wp_ds_176 (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (boxPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64) (k pa sa : Nat)
    (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗ ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      176 [.int .w64 (ab 0 + 0x2c0#64), .int .w64 sretPtr,
           .int .w64 msgPtr, .int .w64 fieldPtr, .int .w64 msgLen, .int .w64 fieldLen] := by
  have hab0 := hab.1
  have hpush_stk : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.2.2.2; omega
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hep := ds_call_errPush (mcs := deps.calleeStackU) (ab 0 + 0x2c0#64) boxPtr entry k pa sa
    deps.codec.allocStack deps.codec.reallocStack hpush_stk
    (err_push_wrap_u_ok deps.codec hlin (ab 0 + 0x2c0#64) boxPtr entry k pa sa)
  let F176 : SepProp :=
    VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
    OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
    ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248 ∗ ptsToUninit (ab 1) 8 ∗
    ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs
  prog_enter
  prog_ext_call hep with F176
  · ipm enter as [hvn, hch, hin, h2c0, herr, hu160, hu2c8, ha1, hsret, hvec, hh]
    ipm goal split right [hvn, hch, hin, hu160, hu2c8, ha1, hsret, hvec]
    · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm goal split; · exact ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
      · dsimp only [ptsToU64]; ipm frame!
    · dsimp only [F176]; ipm frame!
  · intro rets
    dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    rcases rets with _ | _
    · dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm enter as [hpost, [hvn, hch, hin, hu160, hu2c8, ha1, hsret, hvec]]
      ipm have exists pa', exists sa', [pure hbud, h2c0', herr', hh'] from hyp hpost
      dsimp only [ptsToU64]
      v5_ipm_do prog_steps_block
      ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 177 _
        ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
      ipm update hu_2c0 consuming h2c0' by ptsTo_u64_to_uninit (ab 0 + 0x2c0#64) boxPtr
      ipm update intro
      ipm goal apply by wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
        { curM with versionNegotiation := some vnErr } boxPtr (k + 1) pa' sa' hlin (by omega)
        hdec hab hsret_b (by omega) (by omega) (by omega) (by omega)
      rw [uninit_2c0_split8_v5 (ab 0)]; ipm frame
      dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
      ipm goal split; · exact add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)
      · rw [show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 by bv_omega,
            show (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 by bv_omega]
        ipm frame!
    · dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left fun h => False.elim h

private theorem wp_ds_141 (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (initBs : List (BitVec 8)) (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hlen_le : initBs.length ≤ 48) (hlen_ge : 8 ≤ initBs.length)
    (hkind : ∃ k : Nat, k < 11 ∧ initBs.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsTo (ab 0 + 0x2c0#64) .full initBs ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c0 + initBs.length)) (48 - initBs.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      141 [.int .w64 sretPtr] := by
  have hab0 := hab.1
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; omega
  have hef := ds_call_errFrom (mcs := deps.calleeStackU) (ab 0 + 0x2c0#64) initBs 0 pa sa
    deps.codec.allocStack hef_stk
    (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  have hu_addr : (ab 0 + 0x2c0#64) + BitVec.ofNat 64 initBs.length =
      ab 0 + BitVec.ofNat 64 (0x2c0 + initBs.length) := by bv_omega
  let F141 : SepProp :=
    VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
    OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
    ptsToUninit (ab 0 + 0x2f0#64) 0x220 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
    ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs
  prog_enter; prog_pure_n 1
  prog_ext_call hef with F141
  · ipm enter as [hvn, hch, hin, hinit, hu_tail, hu2f0, hu160, ha1, hsret, hvec, hh]
    ipm goal split right [hvn, hch, hin, hu2f0, hu160, ha1, hsret, hvec]
    · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm goal split
      · exact ⟨rfl, add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 48) (by omega), hlen_le, hlen_ge, hkind, by omega, by omega⟩
      · rw [hu_addr]; ipm frame!
    · dsimp only [F141]; ipm frame!
  · intro rets
    dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    refine matchGprList_1_frame (rets := rets) fun boxPtr hrets => ?_
    subst hrets
    ipm enter as [[hu48, herr, hh'], [hvn, hch, hin, hu2f0, hu160, ha1, hsret, hvec]]
    v5_ipm_do prog_steps_block
    have hmerge : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
        ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
      have h := (ptsToUninit_split_len (ab 0 + 0x2c0#64) 48 0x220 (by decide)).symm
      rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 48 = ab 0 + 0x2f0#64 by bv_omega] at h
    ipm goal apply by wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      { curM with versionNegotiation := some vnErr } boxPtr 0
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide)
      hdec hab hsret_b (by omega) (by omega) (by omega) (by omega)
    rw [← hmerge]; ipm frame
    dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
    ipm goal split; · exact add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)
    · rw [show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 by bv_omega,
          show (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 by bv_omega]
      ipm frame!

private theorem wp_ds_140 (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (kindTag : BitVec 64) (tailBytes : List (BitVec 8)) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htail : tailBytes.length ≤ 40)
    (hkind : ∃ k : Nat, k < 11 ∧ kindTag = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsToUninit (ab 0 + 0x2c0#64) 8 ∗ ptsTo (ab 0 + 0x2c8#64) .full tailBytes ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c8 + tailBytes.length)) (40 - tailBytes.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      140 [.int .w64 kindTag, .int .w64 sretPtr] := by
  ipm enter as [hvn, hch, hin, hu2c0, htail_p, hu_tail, hu2f0, hu160, ha1, hsret, hvec, hh]
  v5_ipm_do prog_steps_block
  let initBs := leBytes64 kindTag ++ tailBytes
  have hjoin : (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 kindTag) ∗ ptsTo (ab 0 + 0x2c8#64) .full tailBytes) =
      ptsTo (ab 0 + 0x2c0#64) .full initBs := by
    have h := (ptsTo_append (addr := ab 0 + 0x2c0#64) (dq := .full)
      (bs1 := leBytes64 kindTag) (bs2 := tailBytes) (by simp; omega)).symm
    rwa [length_leBytes64, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by bv_omega] at h
  have hlen : initBs.length = 8 + tailBytes.length := by simp [initBs]
  have hkind' : ∃ k : Nat, k < 11 ∧ initBs.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) := by
    rcases hkind with ⟨k, hk11, rfl⟩
    refine ⟨k, hk11, ?_⟩; dsimp only [initBs]
    rw [List.take_append_of_le_length (by rw [length_leBytes64]),
        List.take_of_length_le (by rw [length_leBytes64])]
  ipm goal apply by wp_ds_141 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnErr initBs
    pa sa hlin hdec hab hsret_b (by omega) (by omega) hkind' hp_2 hs_2 hpa_rem hsa_rem
  rw [← hjoin, hlen, show 48 - (8 + tailBytes.length) = 40 - tailBytes.length by omega,
      show 0x2c0 + (8 + tailBytes.length) = 0x2c8 + tailBytes.length by omega]
  ipm frame!

private theorem wp_ds_140_empty (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (kindTag : BitVec 64) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hkind : ∃ k : Nat, k < 11 ∧ kindTag = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      140 [.int .w64 kindTag, .int .w64 sretPtr] := by
  have hsp : ptsToUninit (ab 0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab 0 + 0x2c0#64) 8 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c8 + ([] : List (BitVec 8)).length)) 40 ∗
       ptsToUninit (ab 0 + 0x2f0#64) 0x220) := by
    rw [show (0x250 : Nat) = 8 + (40 + 0x220) from rfl]
    repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
    simp only [List.length_nil, BitVec.add_assoc]; rfl
  rw [hsp]
  ipm enter as [hvn, hch, hin, [hu0, hu8, hu2f0], hu160, ha1, hsret, hvec, hh]
  ipm goal apply by wp_ds_140 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnErr kindTag []
    pa sa hlin hdec hab hsret_b (by decide) hkind hp_2 hs_2 hpa_rem hsa_rem
  rw [AtomSep.ptsTo_nil]; ipm frame!

private theorem wp_ds_vn_push (bid : Nat) (hbid : bid = 170 ∨ bid = 172 ∨ bid = 174 ∨ bid = 175)
    (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (boxPtr : BitVec 64) (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ProstDecodeErrOwn block boxPtr k ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      bid [.int .w64 boxPtr, .int .w64 sretPtr] := by
  rw [uninit_2c0_split8_v5 (ab 0)]
  rcases hbid with rfl | rfl | rfl | rfl <;> (
    ipm enter as [hvn, hch, hin, herr, [hu0, hu8], hu160, ha1, hsret, hvec, hh]
    v5_ipm_do prog_steps_block
    ipm goal apply by wp_ds_176 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp_2 hs_2 hpa_rem hsa_rem
    ipm frame!)

private theorem wp_ds_171_or_173 (isMin : Bool) (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (wtVal : BitVec 64) (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_3 : 3 * prostErrStepPhys ≤ pa) (hs_3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      (if isMin then 173 else 171) [.int .w64 wtVal, .int .w64 sretPtr, .int .w64 0x8000000000000006#64] := by
  have hab0 := hab.1
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; omega
  let b0 : BitVec 8 := wtVal.truncate 8
  let initBs := leBytes64 0x8000000000000006#64 ++ [b0, 0#8]
  have hinit_len : initBs.length = 10 := by simp [initBs]
  have hef := ds_call_errFrom (mcs := deps.calleeStackU) (ab 0 + 0x2c0#64) initBs 0 pa sa
    deps.codec.allocStack hef_stk
    (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  have hjoin : (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 0x8000000000000006#64) ∗
      ptsTo (ab 0 + 0x2c8#64) .full [b0] ∗ ptsTo (ab 0 + 0x2c9#64) .full [0#8]) =
      ptsTo (ab 0 + 0x2c0#64) .full initBs := by
    have h1 := (ptsTo_append (addr := ab 0 + 0x2c8#64) (dq := .full) (bs1 := [b0]) (bs2 := [0#8]) (by simp)).symm
    rw [show (ab 0 + 0x2c8#64) + BitVec.ofNat 64 [b0].length = ab 0 + 0x2c9#64 by
        simp only [List.length_cons, List.length_nil]; bv_omega] at h1
    have h2 := (ptsTo_append (addr := ab 0 + 0x2c0#64) (dq := .full)
      (bs1 := leBytes64 0x8000000000000006#64) (bs2 := [b0, 0#8]) (by simp)).symm
    rw [length_leBytes64, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by bv_omega] at h2
    rw [h1, show [b0] ++ [0#8] = [b0, 0#8] from rfl, h2]
  have hkind6 : ∃ k : Nat, k < 11 ∧ initBs.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) := by
    refine ⟨6, by decide, ?_⟩; dsimp only [initBs]
    rw [List.take_append_of_le_length (by rw [length_leBytes64]),
        List.take_of_length_le (by rw [length_leBytes64])]; rfl
  let F171 : SepProp :=
    VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
    OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
    ptsToUninit (ab 0 + 0x2f0#64) 0x220 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
    ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs
  rw [uninit_2c0_split10_v5 (ab 0)]
  cases isMin <;> (
    ipm enter as [hvn, hch, hin, [hu0, hu8, hu9, hua, hu2f0], hu160, ha1, hsret, hvec, hh]
    v5_ipm_do (prog_enter; prog_pure_n 2; prog_store; prog_pure_n 4; prog_store; prog_pure_n 1; prog_store)
    ipm exit
    prog_ext_call hef with F171
    · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, F171]
      rw [← hjoin, hinit_len, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 10 = ab 0 + 0x2ca#64 by bv_omega,
          show (48 - 10 : Nat) = 38 from rfl]
      dsimp only [b0, Val.encodeLE]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 48) (by omega), by omega, by omega, hkind6, by omega, by omega⟩
        Entails.rfl))
      sep_perm
    · intro rets
      dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
      refine matchGprList_1_frame (rets := rets) fun boxPtr hrets => ?_
      subst hrets
      ipm enter as [[hu48, herr, hh'], [hvn, hch, hin, hu2f0, hu160, ha1, hsret, hvec]]
      v5_ipm_do prog_steps_block
      have hmerge : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
          ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
        have h := (ptsToUninit_split_len (ab 0 + 0x2c0#64) 48 0x220 (by decide)).symm
        rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 48 = ab 0 + 0x2f0#64 by bv_omega] at h
      ipm goal apply by wp_ds_vn_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _ (by decide) curM vnErr boxPtr
        0 (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide) hdec hab hsret_b
        (by omega) (by omega) (by omega) (by omega)
      rw [← hmerge]; ipm frame!)

/-! ## 4. Tag 1 (`VersionNegotiation`) Inner Loop (`B96`) & Entry (`B9`) -/

private abbrev vnB96Args (ab : AllocaId → BitVec 64) (sretPtr endLen : BitVec 64) (v8 : BitVec 128) : List Val :=
  dsLoopArgs ab sretPtr v8 ++ [.int .w64 endLen]

private abbrev VnB96Cont (curM : PqRatchetState) (rest rest0 : List (BitVec 8)) (len : BitVec 64)
    (curPhys curSlots vnFuel : Nat) : Prop :=
  ∀ (vnFuel' : Nat), vnFuel' < vnFuel →
    ∀ (fr : Bool) (vnCur : VersionNegotiationPB) (curIn : List (BitVec 8))
      (paIn saIn : Nat) (v8 : BitVec 128),
      curIn.length - (rest0.length - len.toNat) ≤ vnFuel' →
      curIn.length ≤ rest0.length →
      v8.truncate 64 = 1#64 →
      mergeLoopBin VersionNegotiationPB.mergeField
          (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
          rest0 (rest0.length - len.toNat) 99 =
        mergeLoopBin VersionNegotiationPB.mergeField
          (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 →
      LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
        deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
        curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
        fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn →
      VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur curIn paIn saIn ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
        96 (vnB96Args ab sretPtr (BitVec.ofNat 64 (rest0.length - len.toNat)) v8)

omit [SepPersistent ctx] in
private theorem wp_ds_vn_94
    (curM : PqRatchetState) (rest rest0 : List (BitVec 8)) (len : BitVec 64)
    (curPhys curSlots vnFuel : Nat)
    (ih : VnB96Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      curM rest rest0 len curPhys curSlots vnFuel)
    (fr' : Bool) (vn' : VersionNegotiationPB) (rest' : List (BitVec 8))
    (pa' sa' : Nat) (v8' : BitVec 128)
    (hlt_fuel : rest'.length - (rest0.length - len.toNat) < vnFuel)
    (hle_r0 : rest'.length ≤ rest0.length) (hv8' : v8'.truncate 64 = 1#64)
    (hlp' : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (rest'.length - (rest0.length - len.toNat)) vn' rest' (rest0.length - len.toNat) 99)
    (hbd' : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr' vn' rest' (rest0.length - len.toNat) 99 pa' sa') :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr' vn' rest' pa' sa' ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      94 (vnB96Args ab sretPtr (BitVec.ofNat 64 (rest0.length - len.toNat)) v8') := by
  dsimp only [VnLivePre]
  ipm enter as [ha', hcu', hd', hvs', hvn', hch', hin', hu2', hsr', hh'']
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_steps_block
  ipm goal apply by ih (rest'.length - (rest0.length - len.toNat)) hlt_fuel
    fr' vn' rest' pa' sa' v8' (Nat.le_refl _) hle_r0 hv8' hlp' hbd'
  dsimp only [VnLivePre]; ipm frame!

set_option hygiene false in
/-- Unified V5 generator for `VersionNegotiationPB` `int32` handlers (`B104` direction, `B115` minVersion). -/
local macro "def_ds_vn_int32" name:ident isMinNum:num : command => do
  let isMin := isMinNum.getNat != 0
  let tagVal ← if isMin then `(term| 3#32) else `(term| 2#32)
  let bidLit := Lean.Syntax.mkNumLit (if isMin then "115" else "104")
  let errBidLit := Lean.Syntax.mkNumLit (if isMin then "174" else "172")
  let isMinTerm ← if isMin then `(term| true) else `(term| false)
  let updFn ← if isMin then `(term| fun (m : VersionNegotiationPB) (v : BitVec 64) => { m with minVersion := v.truncate 32 })
              else `(term| fun (m : VersionNegotiationPB) (v : BitVec 64) => { m with direction := v.truncate 32 })
  let depsId := Lean.mkIdent `deps
  `(
    private theorem $name
        (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
        (hab : DsAllocaOk ab)
        (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
        (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
        (curM : PqRatchetState) (cur rest rest0 : List (BitVec 8)) (len : BitVec 64)
        (curPhys curSlots vnFuel : Nat)
        (ih : VnB96Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          curM rest rest0 len curPhys curSlots vnFuel)
        (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length)
        (hdk_top : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
        (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
        (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
          mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
        (hdv0 : decodeVarint rest = .ok (len, rest0)) (hr0_le : rest0.length ≤ rest.length)
        (hlen_le : len.toNat ≤ rest0.length)
        (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
        (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
        (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
        (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
        (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
        (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
        (hdk_t : decodeKey curIn = .ok (($tagVal, wt_f), restIn))
        (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
            (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
            rest0 (rest0.length - len.toNat) 99 =
          mergeLoopBin VersionNegotiationPB.mergeField
            (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
        (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
          deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
          curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
          fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn) :
        VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
        DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          $bidLit (.int .w64 (keyVal &&& 7#64) :: vnB96Args ab sretPtr (BitVec.ofNat 64 (rest0.length - len.toNat)) v8') := by
      have hab0 := hab.1
      have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hrestIn_max : restIn.length ≤ deps.codec.maxWireLen := by omega
      have hstk := deps.calleeStackU_bounds
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps.codec hgt hbud
      have hmf_ne : wt_f ≠ .varint →
          VersionNegotiationPB.mergeField vnCur $tagVal wt_f restIn 99 =
            .error (.unexpectedWireType .varint wt_f) := fun hne => by
        simp [VersionNegotiationPB.mergeField, mergeInt32_ne restIn hne, Bind.bind, Except.bind]
      have hmf_dv_err : ∀ edv, wt_f = .varint → decodeVarint restIn = .error edv →
          VersionNegotiationPB.mergeField vnCur $tagVal .varint restIn 99 = .error edv := fun edv _ hdv => by
        simp [VersionNegotiationPB.mergeField, mergeInt32_err hdv, Bind.bind, Except.bind]
      have hmf_dv_ok : ∀ v rest', wt_f = .varint → decodeVarint restIn = .ok (v, rest') →
          VersionNegotiationPB.mergeField vnCur $tagVal .varint restIn 99 = .ok ($updFn vnCur v, rest') := fun v rest' _ hdv => by
        simp [VersionNegotiationPB.mergeField, mergeInt32_ok hdv, Bind.bind, Except.bind]
      dsimp only [VnLivePre]
      ipm enter as [ha', hcu', hd', hvs', hvn', hch', hin', hu2', hsr', hh'']
      v5_ipm_do prog_steps_block
      v5_branch hwt_nz
      · have hwt_ne : wt_f ≠ .varint := fun heq =>
          (by simpa using hwt_nz : keyVal &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
        obtain ⟨hlin, e, hmm, hbp, hbs⟩ :=
          loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
            hdv0 hlen_le hgt hdk_t (hmf_ne hwt_ne) hloop_eq hbud
        subst hlin
        have hep_b := ($depsId).codec.errPhys_bounds; have hes_b := ($depsId).codec.errSlots_bounds
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hbp hbs
        rw [hmm] at hbp hbs; dsimp only at hbp hbs
        ipm goal apply by dsWp_bupd_of_pures_store ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _ _
          ⟨_, [(_, _), (_, _)], _, _, _, _, _, rfl⟩
        ipm update [hu160, ha1] consuming [ha', hcu'] by forget_sub_cursor ab dataPtr bs restIn
        ipm update intro
        ipm have hvec consuming [hd', hvs'] by hreclose_vec
        ipm have hvn_own consuming hvn' by vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur
        ipm goal apply by wp_ds_171_or_173 ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $isMinTerm curM vnCur
          (keyVal &&& 7#64) paIn saIn rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
          (by omega) (by omega) (hp_eb _ (by omega)) (hs_eb _ (by omega))
        ipm frame!
      · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
        subst hwt_eq
        have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint restIn = .ok (v, r) := by
          cases mode with
          | linear => exact Or.inl rfl
          | canon =>
            right; obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk_t hbud
            rcases hdv_c : decodeVarint restIn with _ | ⟨v, r⟩
            · simp [hmf_dv_err _ rfl hdv_c] at hmf_ok
            · exact ⟨v, r, rfl⟩
        have hdv2 := ds_call_decodeVarint (mcs := deps.calleeStackU)
          (ab 1) (ab 0 + 0x150#64) dataPtr dq bs restIn paIn saIn
          deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack hstk.2.2.1
          (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs restIn paIn saIn hrestIn_max hdv_ok)
        let F_dv : SepProp :=
          ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
          VersionNegotiationFlexOwn fr block (ab 0 + 0x160#64) vnCur ∗
          OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
          OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
          ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160
        ipm exit
        prog_enter; prog_pure_n 2
        prog_ext_call hdv2 with F_dv
        · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, F_dv]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by bv_omega, hdv_p, hdv_s⟩ Entails.rfl))
          sep_perm
        · intro rets
          dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
          refine matchGprList_2_frame (rets := rets) fun rf2 rv2 hrets => ?_
          subst hrets
          refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8'' hv8''_eq => by
                ipm enter as [hpost2, [ha', hvs', hvn', hch', hin', hu2', hsr']]
                rcases hdv_f : decodeVarint restIn with edv | ⟨v, rest'⟩
                · dsimp only
                  ipm have exists pa', exists sa', [pure hp2, h1_p, hu150_16, hdata'', herr, hh2] from hyp hpost2
                  rcases hp2 with ⟨hrf2, hpa', hsa'⟩
                  ipm have [pure hrv2_ne, herr] consuming herr by
                    err_ptr_ne_zero (block := block) (errPtr := rv2) (k := 0)
                  obtain ⟨hlin, e, hmm, hbp, hbs⟩ :=
                    loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
                      hdv0 hlen_le hgt hdk_t (hmf_dv_err edv rfl hdv_f) hloop_eq hbud
                  subst hlin
                  have hep_b := ($depsId).codec.errPhys_bounds; have hes_b := ($depsId).codec.errSlots_bounds
                  rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
                  have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
                  have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
                  dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hbp hbs
                  rw [hmm] at hbp hbs; dsimp only at hbp hbs
                  v5_ipm_do prog_steps_block
                  v5_branch hbz
                  · exfalso; simp [hrf2] at hbz
                  · v5_ipm_do prog_steps_block
                    v5_branch hcbz
                    · exfalso; exact hrv2_ne (by simpa using hcbz)
                    · v5_ipm_do prog_steps_block
                      ipm goal apply by dsWp_bupd_of_pures_store ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $errBidLit _
                        ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                      ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                      ipm update intro
                      have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
                        (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                      ipm have hvec consuming [hdata'', hvs'] by hreclose_vec
                      ipm have hvn_own consuming hvn' by vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur
                      ipm goal apply by wp_ds_vn_push ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $errBidLit (by decide) curM vnCur
                        rv2 0 pa' sa' rfl (by decide) (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
                        (by omega) (by omega) (hp_eb _ (by omega)) (hs_eb _ (by omega))
                      rw [← hu160_m]; ipm frame!
                · dsimp only
                  ipm have [pure hp2, hcu'', hdata'', hh2] from hyp hpost2
                  rcases hp2 with ⟨hrf2, hrv2⟩; subst rv2
                  have hlt_v := decodeVarint_length_lt hdv_f
                  have ⟨hloop', hbud'⟩ :=
                    loopU_ok_of_field protoPrefixStep_versionNegotiationPB_mergeField hgt hdk_t
                      (hmf_dv_ok v rest' rfl hdv_f)
                      (costP := 0) (costS := 0) (nextF := fr) (nextPhys := paIn) (nextSlots := saIn)
                      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => rfl)
                      (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hbud
                  v5_ipm_do prog_steps_block
                  v5_branch hbz
                  · dsimp only [VersionNegotiationFlexOwn, ptsToU32]
                    ipm have exists pad, [pure hpadp, hauth, hcp, hdir, hmin, hpadpt] from hyp hvn'
                    have h184_a : (ab 0 + 0x160#64) + 0x24#64 = ab 0 + 0x184#64 := by bv_omega
                    have h188_a : (ab 0 + 0x160#64) + 0x28#64 = ab 0 + 0x188#64 := by bv_omega
                    ipm have hdir consuming hdir by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes32 vnCur.direction)) h184_a)
                    ipm have hmin consuming hmin by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes32 vnCur.minVersion)) h188_a)
                    v5_ipm_do prog_steps_block
                    v5_ipm_do prog_steps_block
                    ipm goal apply by ih (rest'.length - (rest0.length - len.toNat)) (by omega)
                      fr ($updFn vnCur v) rest' paIn saIn v8'' (Nat.le_refl _) (by omega)
                      (hv8''_eq.trans hv8') hloop' hbud'
                    dsimp only [VnLivePre]; ipm frame
                    dsimp only [VersionNegotiationFlexOwn, ptsToU32]
                    ipm goal exists pad; ipm goal split; · exact hpadp
                    · rw [h184_a, h188_a]; dsimp only [Val.encodeLE]; ipm frame!
                  · exfalso; exact hbz (by simp [hrf2])
  )

def_ds_vn_int32 wp_ds_vn_104 0
def_ds_vn_int32 wp_ds_vn_115 1

section VnInner

variable
  (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
  (hab : DsAllocaOk ab)
  (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
  (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
  (curM : PqRatchetState) (cur rest rest0 : List (BitVec 8)) (len : BitVec 64)
  (curPhys curSlots vnFuel : Nat)
  (ih : VnB96Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
    curM rest rest0 len curPhys curSlots vnFuel)
  (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length)
  (hdk_top : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
  (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
  (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
    mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
  (hdv0 : decodeVarint rest = .ok (len, rest0)) (hr0_le : rest0.length ≤ rest.length)
  (hlen_le : len.toNat ≤ rest0.length)

include hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel
  ih hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le

private theorem wp_ds_vn_112
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey curIn = .ok (((keyVal.truncate 32) >>> 3, wt_f), restIn))
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn)
    (ht1 : (keyVal.truncate 32) >>> 3 ≠ 1#32) (ht2 : (keyVal.truncate 32) >>> 3 ≠ 2#32)
    (ht3 : (keyVal.truncate 32) >>> 3 ≠ 3#32) (ht4 : (keyVal.truncate 32) >>> 3 ≠ 4#32) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      112 (.int .w64 (keyVal &&& 7#64) ::
           vnB96Args ab sretPtr (BitVec.ofNat 64 (rest0.length - len.toNat)) v8' ++
           [.int .w64 (BitVec.zeroExtend 64 ((keyVal.truncate 32) >>> 3))]) := by
  let tag := (keyVal.truncate 32) >>> 3
  have hab0 := hab.1
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrestIn_max : restIn.length ≤ deps.codec.maxWireLen := by omega
  have h190_addr : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by bv_omega
  have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by bv_omega
  have hlin : mode = .linear :=
    loopU_step_not_canon hgt hdk (by
      unfold vnStepCanon
      simp only [beq_false_of_ne ht1, beq_false_of_ne ht2, beq_false_of_ne ht3,
        beq_false_of_ne ht4, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]) hbud
  subst hlin
  have hstk := deps.calleeStackU_bounds
  have ⟨hp_sk, hs_sk⟩ := loopBudgetU_has_step_lin hgt rfl hbud
  have hsk_call := ds_call_skipField (mcs := deps.calleeStackU)
    wt_f tag 99 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs restIn paIn saIn
    deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack
    (Nat.le_trans deps.codec.baseCalleeStack_bounds.2.1 (hstk.2.2.2.2.2.2.1 rfl))
    (sub_skip_field_u_ok deps.codec rfl wt_f tag 99 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs restIn paIn saIn hrestIn_max)
  let F112 : SepProp :=
    ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
    VersionNegotiationFlexOwn fr block (ab 0 + 0x160#64) vnCur ∗
    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
    OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
    ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160
  dsimp only [VnLivePre]
  prog_enter; prog_pure_n 4
  prog_ext_call hsk_call with F112
  · ipm enter as [ha', hcu', hd', hvs', hvn', hch', hin', hu2', hsr', hh'']
    ipm goal split right [ha', hvs', hvn', hch', hin', hu2', hsr']
    · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm goal split
      · have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
        have := deps.codec.stepPhys_bounds; have := deps.codec.stepSlots_bounds
        exact ⟨hwt_tr8.symm, by dsimp only [tag]; bv_omega, by bv_omega, by decide, by decide, by omega, by omega⟩
      · ipm frame!
    · dsimp only [F112]; ipm frame!
  · intro rets
    dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    refine matchGprList_1_frame (rets := rets) fun retSk hrets => ?_
    subst hrets
    refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8'' hv8''_eq => by
        ipm enter as [hpostSk, [ha', hvs', hvn', hch', hin', hu2', hsr']]
        v5_ipm_do prog_steps_block
        rcases hsk_r : skipField wt_f tag restIn 99 with e | rest'
        · dsimp only
          ipm have exists pa', exists sa', [pure hpsk, h1_p, hu150_16, hdata'', herr, hh2] from hyp hpostSk
          rcases hpsk with ⟨hpa', hsa'⟩
          ipm have [pure hret_ne, herr] consuming herr by
            err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)
          have hmf_e : VersionNegotiationPB.mergeField vnCur tag wt_f restIn 99 = .error e := by
            dsimp only [tag] at hsk_r ⊢
            simp only [VersionNegotiationPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2,
              beq_false_of_ne ht3, beq_false_of_ne ht4, Bool.false_eq_true, ↓reduceIte, hsk_r, Bind.bind, Except.bind]
          obtain ⟨_, eTop, hmm, hbp, hbs⟩ :=
            loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
              hdv0 hlen_le hgt hdk hmf_e hloop_eq hbud
          have hdec := vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm
          have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
          rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
          have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
          have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hbp hbs
          rw [hmm] at hbp hbs; dsimp only at hbp hbs
          v5_ipm_do prog_steps_block
          v5_branch hnz95
          · ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 177 _
              ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
            ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
            ipm update intro
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
              (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            ipm have hvec consuming [hdata'', hvs'] by hreclose_vec
            ipm have hvn_own consuming hvn' by vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur
            ipm goal apply by wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              { curM with versionNegotiation := some vnCur } retSk 0 pa' sa' rfl (by decide)
              hdec hab hsret_b (by omega) (by omega)
              (hp_eb _ (by omega)) (hs_eb _ (by omega))
            rw [← hu160_m]; ipm frame
            dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
            ipm goal split; · exact add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)
            · rw [h190_addr, h1e0_addr]; ipm frame!
          · exfalso; exact hret_ne (by simpa using hnz95)
        · dsimp only
          ipm have [pure hret0, hcu'', hdata'', hh2] from hyp hpostSk
          have ⟨hlt_sk, _⟩ := skipField_suffix hsk_r
          have hmf_ok : VersionNegotiationPB.mergeField vnCur tag wt_f restIn 99 = .ok (vnCur, rest') := by
            dsimp only [tag] at hsk_r ⊢
            simp only [VersionNegotiationPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2,
              beq_false_of_ne ht3, beq_false_of_ne ht4, Bool.false_eq_true, ↓reduceIte, hsk_r, Bind.bind, Except.bind]
          have ⟨hloop', hbud'⟩ :=
            loopU_ok_of_field (mode := .linear) protoPrefixStep_versionNegotiationPB_mergeField hgt hdk hmf_ok
              (costP := 0) (costS := 0) (nextF := fr) (nextPhys := paIn) (nextSlots := saIn)
              (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => nomatch h)
              (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hbud
          v5_ipm_do prog_steps_block
          v5_branch hnz95
          · exfalso; simp [hret0] at hnz95
          · ipm goal apply by ih (rest'.length - (rest0.length - len.toNat)) (by omega)
              fr vnCur rest' paIn saIn v8'' (Nat.le_refl _) (by omega)
              (hv8''_eq.trans hv8') hloop' hbud'
            dsimp only [VnLivePre]; ipm frame!

private theorem wp_ds_vn_93
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk4 : decodeKey curIn = .ok ((4#32, wt_f), restIn))
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn)
    (cpInit : ChainParamsPB) (pad : List (BitVec 8))
    (hpad4 : pad.length = 4) (hcp_init : cpInit = vnCur.chainParams.getD default)
    (hcp_none : mode = .canon → vnCur.chainParams = none) :
    (ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs restIn ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     MaybeZeroCapByteVecOwn fr block (ab 0 + 0x160#64) vnCur.authKey ∗
     ptsTo (ab 0 + 0x178#64) .full (leBytes32 1#32) ∗
     ChainParamsPBOwn block (ab 0 + 0x17c#64) .full cpInit ∗
     ptsToU32 ((ab 0 + 0x160#64) + 0x24#64) .full vnCur.direction ∗
     ptsToU32 ((ab 0 + 0x160#64) + 0x28#64) .full vnCur.minVersion ∗
     ptsTo ((ab 0 + 0x160#64) + 0x2c#64) .full pad ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160 ∗ heap paIn saIn) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      93 (.int .w64 (keyVal &&& 7#64) :: vnB96Args ab sretPtr (BitVec.ofNat 64 (rest0.length - len.toNat)) v8') := by
  have hab0 := hab.1
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrestIn_max : restIn.length ≤ deps.codec.maxWireLen := by omega
  have hstk := deps.calleeStackU_bounds
  have herr_imp : ∀ e, mergeMessage ChainParamsPB.mergeField wt_f cpInit restIn 99 = .error e →
      VersionNegotiationPB.mergeField vnCur 4#32 wt_f restIn 99 = .error e := fun e hsub => by
    subst hcp_init
    simp only [VersionNegotiationPB.mergeField,
      show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
      show (4#32 == 3#32) = false from rfl, beq_self_eq_true, ↓reduceIte,
      mergeOptMessage_err hsub, Bind.bind, Except.bind]; rfl
  have hok_imp : ∀ s' rest', mergeMessage ChainParamsPB.mergeField wt_f cpInit restIn 99 = .ok (s', rest') →
      ∃ nextM, VersionNegotiationPB.mergeField vnCur 4#32 wt_f restIn 99 = .ok (nextM, rest') :=
    fun s' rest' hsub => ⟨{ vnCur with chainParams := some s' }, by
      subst hcp_init
      simp only [VersionNegotiationPB.mergeField,
        show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
        show (4#32 == 3#32) = false from rfl, beq_self_eq_true, ↓reduceIte,
        mergeOptMessage_ok hsub, Bind.bind, Except.bind]; rfl⟩
  obtain ⟨hsub_p, hsub_s, hcan_cp, hsc_cp⟩ :=
    sub_msg_need_le_u (subMf := ChainParamsPB.mergeField) (subSc := chainParamsStepCanon)
      (subF0 := ()) (nextF := fr) (by decide : 1 ≤ 3) hgt hlt_dv hdk4
      herr_imp hok_imp (fun hc f' p s hsc => by
        have hnone := hcp_none hc
        have hdef : cpInit = default := by rw [hcp_init, hnone]; rfl
        subst hdef; unfold vnStepCanon at hsc
        simp only [show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
          show (4#32 == 3#32) = false from rfl, beq_self_eq_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hnone, Option.isNone_none, Bool.and_self] at hsc
        rcases hmc : mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () default restIn 99 with
          _ | ⟨u, cp, cs⟩
        · simp [hmc] at hsc
        · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, u, rfl⟩)
      hbud
  have hcp_call := ds_call_subMessageMerge (sym := 5) (mcs := deps.calleeStackU)
    wt_f 99 1 (ab 0 + 380#64) (ab 1) (ab 0 + 0x150#64) dataPtr dq cpInit bs restIn paIn saIn
    (msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.codec.stepPhys deps.codec.errPhys 1 wt_f () cpInit restIn 99)
    (msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.codec.stepSlots deps.codec.errSlots 1 wt_f () cpInit restIn 99)
    (deps.codec.stackNeedU 0 5136) hstk.1
    (sub_message_merge_u_ok
      (merge_chain_params_unified_atom_ok deps.codec (ab 0 + 380#64)
        (ab 1) (ab 0 + 0x150#64)
        (dataPtr + BitVec.ofNat 64 (bs.length - restIn.length)) dq cpInit restIn
        paIn saIn wt_f hrestIn_max hcan_cp deps.h_code_cp deps.h_ven_cp))
  let F93 : SepProp :=
    ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
    MaybeZeroCapByteVecOwn fr block (ab 0 + 0x160#64) vnCur.authKey ∗
    ptsTo (ab 0 + 0x178#64) .full (leBytes32 1#32) ∗
    ptsToU32 ((ab 0 + 0x160#64) + 0x24#64) .full vnCur.direction ∗
    ptsToU32 ((ab 0 + 0x160#64) + 0x28#64) .full vnCur.minVersion ∗
    ptsTo ((ab 0 + 0x160#64) + 0x2c#64) .full pad ∗
    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
    OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
    ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160
  prog_enter; prog_pure_n 4
  prog_ext_call hcp_call with F93
  · ipm enter as [ha', hcu', hd', hvs', hauth, hcp1, hcpv, hdir, hmin, hpadpt, hch', hin', hu2', hsr', hh'']
    ipm goal split right [ha', hvs', hauth, hcp1, hdir, hmin, hpadpt, hch', hin', hu2', hsr']
    · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm goal split
      · exact ⟨hwt_tr8.symm, by bv_omega, by bv_omega, by decide, Nat.lt_of_le_of_lt hrestIn_max hmax_lt, hsub_p, hsub_s⟩
      · ipm frame!
    · dsimp only [F93]; ipm frame!
  · intro rets
    dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    refine matchGprList_1_frame (rets := rets) fun retCp hrets => ?_
    subst hrets
    refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8'' hv8''_eq => by
        ipm enter as [hpostCp, [ha', hvs', hauth, hcp1, hdir, hmin, hpadpt, hch', hin', hu2', hsr']]
        rcases hmc : mergeMessage ChainParamsPB.mergeField wt_f cpInit restIn 99 with e | ⟨cp', rest'⟩
        · dsimp only
          ipm have exists cpErr, exists pa', exists sa', [pure hpe, hcpErr, h1_p, hu150_16, hdata'', herr, hh2] from hyp hpostCp
          rcases hpe with ⟨hpa', hsa'⟩
          ipm have [pure hret_ne, herr] consuming herr by
            err_ptr_ne_zero (block := block) (errPtr := retCp) (k := 1)
          obtain ⟨hlin, eTop, hmm, hbp, hbs⟩ :=
            loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
              hdv0 hlen_le hgt hdk4 (herr_imp e hmc) hloop_eq hbud
          clear hcan_cp hsc_cp hcp_none; subst hlin
          have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
          rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
          have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
          have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hbp hbs hpa' hsa'
          rw [hmm] at hbp hbs; rw [hmc] at hpa' hsa'; dsimp only at hbp hbs hpa' hsa'
          v5_ipm_do prog_steps_block
          v5_branch hnz
          · ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 175 _
              ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
            ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
            ipm update intro
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
              (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            ipm have hvec consuming [hdata'', hvs'] by hreclose_vec
            ipm have hauth_own consuming hauth by maybeZeroCapByteVec_to_spqrByteVecOwn fr block (ab 0 + 0x160#64) vnCur.authKey
            ipm goal apply by wp_ds_vn_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 175 (by decide) curM
              { vnCur with chainParams := some cpErr } retCp 1 pa' sa' rfl (by decide)
              (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b (by omega) (by omega)
              (hp_eb _ (by omega)) (hs_eb _ (by omega))
            rw [← hu160_m]; ipm frame
            dsimp only [VersionNegotiationPBOwn, OptChainParamsPBOwn, ChainParamsPBOwn, ptsToU32]
            ipm have [pure hcpb', hcp1', hcp2'] from hyp hcpErr
            ipm goal exists pad; ipm goal split
            · exact ⟨add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x30) (by omega), hpad4⟩
            · rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + 0x178#64 by bv_omega,
                  show (ab 0 + 0x178#64) + 4#64 = ab 0 + 380#64 by bv_omega,
                  show (ab 0 + 0x178#64) + 8#64 = (ab 0 + 380#64) + 4#64 by bv_omega]
              ipm frame
          · exfalso; exact hret_ne (by simpa using hnz)
        · dsimp only
          ipm have exists pa', exists sa', [pure hpok, hcp', hcu'', hdata'', hh2] from hyp hpostCp
          rcases hpok with ⟨hret0, hpa', hsa'⟩
          have ⟨hlt_cp, _⟩ := mergeMessage_suffix hmc
          have hmf_ok : VersionNegotiationPB.mergeField vnCur 4#32 wt_f restIn 99 =
              .ok ({ vnCur with chainParams := some cp' }, rest') := by
            subst hcp_init
            simp only [VersionNegotiationPB.mergeField,
              show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
              show (4#32 == 3#32) = false from rfl, beq_self_eq_true, ↓reduceIte,
              mergeOptMessage_ok hmc, Bind.bind, Except.bind]; rfl
          have ⟨hloop', hbud'⟩ :=
            sub_msg_ok_loopU protoPrefixStep_versionNegotiationPB_mergeField
              hgt hlt_dv hdk4 hmc hmf_ok hsc_cp hpa' hsa' hloop_eq hbud
          v5_ipm_do prog_steps_block
          v5_branch hnz
          · exfalso; simp [hret0] at hnz
          · ipm goal apply by wp_ds_vn_94 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              curM rest rest0 len curPhys curSlots vnFuel ih
              fr { vnCur with chainParams := some cp' } rest' pa' sa' v8''
              (by omega) (by omega) (hv8''_eq.trans hv8') hloop' hbud'
            dsimp only [VnLivePre]; ipm frame
            dsimp only [VersionNegotiationFlexOwn, OptChainParamsPBOwn, ChainParamsPBOwn, ptsToU32]
            ipm have [pure hcpb', hcp1', hcp2'] from hyp hcp'
            ipm goal exists pad; ipm goal split
            · exact ⟨add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x30) (by omega), hpad4⟩
            · rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + 0x178#64 by bv_omega,
                  show (ab 0 + 0x178#64) + 4#64 = ab 0 + 380#64 by bv_omega,
                  show (ab 0 + 0x178#64) + 8#64 = (ab 0 + 380#64) + 4#64 by bv_omega]
              ipm frame

private theorem wp_ds_vn_110
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk4 : decodeKey curIn = .ok ((4#32, wt_f), restIn))
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      110 (.int .w64 (keyVal &&& 7#64) :: vnB96Args ab sretPtr (BitVec.ofNat 64 (rest0.length - len.toNat)) v8') := by
  have hab0 := hab.1
  dsimp only [VnLivePre]
  ipm enter as [hu150, hcurIn', hdata', hvs, hvn, hch, hin, hu2c0, hsret, hh']
  dsimp only [VersionNegotiationFlexOwn]
  ipm have exists pad, [pure hpadp, hauth, hcp, hdir, hmin, hpadpt] from hyp hvn
  rcases hpadp with ⟨_, hpad4⟩
  have h178_a : (ab 0 + 0x160#64) + 0x18#64 = ab 0 + 0x178#64 := by bv_omega
  ipm have hcp consuming hcp by Entails.of_eq (congrArg (fun a => OptChainParamsPBOwn a .full vnCur.chainParams) h178_a)
  rcases hcpv : vnCur.chainParams with _ | cp0
  · dsimp only [OptChainParamsPBOwn, ptsToU32]
    ipm have exists cpTail, [pure hcpp, htag, htail8] from hyp hcp
    rcases hcpp with ⟨_, hcpTail8⟩
    v5_ipm_do prog_steps_block
    v5_branch hbit
    · exfalso; revert hbit; decide
    · v5_ipm_do (prog_enter; prog_pure_n 1; prog_isa_raw)
      ipm goal apply by wpOps_progStore_bupd
      ipm update [hu_178_8, hu_180_4] consuming [htag, htail8] by optChainParams_none_prep_bupd (ab 0) hcpTail8
      ipm update intro
      v5_ipm_do prog_steps_block
      have h178_sp : ptsTo (ab 0 + 0x178#64) .full (leBytes64 1#64) =
          (ptsTo (ab 0 + 0x178#64) .full (leBytes32 1#32) ∗
           ptsTo (ab 0 + 0x17c#64) .full (leBytes32 0#32)) := by
        have h := ptsTo_append (addr := ab 0 + 0x178#64) (dq := .full)
          (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32) (by decide)
        rw [length_leBytes32, show (ab 0 + 0x178#64) + BitVec.ofNat 64 4 = ab 0 + 0x17c#64 by bv_omega] at h
        exact h
      ipm goal apply by wp_ds_vn_93 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
        hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel ih
        hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le
        fr vnCur curIn restIn keyVal wt_f paIn saIn v8' hfuel hcurIn_le hgt hlt_dv hv8' hwt_tr8 hdk4
        hloop_eq hbud default pad hpad4 (by rw [hcpv]; rfl) (fun _ => hcpv)
      dsimp only [ChainParamsPBOwn, ptsToU32, Val.encodeLE]
      rw [show (ab 0 + 0x17c#64) + 4#64 = ab 0 + 0x180#64 by bv_omega]
      rw [hv8', h178_sp]
      ipm frame
  · have hlin : mode = .linear :=
      loopU_step_not_canon hgt hdk4 (by
        unfold vnStepCanon
        simp only [show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
          show (4#32 == 3#32) = false from rfl, beq_self_eq_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hcpv, Option.isNone_some, Bool.and_false]) hbud
    dsimp only [OptChainParamsPBOwn, ptsToU32]
    ipm have [pure hcpb, htag, hcp0, hcp1] from hyp hcp
    v5_ipm_do prog_steps_block
    v5_branch hbit
    · ipm goal apply by wp_ds_vn_93 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
        hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel ih
        hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le
        fr vnCur curIn restIn keyVal wt_f paIn saIn v8' hfuel hcurIn_le hgt hlt_dv hv8' hwt_tr8 hdk4
        hloop_eq hbud cp0 pad hpad4 (by rw [hcpv]; rfl) (fun hc => by rw [hlin] at hc; cases hc)
      dsimp only [ChainParamsPBOwn, ptsToU32]
      rw [show (ab 0 + 0x178#64) + 4#64 = ab 0 + 0x17c#64 by bv_omega,
          show (ab 0 + 0x178#64) + 8#64 = (ab 0 + 0x17c#64) + 4#64 by bv_omega]
      ipm frame
    · exfalso; revert hbit; decide

private theorem wp_ds_vn_113
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk1 : decodeKey curIn = .ok ((1#32, wt_f), restIn))
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      113 (.int .w64 (keyVal &&& 7#64) :: vnB96Args ab sretPtr (BitVec.ofNat 64 (rest0.length - len.toNat)) v8') := by
  have hab0 := hab.1
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrestIn_max : restIn.length ≤ deps.codec.maxWireLen := by omega
  have hstk := deps.calleeStackU_bounds
  have hbm_err_imp : ∀ e, mergeBytes wt_f restIn = .error e →
      VersionNegotiationPB.mergeField vnCur 1#32 wt_f restIn 99 = .error e := fun e hm => by
    simp only [VersionNegotiationPB.mergeField, beq_self_eq_true, ↓reduceIte, hm, Bind.bind, Except.bind]
  obtain ⟨hbm_p, hbm_s, hbm_can, hsc_bm⟩ :=
    bytes_step_budget_u deps.codec fr (nextF := false) hgt hdk1
      (by unfold vnStepCanon; simp only [beq_self_eq_true, ↓reduceIte]) hbud
  dsimp only [VnLivePre]
  ipm enter as [hu150, hcurIn', hdata', hvs, hvn, hch, hin, hu2c0, hsret, hh']
  dsimp only [VersionNegotiationFlexOwn]
  ipm have exists pad, [pure hpadp, hauth, hcp, hdir, hmin, hpadpt] from hyp hvn
  rcases hpadp with ⟨_, hpad4⟩
  have hbm_call := ds_call_bytesMerge (mcs := deps.calleeStackU)
    fr wt_f (ab 0 + 0x160#64) (ab 1) (ab 0 + 0x150#64) dataPtr dq vnCur.authKey bs restIn paIn saIn
    (bytesCostP mode deps.codec.bytesPhys wt_f restIn)
    (bytesCostS mode deps.codec.bytesSlots wt_f restIn) deps.codec.bytesStack hstk.2.2.2.1
    (sub_bytes_merge_u_ok deps.codec fr wt_f (ab 0 + 0x160#64) (ab 1) (ab 0 + 0x150#64)
      dataPtr dq vnCur.authKey bs restIn paIn saIn hrestIn_max hbm_can)
  let F113 : SepProp :=
    ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
    OptChainParamsPBOwn ((ab 0 + 0x160#64) + 0x18#64) .full vnCur.chainParams ∗
    ptsToU32 ((ab 0 + 0x160#64) + 0x24#64) .full vnCur.direction ∗
    ptsToU32 ((ab 0 + 0x160#64) + 0x28#64) .full vnCur.minVersion ∗
    ptsTo ((ab 0 + 0x160#64) + 0x2c#64) .full pad ∗
    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
    OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
    ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160
  ipm exit
  prog_enter; prog_pure_n 3
  prog_ext_call hbm_call with F113
  · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, F113]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hwt_tr8.symm, rfl, by bv_omega, Nat.lt_of_le_of_lt hrestIn_max hmax_lt, hbm_p, hbm_s⟩ Entails.rfl))
    sep_perm
  · intro rets
    dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    refine matchGprList_1_frame (rets := rets) fun retBm hrets => ?_
    subst hrets
    refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8'' hv8''_eq => by
        ipm enter as [hpostBm, [hu150, hvs, hcp, hdir, hmin, hpadpt, hch, hin, hu2c0, hsret]]
        rcases hmb : mergeBytes wt_f restIn with e | ⟨newBs, rest'⟩
        · dsimp only
          ipm have exists pa', exists sa', [pure hpe, hauth_own, h1_p, hu150_16, hdata'', herr, hh2] from hyp hpostBm
          rcases hpe with ⟨hpa', hsa'⟩
          ipm have [pure hret_ne, herr] consuming herr by
            err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)
          obtain ⟨hlin, eTop, hmm, hbp, hbs⟩ :=
            loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
              hdv0 hlen_le hgt hdk1 (hbm_err_imp e hmb) hloop_eq hbud
          clear hbm_can hsc_bm; subst hlin
          have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
          have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
          have ⟨hstep_p, hstep_s⟩ := loopBudgetU_has_step_lin hgt rfl hbud
          dsimp only [bytesCostP, bytesCostS] at hpa' hsa'
          have hnone : mergeLoopBin VersionNegotiationPB.mergeField
              (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 = none := by
            obtain ⟨f', hf'⟩ : ∃ f', curIn.length - (rest0.length - len.toNat) = f' + 1 :=
              ⟨curIn.length - (rest0.length - len.toNat) - 1, by omega⟩
            rw [hf', mergeLoopBin.eq_def]
            simp only [show ¬ (curIn.length ≤ rest0.length - len.toNat) by omega, ↓reduceIte,
              hdk1, Except.toOption, hbm_err_imp e hmb]
          rcases hbud with ⟨hbp_lin, hbs_lin⟩
          dsimp only [LoopBudget] at hbp_lin hbs_lin
          rw [hnone] at hbp_lin hbs_lin; dsimp only [mergePhysNeed, mergeSlotsNeed] at hbp_lin hbs_lin
          rw [hmm] at hbp_lin hbs_lin; dsimp only at hbp_lin hbs_lin
          have hmul_p : deps.codec.stepPhys ≤ deps.codec.stepPhys * curIn.length :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hmul_s : deps.codec.stepSlots ≤ deps.codec.stepSlots * curIn.length :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hpa'_err : 2 * prostErrStepPhys ≤ pa' := by
            have := hep_b.1; have := hsp_b.1; have := hsp_b.2.1; omega
          have hsa'_err : 2 * prostErrStepSlots ≤ sa' := by
            have := hes_b.1; have := hss_b.1; have := hss_b.2.1; omega
          have hpa'_rem : curPhys - (deps.codec.stepPhys * rest.length + 4 * deps.codec.errPhys) ≤
              pa' - 2 * prostErrStepPhys := by
            have := hep_b.1; have := hsp_b.2.1; omega
          have hsa'_rem : curSlots - (deps.codec.stepSlots * rest.length + 4 * deps.codec.errSlots) ≤
              sa' - 2 * prostErrStepSlots := by
            have := hes_b.1; have := hss_b.2.1; omega
          rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
          have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
          have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
          v5_ipm_do prog_steps_block
          v5_branch hcbz
          · exfalso; exact hret_ne (by simpa using hcbz)
          · v5_ipm_do prog_steps_block
            ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 170 _
              ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
            ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
            ipm update intro
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
              (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            ipm have hvec consuming [hdata'', hvs] by hreclose_vec
            ipm goal apply by wp_ds_vn_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 170 (by decide) curM vnCur
              retBm 0 pa' sa' rfl (by decide) (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
              hpa'_err hsa'_err
              (hp_eb (pa' - 2 * prostErrStepPhys) hpa'_rem)
              (hs_eb (sa' - 2 * prostErrStepSlots) hsa'_rem)
            rw [← hu160_m]; ipm frame
            dsimp only [VersionNegotiationPBOwn]
            ipm goal exists pad; ipm goal split
            · exact ⟨add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x30) (by omega), hpad4⟩
            · ipm frame!
        · dsimp only
          ipm have exists pa', exists sa', [pure hpok, hauth', hcur'', hdata'', hh2] from hyp hpostBm
          rcases hpok with ⟨hret0, hpa', hsa'⟩
          have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
          have hmf_ok : VersionNegotiationPB.mergeField vnCur 1#32 wt_f restIn 99 =
              .ok ({ vnCur with authKey := newBs }, rest') := by
            simp only [VersionNegotiationPB.mergeField, beq_self_eq_true, ↓reduceIte, hmb, Bind.bind, Except.bind]
          have ⟨hloop', hbud'⟩ :=
            bytes_step_ok_loopU deps.codec protoPrefixStep_versionNegotiationPB_mergeField
              hgt hlt_dv (Nat.le_of_lt hlt_mb) hdk1 hmf_ok hsc_bm hpa' hsa' hloop_eq hbud
          v5_ipm_do prog_steps_block
          v5_branch hcbz
          · ipm goal apply by wp_ds_vn_94 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              curM rest rest0 len curPhys curSlots vnFuel ih
              false { vnCur with authKey := newBs } rest' pa' sa' v8''
              (by omega) (by omega) (hv8''_eq.trans hv8') hloop' hbud'
            dsimp only [VnLivePre]; ipm frame
            dsimp only [VersionNegotiationFlexOwn, MaybeZeroCapByteVecOwn]
            ipm goal exists pad; ipm goal split
            · exact ⟨add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x30) (by omega), hpad4⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; ipm frame!
          · exfalso; exact hcbz (by simp [hret0])

set_option hygiene false in
local macro "vn_dk_err_close" hdk:term:max kNum:num tagW:term:max "[" payOpt:term:max* "]" : tactic => do
  if payOpt.size == 0 then
    `(tactic| (
      obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ := vn_dk_budget deps hdv0 hlen_le hgt hloop_eq hbud $hdk
      subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
      have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
      have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
      v5_ipm_do prog_steps_block
      ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 140 _
        ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
      ipm update [hu160, ha1] consuming [hu150, hcurIn'] by forget_sub_cursor ab dataPtr bs restIn
      ipm update intro
      ipm have hvec consuming [hdata', hvs] by hreclose_vec
      ipm have hvn_own consuming hvn by vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur
      ipm goal apply by wp_ds_140_empty deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnCur
        $tagW paIn saIn rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
        ⟨$kNum, by decide, by decide⟩ (by omega) (by omega) (hp_eb _ (by omega)) (hs_eb _ (by omega))
      ipm frame!))
  else
    let p := payOpt[0]!
    `(tactic| (
      obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ := vn_dk_budget deps hdv0 hlen_le hgt hloop_eq hbud $hdk
      subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
      have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
      have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
      ipm have [hu0, hu8, hud0, hu2f0] consuming hu2c0 by Entails.of_eq (uninit_2c0_split16_v5 (ab 0) $p)
      v5_ipm_do prog_steps_block
      ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 140 _
        ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
      ipm update [hu160, ha1] consuming [hu150, hcurIn'] by forget_sub_cursor ab dataPtr bs restIn
      ipm update intro
      ipm have hvec consuming [hdata', hvs] by hreclose_vec
      ipm have hvn_own consuming hvn by vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur
      ipm goal apply by wp_ds_140 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnCur
        $tagW (leBytes64 $p) paIn saIn rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm)
        hab hsret_b (by simp) ⟨$kNum, by decide, by decide⟩ (by omega) (by omega)
        (hp_eb _ (by omega)) (hs_eb _ (by omega))
      dsimp only [Val.encodeLE]; ipm frame!))

set_option hygiene false in
local macro "vn_dispatch" fn:ident "[" extra:term:max* "]" : tactic =>
  `(tactic| (
    ipm goal apply by $fn deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel ih
      hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le
      fr vnCur curIn restIn keyVal wt_f paIn saIn v8' hfuel hcurIn_le hgt hlt_dv hv8' $extra*
    dsimp only [VnLivePre]; ipm frame!))

private theorem wp_ds_vn_98
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hdv_k : decodeVarint curIn = .ok (keyVal, restIn))
    (hv8' : v8'.truncate 64 = 1#64)
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      98 (vnB96Args ab sretPtr (BitVec.ofNat 64 (rest0.length - len.toNat)) v8' ++ [.int .w64 keyVal]) := by
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlt_dv := decodeVarint_length_lt hdv_k
  dsimp only [VnLivePre]
  ipm enter as [hu150, hcurIn', hdata', hvs, hvn, hch, hin, hu2c0, hsret, hh']
  v5_ipm_do prog_steps_block
  v5_branch hhi32
  · vn_dk_err_close (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) 4 (0x8000000000000006#64 - 2#64) [keyVal]
  · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
    v5_ipm_do prog_steps_block
    v5_branch hwt6
    · have hge6 : 6 ≤ (keyVal &&& 7#64).toNat := by
        have h : (6#64 : BitVec 64) ≤ keyVal &&& 7#64 := BitVec.ule_iff_le.mp hwt6
        simpa [BitVec.le_def] using h
      vn_dk_err_close (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (by omega)) 3 0x8000000000000003#64 [(keyVal &&& 7#64)]
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := by
        have h : ¬ ((6#64 : BitVec 64) ≤ keyVal &&& 7#64) := fun hc => hwt6 (BitVec.ule_iff_le.mpr hc)
        have h' : ¬ (6 ≤ (keyVal &&& 7#64).toNat) := by simpa [BitVec.le_def] using h
        omega
      v5_ipm_do prog_steps_block
      v5_branch htag0
      · vn_dk_err_close (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)) 5 (0x8000000000000006#64 - 1#64) []
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by simpa using htag0
        obtain ⟨wt_f, hwt_tr8, hwt0, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        let tag : BitVec 32 := (keyVal.truncate 32) >>> 3
        have htag_norm : BitVec.setWidth 32 (BitVec.zeroExtend 64 tag) = tag := by
          dsimp only [tag]; bv_omega
        v5_ipm_do prog_steps_block
        v5_branch hgt2
        · v5_ipm_do prog_steps_block
          v5_branch ht3
          · have ht3_eq : tag = 3#32 := by simpa [tag] using ht3
            have hdk3 : decodeKey curIn = .ok ((3#32, wt_f), restIn) := by rw [← ht3_eq]; exact hdk
            vn_dispatch wp_ds_vn_115 [hwt0 hdk3 hloop_eq hbud]
          · have ht3_ne : tag ≠ 3#32 := by simpa [tag] using ht3
            v5_ipm_do prog_steps_block
            v5_branch ht4
            · have ht4_ne : tag ≠ 4#32 := by simpa [tag] using ht4
              have hgt2' : BitVec.slt 2#32 tag = true := by simpa [tag] using hgt2
              have ht1_ne : tag ≠ 1#32 := fun h => by rw [h] at hgt2'; revert hgt2'; decide
              have ht2_ne : tag ≠ 2#32 := fun h => by rw [h] at hgt2'; revert hgt2'; decide
              vn_dispatch wp_ds_vn_112 [hwt_tr8 hdk hloop_eq hbud ht1_ne ht2_ne ht3_ne ht4_ne]
            · have ht4_eq : tag = 4#32 := by simpa [tag] using ht4
              have hdk4 : decodeKey curIn = .ok ((4#32, wt_f), restIn) := by rw [← ht4_eq]; exact hdk
              vn_dispatch wp_ds_vn_110 [hwt_tr8 hdk4 hloop_eq hbud]
        · v5_ipm_do prog_steps_block
          v5_branch ht1
          · have ht1_eq : tag = 1#32 := by simpa [tag] using ht1
            have hdk1 : decodeKey curIn = .ok ((1#32, wt_f), restIn) := by rw [← ht1_eq]; exact hdk
            vn_dispatch wp_ds_vn_113 [hwt_tr8 hdk1 hloop_eq hbud]
          · have ht1_ne : tag ≠ 1#32 := by simpa [tag] using ht1
            v5_ipm_do prog_steps_block
            v5_branch ht2
            · have ht2_ne : tag ≠ 2#32 := by simpa [tag] using ht2
              have hle2 : BitVec.slt 2#32 tag = false := by simpa [tag] using hgt2
              have ht3_ne : tag ≠ 3#32 := fun h => by rw [h] at hle2; revert hle2; decide
              have ht4_ne : tag ≠ 4#32 := fun h => by rw [h] at hle2; revert hle2; decide
              vn_dispatch wp_ds_vn_112 [hwt_tr8 hdk hloop_eq hbud ht1_ne ht2_ne ht3_ne ht4_ne]
            · have ht2_eq : tag = 2#32 := by simpa [tag] using ht2
              have hdk2 : decodeKey curIn = .ok ((2#32, wt_f), restIn) := by rw [← ht2_eq]; exact hdk
              vn_dispatch wp_ds_vn_104 [hwt0 hdk2 hloop_eq hbud]

end VnInner

private theorem wp_ds_vn_loop (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest rest0 : List (BitVec 8)) (len : BitVec 64)
    (curPhys curSlots : Nat)
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hdk_top : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
    (hdv0 : decodeVarint rest = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ rest.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (vnFuel : Nat) (fr : Bool) (vnCur : VersionNegotiationPB) (curIn : List (BitVec 8))
      (paIn saIn : Nat) (v8 : BitVec 128),
      curIn.length - (rest0.length - len.toNat) ≤ vnFuel →
      curIn.length ≤ rest0.length →
      v8.truncate 64 = 1#64 →
      mergeLoopBin VersionNegotiationPB.mergeField
          (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
          rest0 (rest0.length - len.toNat) 99 =
        mergeLoopBin VersionNegotiationPB.mergeField
          (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 →
      LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
        deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
        curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
        fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn →
      VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur curIn paIn saIn ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
        96 (vnB96Args ab sretPtr (BitVec.ofNat 64 (rest0.length - len.toNat)) v8) := by
  intro vnFuel
  induction vnFuel using Nat.strong_induction_on with
  | ind vnFuel ih =>
    intro fr vnCur curIn paIn saIn v8 hfuel hcurIn_le hv8 hloop_eq hbud
    have hab0 := hab.1
    have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmax_lt := deps.codec.h_maxWireLen_lt
    have hbs_lt : bs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbs_max hmax_lt) (by decide)
    have hcurIn_lt64 : curIn.length < 2 ^ 64 := by omega
    have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
    have hstk := deps.calleeStackU_bounds
    have h158_addr : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by bv_omega
    have h190_addr : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by bv_omega
    have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by bv_omega
    dsimp only [VnLivePre]
    ipm enter as [hu150, hcur, hdata, hvs, hvn, hch, hin, hu2c0, hsret, hh]
    dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
    ipm have [pure hsub, [pure hbuf, h1, h150, h158]] from hyp hcur
    ipm have h158 consuming h158 by
      Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 curIn.length))) h158_addr)
    v5_ipm_do prog_steps_block
    have hcur_back : (ptsTo (ab 1) .full (leBytes64 (ab 0 + 0x150#64)) ∗
        ptsTo (ab 0 + 0x150#64) .full (leBytes64 (dataPtr + BitVec.ofNat 64 (bs.length - curIn.length))) ∗
        ptsTo (ab 0 + 0x158#64) .full (leBytes64 (BitVec.ofNat 64 curIn.length))) ⊢
        ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs curIn := by
      dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
      ipm enter as [a, b, c]; ipm goal split; · exact hsub
      · ipm goal split; · exact hbuf
        · rw [h158_addr]; ipm frame!
    ipm have hcur consuming [h1, h150, h158] by hcur_back
    v5_branch hls
    · -- B125: `curIn.length ≤ endLen`
      v5_ipm_do prog_steps_block
      v5_branch heq
      · -- `curIn.length == endLen`: exit VN loop -> `B123`!
        have heq_lim : curIn.length = rest0.length - len.toNat := by
          simpa [ofNat_eq_iff hcurIn_lt64 hlim_lt64] using heq
        have ⟨hmm, hpa_ok, hsa_ok⟩ :=
          loopU_exit_ok protoPrefixStep_versionNegotiationPB_mergeField hdv0 hlen_le heq_lim hloop_eq hbud
        have hcur_eq_drop : rest0.drop len.toNat = curIn := by
          rw [hr0_sub, List.drop_drop, hsub.2.2]; congr 1; omega
        rw [hcur_eq_drop] at hmm
        obtain ⟨hc_le_rest, hcur_sub_rest⟩ := mergeMessage_suffix hmm
        have hmf : PqRatchetState.mergeField curM 1#32 .lengthDelimited rest RECURSION_LIMIT =
            .ok ({ curM with versionNegotiation := some vnCur }, curIn) := by
          simp only [PqRatchetState.mergeField, RECURSION_LIMIT, show (1#32 == 1#32) = true from rfl,
            ↓reduceIte, mergeOptMessage_ok hmm, Bind.bind, Except.bind]
        have hbud_next := top_vn_exit_u hcur_ne hdk_top hrest_lt hcur_le
          (Nat.le_of_lt hc_le_rest) hmm hbud_top hpa_ok hsa_ok
        ipm have hvn_own consuming hvn by vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur
        rw [← heq_lim]
        ipm goal apply by wp_ds_123 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
          hB2 hreclose_vec hab hbs_ne hbs_lt hsret_b { curM with versionNegotiation := some vnCur }
          curIn paIn saIn v8 (by omega) (by omega) hsub.2.2
          (by dsimp only [pqMaxVecLen] at hvec_cur ⊢; omega)
          (by dsimp only [pqChainLinksLen] at hlinks_cur ⊢; omega)
          hv8 hbud_next (hloop_top.trans (topLoopBin_step_ok hcur_ne hdk_top hmf))
        ipm frame
        dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
        ipm goal split; · exact add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)
        · rw [h190_addr, h1e0_addr]; ipm frame!
      · -- `curIn.length < endLen`: EOF error -> `B126 -> B208 -> B140`
        have hle_lim : curIn.length ≤ rest0.length - len.toNat := by
          have h : BitVec.ofNat 64 curIn.length ≤ BitVec.ofNat 64 (rest0.length - len.toNat) := BitVec.ule_iff_le.mp hls
          simpa [ofNat_le_iff hcurIn_lt64 hlim_lt64] using h
        have hne_lim : curIn.length ≠ rest0.length - len.toNat := by
          simpa [ofNat_eq_iff hcurIn_lt64 hlim_lt64] using heq
        obtain ⟨hlin, e, hmm, _, _, _, _⟩ :=
          loopU_err_of_eof protoPrefixStep_versionNegotiationPB_mergeField hdv0 hlen_le hle_lim hne_lim hloop_eq hbud
        subst hlin
        have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
        have hnone : mergeLoopBin VersionNegotiationPB.mergeField
            (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 = none := by
          rw [mergeLoopBin.eq_def]; simp [hle_lim, beq_false_of_ne hne_lim]
        have ⟨hp4, hpa_rem⟩ := loopBudget_err4 hnone hbud.1
        have ⟨hs4, hsa_rem⟩ := loopBudget_err4 hnone hbud.2
        unfold mergePhysNeed at hpa_rem hsa_rem; rw [hmm] at hpa_rem hsa_rem; dsimp only at hpa_rem hsa_rem
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        v5_ipm_do prog_steps_block
        v5_ipm_do prog_steps_block
        ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 140 _
          ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
        ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs curIn
        ipm update intro
        ipm have hvec consuming [hdata, hvs] by hreclose_vec
        ipm have hvn_own consuming hvn by vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur
        ipm goal apply by wp_ds_140_empty deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnCur
          (0x8000000000000006#64 + 2#64)
          paIn saIn rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b ⟨8, by decide, by decide⟩
          (by omega) (by omega) (hp_eb _ (by omega)) (hs_eb _ (by omega))
        ipm frame!
    · -- B97: `endLen < curIn.length` -> decode key varint!
      have hgt : rest0.length - len.toNat < curIn.length := by
        have h : ¬ (BitVec.ofNat 64 curIn.length ≤ BitVec.ofNat 64 (rest0.length - len.toNat)) :=
          fun hc => hls (BitVec.ule_iff_le.mpr hc)
        have h' : ¬ (curIn.length ≤ rest0.length - len.toNat) := by
          simpa [ofNat_le_iff hcurIn_lt64 hlim_lt64] using h
        omega
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps.codec hgt hbud
      have hcurIn_max : curIn.length ≤ deps.codec.maxWireLen := by omega
      have hdv_call := ds_call_decodeVarint (mcs := deps.calleeStackU)
        (ab 1) (ab 0 + 0x150#64) dataPtr dq bs curIn paIn saIn
        deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack hstk.2.2.1
        (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs curIn paIn saIn hcurIn_max
          (loopBudgetU_decode_varint_ok_or_lin hgt hbud))
      let F97 : SepProp :=
        ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
        VersionNegotiationFlexOwn fr block (ab 0 + 0x160#64) vnCur ∗
        OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
        OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
        ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160
      ipm exit
      prog_enter; prog_pure_n 2
      prog_ext_call hdv_call with F97
      · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, F97]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by bv_omega, hdv_p, hdv_s⟩ Entails.rfl))
        sep_perm
      · intro rets
        dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
        refine matchGprList_2_frame (rets := rets) fun rFlag rVal hrets => ?_
        subst hrets
        refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8' hv8'_eq => by
              ipm enter as [hpostDv, [hu150, hvs, hvn, hch, hin, hu2c0, hsret]]
              rcases hdv_k : decodeVarint curIn with edv | ⟨keyVal, restIn⟩
              · dsimp only
                ipm have exists pa', exists sa', [pure hpdv, h1_p, hu150_16, hdata', herr, hh'] from hyp hpostDv
                rcases hpdv with ⟨hrFlag, hpa', hsa'⟩
                obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ :=
                  vn_dk_budget deps hdv0 hlen_le hgt hloop_eq hbud
                    (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption])
                subst hlin
                have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
                rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
                have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
                have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
                v5_ipm_do prog_steps_block
                v5_branch hbit1
                · ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 177 _
                    ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                  ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                  ipm update intro
                  have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
                    (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                  ipm have hvec consuming [hdata', hvs] by hreclose_vec
                  ipm have hvn_own consuming hvn by vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur
                  ipm goal apply by wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                    { curM with versionNegotiation := some vnCur } rVal 0 pa' sa' rfl (by decide)
                    (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b (by omega) (by omega)
                    (hp_eb _ (by omega)) (hs_eb _ (by omega))
                  rw [← hu160_m]; ipm frame
                  dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
                  ipm goal split; · exact add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)
                  · rw [h190_addr, h1e0_addr]; ipm frame!
                · exfalso; exact hbit1 (by simp [hrFlag])
              · dsimp only
                ipm have [pure hpdv, hcurIn', hdata', hh'] from hyp hpostDv
                rcases hpdv with ⟨hrFlag, hrVal⟩; subst rVal
                v5_ipm_do prog_steps_block
                v5_branch hbit1
                · exfalso; simp [hrFlag] at hbit1
                · ipm goal apply by wp_ds_vn_98 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                    hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel ih
                    hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le
                    fr vnCur curIn restIn keyVal paIn saIn v8' hfuel hcurIn_le hgt hdv_k
                    (hv8'_eq.trans hv8) hloop_eq hbud
                  dsimp only [VnLivePre]; ipm frame!

private theorem wp_ds_11 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (wt : WireType)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((1#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM (mode == .canon)
      (curM.versionNegotiation.getD default) rest curPhys curSlots ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      11 (.int .w64 (wt.toU32.setWidth 64) :: dsLoopArgs ab sretPtr v8) := by
  have hab0 := hab.1
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hstk := deps.calleeStackU_bounds
  dsimp only [VnLivePre]
  ipm enter as [hu150, hcur, hdata, hvs, hvn, hch, hin, hu2c0, hsret, hh]
  v5_ipm_do prog_steps_block
  v5_branch hwt2
  · -- `wt ≠ .lengthDelimited` -> `B147 -> B141 -> B177`
    have hwt_ne : wt ≠ .lengthDelimited := fun h => by subst h; revert hwt2; decide
    have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmc, _⟩ := top_vn_canon_peel hcur_ne hdk_top hbud_top
        cases wt <;> simp_all [mergeMsgCanon]
    subst hlin
    have hmm : mergeMessage VersionNegotiationPB.mergeField wt (curM.versionNegotiation.getD default) rest 100 =
        .error (.unexpectedWireType .lengthDelimited wt) := by
      cases wt <;> simp_all [mergeMessage, checkWireType, Bind.bind, Except.bind]
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
    have ⟨hp_sub, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
    have ⟨hs_sub, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
    ipm have [hu0, hu8_2, hua, hu2f0] consuming hu2c0 by Entails.of_eq (uninit_2c0_split_w16_v5 (ab 0))
    v5_ipm_do prog_steps_block
    let b0 : BitVec 8 := (wt.toU32.setWidth 64).truncate 8
    let initBs := leBytes64 0x8000000000000006#64 ++ [b0, 2#8]
    have hinit_len : initBs.length = 10 := by simp [initBs]
    have hjoin : (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 0x8000000000000006#64) ∗
        ptsTo (ab 0 + 0x2c8#64) .full [b0, 2#8]) =
        ptsTo (ab 0 + 0x2c0#64) .full initBs := by
      have h := (ptsTo_append (addr := ab 0 + 0x2c0#64) (dq := .full)
        (bs1 := leBytes64 0x8000000000000006#64) (bs2 := [b0, 2#8]) (by simp)).symm
      rwa [length_leBytes64, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by bv_omega] at h
    have hkind6 : ∃ k : Nat, k < 11 ∧ initBs.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) := by
      refine ⟨6, by decide, ?_⟩; dsimp only [initBs]
      rw [List.take_append_of_le_length (by rw [length_leBytes64]),
          List.take_of_length_le (by rw [length_leBytes64])]; rfl
    ipm goal apply by dsWp_bupd_of_pures_call deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 141 _
      ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
    ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs rest
    ipm update intro
    ipm have hvec consuming [hdata, hvs] by hreclose_vec
    ipm have hvn_own consuming hvn by vnFlexOwn_to_vnOwn false block (ab 0 + 0x160#64) (curM.versionNegotiation.getD default)
    ipm goal apply by wp_ds_141 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM
      (curM.versionNegotiation.getD default) initBs curPhys curSlots rfl
      (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
      (by omega) (by omega) hkind6 (by omega) (by omega) (hp_eb _ (by omega)) (hs_eb _ (by omega))
    rw [← hjoin, hinit_len, show 0x2c0 + 10 = 0x2ca from rfl, show (48 - 10 : Nat) = 38 from rfl]
    dsimp only [b0, Val.encodeLE]
    rw [← leBytes16_insert8_2 (wt.toU32.setWidth 64)]
    ipm frame!
  · -- `wt = .lengthDelimited`: `B12` calls `decode_varint` for length
    have hwt_ld : wt = .lengthDelimited := by cases wt <;> simp_all [WireType.toU32]
    subst hwt_ld
    have ⟨hp_ent, hs_ent, hdv_ok, hcan_info⟩ :
        msgPhysNeedU mode VersionNegotiationPB.mergeField vnStepCanon deps.codec.stepPhys deps.codec.errPhys 3
          .lengthDelimited (mode == .canon) (curM.versionNegotiation.getD default) rest 100 ≤ curPhys ∧
        msgSlotsNeedU mode VersionNegotiationPB.mergeField vnStepCanon deps.codec.stepSlots deps.codec.errSlots 3
          .lengthDelimited (mode == .canon) (curM.versionNegotiation.getD default) rest 100 ≤ curSlots ∧
        (mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r)) ∧
        (mode = .canon →
          (mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon .lengthDelimited (mode == .canon)
            (curM.versionNegotiation.getD default) rest 100).isSome = true) := by
      cases mode with
      | linear =>
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        have ⟨hp_sub, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have ⟨hs_sub, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        dsimp only [msgPhysNeedU, msgSlotsNeedU]
        exact ⟨Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega),
          Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega),
          Or.inl rfl, fun h => nomatch h⟩
      | canon =>
        obtain ⟨hvn0, _, _, subP, subS, rp, rs, _, _, _, _, hmc, _, _, _, _, hcp, hcs⟩ :=
          top_vn_canon_peel hcur_ne hdk_top hbud_top
        rw [hvn0, Option.getD_none]
        dsimp only [msgPhysNeedU, msgSlotsNeedU]
        rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc]; dsimp only
        exact ⟨by omega, by omega, entry_dv_ok_or_lin (fun _ => by rw [hmc]; rfl), fun _ => rfl⟩
    have hdv_p : deps.codec.varintPhys ≤ curPhys := by
      cases mode with
      | linear =>
        rcases hbud_top with ⟨hp_need, _, hp_cur, _⟩
        have ⟨hp_sub, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have := deps.codec.errPhys_bounds; omega
      | canon => rw [(deps.codec.h_canon_varint rfl).1]; exact Nat.zero_le _
    have hdv_s : deps.codec.varintSlots ≤ curSlots := by
      cases mode with
      | linear =>
        rcases hbud_top with ⟨_, hs_need, _, hs_cur⟩
        have ⟨hs_sub, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        have := deps.codec.errSlots_bounds; omega
      | canon => rw [(deps.codec.h_canon_varint rfl).2]; exact Nat.zero_le _
    have hdv_call := ds_call_decodeVarint (mcs := deps.calleeStackU)
      (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest curPhys curSlots
      deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack hstk.2.2.1
      (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest curPhys curSlots hrest_max hdv_ok)
    let F12 : SepProp :=
      ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
      VersionNegotiationFlexOwn (mode == .canon) block (ab 0 + 0x160#64) (curM.versionNegotiation.getD default) ∗
      OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
      OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160
    ipm exit
    prog_enter; prog_pure_n 2
    prog_ext_call hdv_call with F12
    · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, F12]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by bv_omega, hdv_p, hdv_s⟩ Entails.rfl))
      sep_perm
    · intro rets
      dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
      refine matchGprList_2_frame (rets := rets) fun rFlag rVal hrets => ?_
      subst hrets
      refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8' hv8'_eq => by
            ipm enter as [hpostDv, [hu150, hvs, hvn, hch, hin, hu2c0, hsret]]
            rcases hdv0 : decodeVarint rest with edv | ⟨len, rest0⟩
            · dsimp only
              ipm have exists pa', exists sa', [pure hpDv, h1_p, hu150_16, hdata', herr, hh'] from hyp hpostDv
              rcases hpDv with ⟨hrFlag, hpa', hsa'⟩
              ipm have [pure hrVal_ne, herr] consuming herr by
                err_ptr_ne_zero (block := block) (errPtr := rVal) (k := 0)
              have hlin : mode = .linear := entry_err_dv_is_linear hdv0 hcan_info
              subst hlin
              have hmm : mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
                  (curM.versionNegotiation.getD default) rest 100 = .error edv := by
                unfold mergeMessage; simp [checkWireType, hdv0, Bind.bind, Except.bind]
              have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
              rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
              have ⟨hp_sub, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
              have ⟨hs_sub, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
              v5_ipm_do prog_steps_block
              v5_branch hbz
              · exfalso; simp [hrFlag] at hbz
              · v5_ipm_do prog_steps_block
                v5_branch hcbz
                · exfalso; exact hrVal_ne (by simpa using hcbz)
                · v5_ipm_do prog_steps_block
                  ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 177 _
                    ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                  ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                  ipm update intro
                  have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
                    (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                  ipm have hvec consuming [hdata', hvs] by hreclose_vec
                  ipm have hvn_own consuming hvn by vnFlexOwn_to_vnOwn false block (ab 0 + 0x160#64) (curM.versionNegotiation.getD default)
                  ipm goal apply by wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                    { curM with versionNegotiation := some (curM.versionNegotiation.getD default) } rVal 0
                    pa' sa' rfl (by decide) (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
                    (by omega) (by omega) (hp_eb _ (by omega)) (hs_eb _ (by omega))
                  rw [← hu160_m]; ipm frame
                  dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
                  ipm goal split; · exact add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)
                  · rw [show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 by bv_omega,
                        show (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 by bv_omega]
                    ipm frame!
            · dsimp only
              ipm have [pure hpDv, hcur0, hdata', hh'] from hyp hpostDv
              rcases hpDv with ⟨hrFlag, hrVal⟩; subst rVal
              have hlt0 := decodeVarint_length_lt hdv0
              have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
              v5_ipm_do prog_steps_block
              v5_branch hbz
              · -- `B91`: load `rest0.length` from `ab 0 + 0x158`, check `len ≤ rest0.length`
                dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
                ipm have [pure hsub0, [pure hbuf0, h1, h150, h158]] from hyp hcur0
                have h158_addr : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by bv_omega
                ipm have h158 consuming h158 by
                  Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 rest0.length))) h158_addr)
                v5_ipm_do prog_steps_block
                have hcur0_back : (ptsTo (ab 1) .full (leBytes64 (ab 0 + 0x150#64)) ∗
                    ptsTo (ab 0 + 0x150#64) .full (leBytes64 (dataPtr + BitVec.ofNat 64 (bs.length - rest0.length))) ∗
                    ptsTo (ab 0 + 0x158#64) .full (leBytes64 (BitVec.ofNat 64 rest0.length))) ⊢
                    ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest0 := by
                  dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
                  ipm enter as [a, b, c]; ipm goal split; · exact hsub0
                  · ipm goal split; · exact hbuf0
                    · rw [h158_addr]; ipm frame!
                ipm have hcur0 consuming [h1, h150, h158] by hcur0_back
                v5_branch hcs
                · -- `len ≤ rest0.length`: enter `B96` VN inner loop!
                  have hlen_le : len.toNat ≤ rest0.length := by
                    have h : len ≤ BitVec.ofNat 64 rest0.length := BitVec.ule_iff_le.mp hcs
                    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h; exact h
                  have hsub_bv : BitVec.ofNat 64 rest0.length - len = BitVec.ofNat 64 (rest0.length - len.toNat) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64]; exact hlen_le),
                        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64, Nat.mod_eq_of_lt (by omega)]
                  rw [hsub_bv]
                  have hbud_init := loopBudgetU_init (mode := mode) (sc := vnStepCanon)
                    (Cp := deps.codec.stepPhys) (Ep := deps.codec.errPhys)
                    (Cs := deps.codec.stepSlots) (Es := deps.codec.errSlots) (k := 3) (depth' := 99)
                    protoPrefixStep_versionNegotiationPB_mergeField hdv0 hlen_le hcan_info hp_ent hs_ent
                  ipm goal apply by wp_ds_vn_loop deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                    fuel hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots
                    hrest_fuel hrest_lt hcur_le hvec_cur hlinks_cur hdk_top hbud_top hloop_top
                    hdv0 hsub0.2.2 (Nat.le_of_lt hlt0) hlen_le
                    (rest0.length - (rest0.length - len.toNat)) (mode == .canon)
                    (curM.versionNegotiation.getD default) rest0 curPhys curSlots v8'
                    (Nat.le_refl _) (Nat.le_refl _) (hv8'_eq.trans hv8) rfl hbud_init
                  dsimp only [VnLivePre]; ipm frame!
                · -- `rest0.length < len`: buffer underflow -> `B92 -> B169 -> B140`
                  have hlen_gt : rest0.length < len.toNat := by
                    have h : ¬ (len ≤ BitVec.ofNat 64 rest0.length) := fun hc => hcs (BitVec.ule_iff_le.mpr hc)
                    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h; omega
                  have hlin : mode = .linear := entry_err_len_is_linear hdv0 hlen_gt hcan_info
                  subst hlin
                  have hmm : mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
                      (curM.versionNegotiation.getD default) rest 100 = .error .bufferUnderflow := by
                    unfold mergeMessage
                    simp only [checkWireType, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv0,
                      Bind.bind, Except.bind, takeExact_err_of_lt len.toNat rest0 hlen_gt]
                  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
                  rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
                  have ⟨hp_sub, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
                  have ⟨hs_sub, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
                  v5_ipm_do prog_steps_block
                  v5_ipm_do prog_steps_block
                  ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 140 _
                    ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                  ipm update [hu160, ha1] consuming [hu150, hcur0] by forget_sub_cursor ab dataPtr bs rest0
                  ipm update intro
                  ipm have hvec consuming [hdata', hvs] by hreclose_vec
                  ipm have hvn_own consuming hvn by vnFlexOwn_to_vnOwn false block (ab 0 + 0x160#64) (curM.versionNegotiation.getD default)
                  ipm goal apply by wp_ds_140_empty deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM
                    (curM.versionNegotiation.getD default) 0x8000000000000007#64 curPhys curSlots rfl
                    (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
                    ⟨7, by decide, by decide⟩ (by omega) (by omega) (hp_eb _ (by omega)) (hs_eb _ (by omega))
                  ipm frame!
              · exfalso; exact hbz (by simp [hrFlag])

/-- Verified V5 proof of Tag 1 (`B9..B14, B91..B120, ...`, `PqRatchetState.mergeField curM 1#32 wt rest 100`). -/
public theorem wp_ds_9 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (wt : WireType)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((1#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      9 (.int .w64 (wt.toU32.setWidth 64) :: dsLoopArgs ab sretPtr v8) := by
  have hab0 := hab.1
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h160_30 : (ab 0 + 0x160#64).toNat + 0x30 ≤ 2 ^ 64 := add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x30) (by omega)
  ipm enter as [hu150, hcur, hdata, hvs, hpq, hu2c0, hsret, hh]
  dsimp only [PqRatchetStatePBOwn]
  ipm have [pure hpqb, hvn, hch, hin] from hyp hpq
  have h190_a : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by bv_omega
  have h1e0_a : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by bv_omega
  ipm have hch consuming hch by Entails.of_eq (congrArg (fun a => OptChainPBOwn block a .full curM.chain) h190_a)
  ipm have hin consuming hin by Entails.of_eq (congrArg (fun a => OptPqRatchetInnerPBOwn block a .full curM.inner) h1e0_a)
  rcases hvn_eq : curM.versionNegotiation with _ | vn
  · -- `curM.versionNegotiation = none`: `B9 -> B10 -> B11`
    dsimp only [OptVersionNegotiationPBOwn, ptsToU64]
    ipm have exists tail40, [pure ht40, hvn0, hvn8] from hyp hvn
    rcases ht40 with ⟨_, htail40⟩
    v5_ipm_do prog_steps_block
    v5_branch hne1
    · exfalso; simp only [vecNoneNicheWord] at hne1; revert hne1; decide
    · ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 10 _
        ⟨_, [(_, _), (_, _)], _, _, _, _, _, rfl⟩
      ipm update [hu0, hu8, hu170, hu178, hcpT, hu184, hu188, hpadpt] consuming [hvn0, hvn8] by
        optVn_none_prep_bupd (ab 0) htail40
      ipm update intro
      ipm exit
      prog_steps_block
      ipm enter as [h184, h178, h188, h170, h8, h0, _, [[[[[[[[[[hu150, hcur0], hdata], hvs], hu2c0], hsret], hh], hch], hin], hcur], hpadpt]]
      have hvn_def : curM.versionNegotiation.getD default =
          { authKey := [], chainParams := none, direction := 0#32, minVersion := 0#32 } := by rw [hvn_eq]; rfl
      ipm goal apply by wp_ds_11 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell fuel
        hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt curPhys curSlots v8
        hrest_fuel hrest_lt hcur_le hvec_cur hlinks_cur hv8 hdk_top hbud_top hloop_top
      dsimp only [VnLivePre]; ipm frame
      rw [hvn_def]
      dsimp only [VersionNegotiationFlexOwn, OptChainParamsPBOwn, ptsToU32, Val.encodeLE]
      ipm goal exists (tail40.drop 36); ipm goal split; · exact ⟨h160_30, by simp [htail40]⟩
      · ipm goal split left [h0, h8, h170]
        · ipm goal apply by maybeZeroCapByteVec_of_words (mode == .canon) block (ab 0 + 0x160#64) 1#64 (by omega) (by decide)
          dsimp only [ptsToU64]
          rw [show (ab 0 + 0x160#64) + 0x10#64 = ab 0 + 0x170#64 by bv_omega]
          ipm frame!
        · rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + 0x178#64 by bv_omega,
              show (ab 0 + 0x178#64) + 4#64 = ab 0 + 0x17c#64 by bv_omega,
              show (ab 0 + 0x160#64) + 0x24#64 = ab 0 + 0x184#64 by bv_omega,
              show (ab 0 + 0x160#64) + 0x28#64 = ab 0 + 0x188#64 by bv_omega,
              show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + 0x18c#64 by bv_omega]
          ipm goal split left [h178, hcur]
          · ipm goal exists ((tail40.drop 20).take 8); ipm goal split
            · exact ⟨add_bnd_v5 (p := ab 0) (off := 0x178) (sz := 12) (by omega), by simp [htail40]⟩
            · ipm frame!
          · ipm frame!
  · -- `curM.versionNegotiation = some vn`: `B9 -> B11`
    have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        have hnone := (top_vn_canon_peel hcur_ne hdk_top hbud_top).1
        rw [hvn_eq] at hnone; cases hnone
    subst hlin
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn, SpqrByteVecOwn, ptsToU64]
    ipm have exists pad, [pure hpadp, hvec0, hcp, hdir, hmin, hpadpt] from hyp hvn
    ipm have exists cap, exists bufPtr, [pure hvecp, hv0, hv1, hv2, hbuf] from hyp hvec0
    rcases hvecp with ⟨h24, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩
    v5_ipm_do prog_steps_block
    v5_branch hne1
    · have hvn_some : curM.versionNegotiation.getD default = vn := by rw [hvn_eq]; rfl
      ipm goal apply by wp_ds_11 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell fuel
        hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt curPhys curSlots v8
        hrest_fuel hrest_lt hcur_le hvec_cur hlinks_cur hv8 hdk_top hbud_top hloop_top
      dsimp only [VnLivePre]; ipm frame
      rw [hvn_some, show (BudgetMode.linear == BudgetMode.canon) = false from rfl, vnFlexOwn_false]
      dsimp only [VersionNegotiationPBOwn, SpqrByteVecOwn, ptsToU64]
      ipm goal exists pad; ipm goal split; · exact hpadp
      · ipm goal split right [hcp, hdir, hmin, hpadpt]
        · ipm goal exists cap; ipm goal exists bufPtr; ipm goal split
          · exact ⟨h24, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩
          · ipm frame
        · ipm frame!
    · exfalso; exact cap_add_one_ne_zero hcap_lt (by simpa using hne1)

end Tag3AndVN

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN
