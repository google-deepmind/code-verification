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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DecodeStateDecomp
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase

/-!
# SPQR v1.6.0 Inlined `ChainPB::merge` Loop & Tag 2 Step (`ProtoDecodeStateChain`)

ProofLib V5 (`wpBlockTerm` + `ProofLib.Arm64.V5` + modern `ipm`) proof of Tag 2
(`PqRatchetState.mergeField curM 2#32 wt rest 100`, inlined `ChainPB::merge` at `depth = 99`)
inside `_RNvCs9vWyNfiRYgx_4spqr12decode_state`: blocks `B15..B20`, `B29..B38`, `B44..B67`,
`B86..B87`, `B127`. Delegates Tag 3 (`Chain.links`) and all `Chain` error funnels to
`ProtoDecodeStateChainEpoch`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_frame_l bupd_frame_r bupd_intro length_leBytes64 length_leBytes32
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps wpTerm wpBlockStep wpBlockTerm)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open GeneratedLean.VDec.SpqrV5DecodeStateDecomp (spqrDecodeState_l2)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ChainEpochPB ChainPB PqRatchetState spqrDecodeState)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey skipField mergeBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptVersionNegotiationPBOwn
  OptChainPBOwn OptChainParamsPBOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word PqRatchetStatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  ChainParamsPBOwn ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
  mergePhysNeed mergeSlotsNeed
  decodeVarint_suffix skipField_suffix mergeBytes_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (
  wt_not_lt6 wt_lt6 ofNat_eq_iff err_ptr_ne_zero cap_add_one_ne_zero
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (
  mergeOptMessage_ok mergeOptMessage_err
  mergeInt32_ne mergeInt32_err mergeInt32_ok
  mergeUint64_ne mergeUint64_err mergeUint64_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf (merge_chain_params_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU bytesCostP bytesCostS
  MaybeZeroCapByteVecOwn msgCanon_entry_props
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok sub_message_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chainParamsStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDepsU TopLoopBudgetU pqMaxVecLen pqChainLinksLen
  spqrDecodeState_err_of_loopBin topLoopBin_err_of_field topLoopBin_step_ok
  topLoopBudgetU_step_peel
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (
  dsExt dsProg DsAllocaOk dsAllocaOk_1312 dsPost DsWp dsLoopArgs
  ptsToUninit_split_len ptsTo_u64_to_uninit add_bnd_v5
  wpOps_progStore_bupd wpOps_progLoad_bupd
  ds_call_decodeVarint ds_call_skipField ds_call_bytesMerge ds_call_subMessageMerge
  forget_sub_cursor DsB2Cont wp_ds_123 wp_ds_167
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (
  u_split0 u_split pts_split_at pts_join0 bupd_uninit_pts
  top_linear_slack sub_len_bv
  ChainFlexOwn chainFlexOwn_to_own chainPBOwn_to_flex_false
  chainFlex_default_of_writes chainParams_init_of_d8_wzr chainPB_expose_cap
  chainFlex_lens_direction chainFlex_lens_currentEpoch chainFlex_lens_sendEpoch
  chainFlex_lens_nextRoot chainFlex_lens_params
  subCursor_expose_len sub_cursor_eq_drop and7_eq2_iff_truncate8
  protoPrefixStep_chainPB_mergeField
  mergeMessage_err_of_wt mergeMessage_err_of_dv mergeMessage_err_of_underflow
  mergeMessage_err_of_eof mergeMessage_ok_of_exit mergeMessage_err_of_dk
  mergeMessage_err_of_field mergeLoopBin_step_ok
  top_chain_canon_peel ChLoopBudgetU chLoopBudgetU_enter chLoopBudgetU_exit
  chLoopBudgetU_lin_of_eof chLoopBudgetU_has_varint chLoopBudgetU_lin_of_dk_err
  chLoopBudgetU_lin_of_skip chLoopBudgetU_lin_of_field_err
  chLoopBudgetU_varint_field_has_dv chLoopBudgetU_varint_advance
  chLoopBudgetU_bytes_step chLoopBudgetU_bytes_advance
  chLoopBudgetU_params_step chLoopBudgetU_params_advance chLoopBudgetU_links_enter
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch (
  ChErrPre ChLivePre dsChainLoopArgs dsEpBaseArgs ChainB30Cont pq_reclose_chain_flex
  wp_ds_128 wp_ds_142 wp_ds_143 wp_ds_144 wp_ds_145 wp_ds_164
  wp_ds_chain_push wp_ds_chain_wt0 wp_ds_39
)

/-! ## 1. Pure Helpers, V5 Branch / `bupd` Utilities, & View-Shifts -/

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

/-- Generic `|==>` elimination for any `DsWp` block starting with pure ops followed by `.store`. -/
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

/-- Generic `|==>` elimination for any `DsWp` block consisting of pure ops + `br target` where `target` starts with pure ops + `.store`. -/
private theorem dsWp_bupd_of_pures_br_store {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (bid tgt : Nat) (args : List Val)
    (hBlk : ∃ ps, ∃ pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId), ∃ brArgs,
      spqrDecodeState_l2.blocks[bid]? =
      some { params := ps, ops := pures.map (fun x => .pure x.1 x.2), term := .br tgt brArgs })
    (hTgt : ∃ ps, ∃ pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId), ∃ w av vv rest t,
      spqrDecodeState_l2.blocks[tgt]? =
      some { params := ps, ops := pures.map (fun x => .pure x.1 x.2) ++ .store w av vv :: rest, term := t }) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  rcases hBlk with ⟨ps, pures, brArgs, hEq⟩
  rw [hEq, A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  rw [show pures.map (fun x => ProofLib.V4.Op.pure x.1 x.2) = pures.map (fun x => .pure x.1 x.2) ++ [] by simp]
  refine wpOps_pures_bupd pures fun env' => ?_
  dsimp only [wpOps, wpTerm]
  exact dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab tgt _ hTgt

private theorem dsWp_bupd_165 :
    ∃ ps, ∃ pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId), ∃ w av vv rest t,
      spqrDecodeState_l2.blocks[165]? =
      some { params := ps, ops := pures.map (fun x => .pure x.1 x.2) ++ .store w av vv :: rest, term := t } :=
  ⟨_, [(_, _)], _, _, _, _, _, rfl⟩

private theorem leBytes128_zero_eq :
    leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by
  decide

private theorem optChain_none_prep_bupd (ab0 : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 72) :
    (ptsTo (ab0 + 0x190#64) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (0x190 + 8)) .full tail) ⊢
      |==> (ptsToUninit (ab0 + 0x190#64) 8 ∗
        ptsToUninit (ab0 + 0x198#64) 8 ∗
        ptsToUninit (ab0 + 0x1a0#64) 16 ∗
        ptsToUninit (ab0 + 0x1b0#64) 8 ∗
        ptsToUninit (ab0 + 0x1b8#64) 8 ∗
        ptsToUninit (ab0 + 0x1c0#64) 16 ∗
        ptsToUninit (ab0 + 0x1d0#64) 4 ∗
        ptsTo (ab0 + 0x1d4#64) .full ((tail.drop 60).take 8) ∗
        ptsToUninit (ab0 + 0x1dc#64) 4) := by
  let ptr := ab0 + 0x190#64
  have ha8 : ab0 + BitVec.ofNat 64 (0x190 + 8) = ptr + 8#64 := by
    dsimp only [ptr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha8, pts_split_at (ptr + 8#64) 60 tail (by omega),
      show (ptr + 8#64) + BitVec.ofNat 64 60 = ptr + 0x44#64 by rw [BitVec.add_assoc]; rfl,
      pts_split_at (ptr + 0x44#64) 8 (tail.drop 60) (by simp [htail]) (by simp [htail]),
      show (ptr + 0x44#64) + BitVec.ofNat 64 8 = ptr + 0x4c#64 by rw [BitVec.add_assoc]; rfl,
      ← sepConj_assoc]
  rw [pts_join0 ptr 8 _ _ (length_leBytes64 _) (by simp [htail])]
  have hb1 : ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 60) ⊢ |==> ptsToUninit ptr 68 :=
    bupd_uninit_pts ptr _ 68 (by simp [htail])
  have hb2 : ptsTo (ptr + 0x4c#64) .full ((tail.drop 60).drop 8) ⊢ |==> ptsToUninit (ptr + 0x4c#64) 4 :=
    bupd_uninit_pts _ _ 4 (by simp [htail])
  have hcomb : (ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 60) ∗
      ptsTo (ptr + 0x44#64) .full ((tail.drop 60).take 8) ∗
      ptsTo (ptr + 0x4c#64) .full ((tail.drop 60).drop 8)) ⊢
      |==> (ptsToUninit ptr 68 ∗ ptsTo (ptr + 0x44#64) .full ((tail.drop 60).take 8) ∗
        ptsToUninit (ptr + 0x4c#64) 4) := by
    ipm enter as [h1, h2, h3]
    ipm update hu68 consuming h1 by hb1
    ipm update hu4 consuming h3 by hb2
    ipm update intro; ipm frame!
  refine Entails.trans hcomb (bupd_mono ?_)
  rw [u_split0 ptr 8 60 68, u_split ptr 8 8 52 60, u_split ptr 0x10 16 36 52,
      u_split ptr 0x20 8 28 36, u_split ptr 0x28 8 20 28, u_split ptr 0x30 16 4 20]
  dsimp only [ptr]
  rw [show (ab0 + 0x190#64) + 8#64 = ab0 + 0x198#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x10#64 = ab0 + 0x1a0#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x20#64 = ab0 + 0x1b0#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x28#64 = ab0 + 0x1b8#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x30#64 = ab0 + 0x1c0#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x40#64 = ab0 + 0x1d0#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x44#64 = ab0 + 0x1d4#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x4c#64 = ab0 + 0x1dc#64 by bv_omega]
  ipm enter as [[h0, [h1, [h2, [h3, [h4, [h5, h6]]]]]], [h7, h8]]; ipm frame!

private theorem chainFlex_default_of_b16 (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ab0 : BitVec 64) {tail8 : List (BitVec 8)}
    (hb : (ab0 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64) (htail8 : tail8.length = 8) :
    (ptsTo (ab0 + 0x190#64) .full (leBytes64 0#64) ∗
     ptsTo (ab0 + 0x198#64) .full (leBytes64 8#64) ∗
     ptsTo (ab0 + 0x1a0#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 0x1b0#64) .full (leBytes64 1#64) ∗
     ptsTo (ab0 + 0x1b8#64) .full (leBytes64 0#64) ∗
     ptsTo (ab0 + 0x1c0#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 0x1d0#64) .full (leBytes32 0#32) ∗
     ptsTo (ab0 + 0x1d4#64) .full tail8 ∗
     ptsTo (ab0 + 0x1dc#64) .full (leBytes32 0#32)) ⊢
    ChainFlexOwn exactCap fr block (ab0 + 0x190#64) default := by
  have h := chainFlex_default_of_writes exactCap fr block (ab0 + 0x190#64) hb htail8
  have j0 := (pts_join0 (ab0 + 0x190#64) 8 (leBytes64 0#64) (leBytes64 8#64) (length_leBytes64 _) (by decide)).symm
  rw [show (ab0 + 0x190#64) + 8#64 = ab0 + 0x198#64 by bv_omega] at j0
  rw [show (ab0 + 0x190#64) + 0x10#64 = ab0 + 0x1a0#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x20#64 = ab0 + 0x1b0#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x28#64 = ab0 + 0x1b8#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x30#64 = ab0 + 0x1c0#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x40#64 = ab0 + 0x1d0#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x44#64 = ab0 + 0x1d4#64 by bv_omega,
      show (ab0 + 0x190#64) + 0x4c#64 = ab0 + 0x1dc#64 by bv_omega,
      ← leBytes128_zero_eq, j0] at h
  simpa only [sepConj_assoc] using h

private theorem optChainParams_none_prep_bupd (ab0 : BitVec 64) {tail8 : List (BitVec 8)}
    (htail8 : tail8.length = 8) :
    (ptsTo (ab0 + 0x1d0#64) .full (leBytes32 0#32) ∗
     ptsTo (ab0 + 0x1d4#64) .full tail8) ⊢
      |==> (ptsToUninit (ab0 + 0x1d0#64) 8 ∗ ptsToUninit (ab0 + 0x1d8#64) 4) := by
  have ha4 : ab0 + 0x1d4#64 = (ab0 + 0x1d0#64) + 4#64 := by bv_omega
  have ha8 : (ab0 + 0x1d0#64) + 8#64 = ab0 + 0x1d8#64 := by bv_omega
  rw [ha4, pts_join0 (ab0 + 0x1d0#64) 4 _ _ (length_leBytes32 _) (by simp [htail8]),
      ← ha8, ← u_split0 (ab0 + 0x1d0#64) 8 4 12]
  exact bupd_uninit_pts (ab0 + 0x1d0#64) _ 12 (by simp [htail8])

private theorem optChainParams_none_open (ab0 : BitVec 64) :
    OptChainParamsPBOwn (ab0 + 0x1d0#64) .full none ⊢
      ∃ₛ tail8 : List (BitVec 8),
        ⌜(ab0 + 0x1d0#64).toNat + 12 ≤ 2 ^ 64 ∧ tail8.length = 8⌝ ∗
        ptsTo (ab0 + 0x1d0#64) .full (leBytes32 0#32) ∗
        ptsTo (ab0 + 0x1d4#64) .full tail8 := by
  unfold OptChainParamsPBOwn ptsToU32
  rw [show (ab0 + 0x1d0#64) + 4#64 = ab0 + 0x1d4#64 by bv_omega]; exact Entails.rfl

private theorem optChainParams_some_open (ab0 : BitVec 64) (cp : ChainParamsPB) :
    OptChainParamsPBOwn (ab0 + 0x1d0#64) .full (some cp) ⊢
      ⌜(ab0 + 0x1d0#64).toNat + 12 ≤ 2 ^ 64⌝ ∗
      ptsTo (ab0 + 0x1d0#64) .full (leBytes32 1#32) ∗
      ptsTo (ab0 + 0x1d4#64) .full (leBytes32 cp.maxJump) ∗
      ptsTo (ab0 + 0x1d8#64) .full (leBytes32 cp.maxOooKeys) := by
  unfold OptChainParamsPBOwn ptsToU32
  rw [show (ab0 + 0x1d0#64) + 4#64 = ab0 + 0x1d4#64 by bv_omega,
      show (ab0 + 0x1d0#64) + 8#64 = ab0 + 0x1d8#64 by bv_omega]
  exact Entails.rfl

private theorem pqRatchetState_open (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64) (m : PqRatchetState) :
    PqRatchetStatePBOwn block (ab0 + 0x160#64) .full m ⊢
      ⌜(ab0 + 0x160#64).toNat + 0x160 ≤ 2 ^ 64⌝ ∗
      OptVersionNegotiationPBOwn block (ab0 + 0x160#64) .full m.versionNegotiation ∗
      OptChainPBOwn block (ab0 + 0x190#64) .full m.chain ∗
      OptPqRatchetInnerPBOwn block (ab0 + 0x1e0#64) .full m.inner := by
  unfold PqRatchetStatePBOwn
  rw [show (ab0 + 0x160#64) + 0x30#64 = ab0 + 0x190#64 by bv_omega,
      show (ab0 + 0x160#64) + 0x80#64 = ab0 + 0x1e0#64 by bv_omega]
  exact Entails.rfl

private theorem optChain_none_open (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64) :
    OptChainPBOwn block (ab0 + 0x190#64) .full none ⊢
      ∃ₛ tail : List (BitVec 8),
        ⌜(ab0 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
        ptsTo (ab0 + 0x190#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (ab0 + BitVec.ofNat 64 (0x190 + 8)) .full tail := by
  unfold OptChainPBOwn ptsToU64
  rw [show (ab0 + 0x190#64) + 8#64 = ab0 + BitVec.ofNat 64 (0x190 + 8) by bv_omega]
  exact Entails.rfl

private theorem optChain_some_open (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64) (ch : ChainPB) :
    OptChainPBOwn block (ab0 + 0x190#64) .full (some ch) ⊢ ChainPBOwn block (ab0 + 0x190#64) .full ch :=
  Entails.rfl

private theorem topLoopBudgetU_lin_of_field_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {tag : BitVec 32} {wt : WireType} {e : DecodeErr}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (herr : PqRatchetState.mergeField curM tag wt rest RECURSION_LIMIT = .error e)
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hmf, _, _, _, _, _⟩ := topLoopBudgetU_step_peel hne hdk hb
    dsimp only [RECURSION_LIMIT] at herr; rw [herr] at hmf; cases hmf

private theorem signed_gt3_iff {x : BitVec 32} (hlt : x.toNat < 2 ^ 29) :
    (3#32 : BitVec 32).slt x = true ↔ 3 < x.toNat := by
  rw [BitVec.slt_iff_toInt_lt]
  have hx : x.toInt = ↑x.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h3 : (3#32 : BitVec 32).toInt = 3 := by decide
  rw [hx, h3]; omega

/-- Shared error budget extractor for `ChainPB` field handlers. -/
private theorem ch_lin_err_slack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {deps : SpqrDecodeStateDepsU onExit pl ctx .linear heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (hcur_le_bs : cur_ch.length ≤ bs.length)
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    3 * prostErrStepPhys ≤ pa_ch ∧ 3 * prostErrStepSlots ≤ sa_ch ∧
    deps.codec.varintPhys + 2 * prostErrStepPhys ≤ pa_ch ∧
    deps.codec.varintSlots + 2 * prostErrStepSlots ≤ sa_ch ∧
    physAvail - deps.physNeedU bs ≤ pa_ch - 3 * prostErrStepPhys ∧
    slotsAvail - deps.slotsNeedU bs ≤ sa_ch - 3 * prostErrStepSlots ∧
    physAvail - deps.physNeedU bs ≤ pa_ch - deps.codec.varintPhys - 2 * prostErrStepPhys ∧
    slotsAvail - deps.slotsNeedU bs ≤ sa_ch - deps.codec.varintSlots - 2 * prostErrStepSlots := by
  rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
  have := top_linear_slack hcur_le_bs hp_in hpa
  have := top_linear_slack hcur_le_bs hs_in hsa
  have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
  have := deps.codec.stepPhys_bounds; have := deps.codec.stepSlots_bounds
  have hm1 : deps.topStepPhys * 1 ≤ deps.topStepPhys * cur_ch.length := Nat.mul_le_mul_left _ (by omega)
  have hm2 : deps.topStepSlots * 1 ≤ deps.topStepSlots * cur_ch.length := Nat.mul_le_mul_left _ (by omega)
  dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU,
    SpqrDecodeStateDepsU.topStepPhys, SpqrDecodeStateDepsU.topStepSlots] at *
  omega

/-! ## 2. `ChainPB::merge` Loop Body & Field Handlers (`B30..B38`, `B44..B67`, `B86..B87`, `B127`) -/

section ChainBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)

/-- Inductive continuation for `B30` (`ChainPB::merge` loop head). -/
private abbrev ChB30IH (curM : PqRatchetState) (paBase saBase : Nat)
    (rest_ch0 : List (BitVec 8)) (len_ch : BitVec 64) (ch0 : ChainPB) (chFuel : Nat) : Prop :=
  ∀ (fr : Bool) (curCh : ChainPB) (cur_ch : List (BitVec 8)) (pa_ch sa_ch : Nat) (v8' : BitVec 128),
    cur_ch.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel →
    cur_ch.length ≤ rest_ch0.length →
    curCh.links.length + cur_ch.length ≤ deps.maxEpochCap →
    v8'.truncate 64 = 1#64 →
    mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99 →
    ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch →
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh cur_ch pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      30 (dsChainLoopArgs ab sretPtr v8' (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)))

section ChInner

variable (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
  (hab : DsAllocaOk ab)
  (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
  (curM : PqRatchetState) (paBase saBase : Nat) (rest rest_ch0 : List (BitVec 8))
  (len_ch : BitVec 64) (ch0 : ChainPB) (chFuel : Nat)
  (ih : ChB30IH deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
    curM paBase saBase rest_ch0 len_ch ch0 chFuel)
  (herr_to_dec : ∀ e, mergeMessage ChainPB.mergeField .lengthDelimited ch0 rest 100 = .error e →
    spqrDecodeState bs = .error .stateDecode)
  (hr0_le_bs : rest_ch0.length ≤ bs.length)
  (hdv0 : decodeVarint rest = .ok (len_ch, rest_ch0)) (hlen_le : len_ch.toNat ≤ rest_ch0.length)

include hreclose_vec hab hbs_max hsret_b curM paBase saBase rest rest_ch0 len_ch ch0 chFuel ih
  herr_to_dec hr0_le_bs hdv0 hlen_le

set_option hygiene false in
/-- Unified V5 generator for varint `ChainPB` field handlers (`B51` direction, `B59` currentEpoch, `B63` sendEpoch). -/
local macro "def_ds_ch_varint" name:ident kind:num : command => do
  let k := kind.getNat
  let tagVal ← match k with | 0 => `(term| 1#32) | 1 => `(term| 2#32) | _ => `(term| 5#32)
  let bidLit := Lean.Syntax.mkNumLit (if k == 0 then "51" else if k == 1 then "59" else "63")
  let wt0Bid := Lean.Syntax.mkNumLit (if k == 0 then "195" else if k == 1 then "198" else "193")
  let pushBid := Lean.Syntax.mkNumLit (if k == 0 then "196" else if k == 1 then "199" else "194")
  let pushPures ← if k == 0 then `(term| [(_, _), (_, _), (_, _)]) else `(term| [(_, _)])
  let wt0Pf ← match k with
    | 0 => `(term| Or.inr (Or.inl rfl))
    | 1 => `(term| Or.inr (Or.inr rfl))
    | _ => `(term| Or.inl rfl)
  let pushPf ← match k with
    | 0 => `(term| Or.inr (Or.inr (Or.inl rfl)))
    | 1 => `(term| Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | _ => `(term| Or.inr (Or.inl rfl))
  let tagPf ← match k with
    | 0 => `(term| Or.inl rfl)
    | 1 => `(term| Or.inr (Or.inl rfl))
    | _ => `(term| Or.inr (Or.inr rfl))
  let mNe ← if k == 0 then `(ident| mergeInt32_ne) else `(ident| mergeUint64_ne)
  let mErr ← if k == 0 then `(ident| mergeInt32_err) else `(ident| mergeUint64_err)
  let mOk ← if k == 0 then `(ident| mergeInt32_ok) else `(ident| mergeUint64_ok)
  let lens ← match k with
    | 0 => `(ident| chainFlex_lens_direction)
    | 1 => `(ident| chainFlex_lens_currentEpoch)
    | _ => `(ident| chainFlex_lens_sendEpoch)
  let fldOff ← match k with
    | 0 => `(term| 0x4c#64)
    | 1 => `(term| 0x30#64)
    | _ => `(term| 0x38#64)
  let absOff ← match k with
    | 0 => `(term| 0x1dc#64)
    | 1 => `(term| 0x1c0#64)
    | _ => `(term| 0x1c8#64)
  let setArg ← if k == 0 then `(term| ret1.truncate 32) else `(term| ret1)
  let updCh ← match k with
    | 0 => `(term| { curCh with direction := ret1.truncate 32 })
    | 1 => `(term| { curCh with currentEpoch := ret1 })
    | _ => `(term| { curCh with sendEpoch := ret1 })
  let depsId := Lean.mkIdent `deps
  `(
    private theorem $name
        (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (wt_f : WireType)
        (keyVal : BitVec 64) (pa_ch sa_ch : Nat) (v8' : BitVec 128)
        (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
        (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
        (hlt_dv : rest_f.length < cur_ch.length) (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
        (hv8' : v8'.truncate 64 = 1#64) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hwt_lt : (keyVal &&& 7#64).toNat < 6)
        (hdk : decodeKey cur_ch = .ok (($tagVal, wt_f), rest_f))
        (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
            ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
          mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
            curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
        (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
        (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
          ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
        DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          $bidLit (.int .w64 (keyVal &&& 7#64) :: dsChainLoopArgs ab sretPtr v8' (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat))) := by
      have hab0 := hab.1
      have hstk := ($depsId).calleeStackU_bounds
      have hrf_max : rest_f.length ≤ ($depsId).codec.maxWireLen := by omega
      dsimp only [ChLivePre]
      ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hu2c0]
      v5_ipm_do prog_steps_block
      v5_branch hne0
      · have hwt_ne : wt_f ≠ .varint := by
          intro h; subst h
          have htr : (keyVal &&& 7#64).truncate 8 = 0#8 := by simpa [WireType.toU32] using hwt_tr8.symm
          have h0 : keyVal &&& 7#64 = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            have h1 := congrArg BitVec.toNat htr
            rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
          rw [h0] at hne0; simp at hne0
        have hmf : ChainPB.mergeField curCh $tagVal wt_f rest_f 99 = .error (.unexpectedWireType .varint wt_f) := by
          simp [ChainPB.mergeField, ($mNe rest_f hwt_ne), Bind.bind, Except.bind]
        have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
        subst hlin
        have ⟨hp3, hs3, _, _, hpa_rem, hsa_rem, _, _⟩ := ch_lin_err_slack (by omega) hgt hbud
        obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
        ipm goal apply by dsWp_bupd_of_pures_store ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $wt0Bid _
          ⟨_, [(_, _), (_, _)], _, _, _, _, _, rfl⟩
        ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs rest_f
        ipm update intro
        ipm have hvec consuming [hdata, hvs] by hreclose_vec
        ipm have hpq consuming [hvn, hch, hin] by
          pq_reclose_chain_flex false fr block (ab 0) curM curCh
            (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
        ipm goal apply by wp_ds_chain_wt0 ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $wt0Bid $wt0Pf
          { curM with chain := some curCh } (keyVal &&& 7#64) pa_ch sa_ch rfl (herr_to_dec em hem)
          hab hsret_b hp3 hs3 hpa_rem hsa_rem
        dsimp only [ChErrPre]; ipm frame!
      · have hwt0 : wt_f = .varint := by
          have heq0 : keyVal &&& 7#64 = 0#64 := by simpa using hne0
          have htr : wt_f.toU32.truncate 8 = 0#8 := hwt_tr8.trans (by rw [heq0]; rfl)
          cases wt_f <;> first | rfl | (exfalso; revert htr; decide)
        subst hwt0
        have ⟨hdv_p, hdv_s, hdv_ok⟩ := chLoopBudgetU_varint_field_has_dv (by omega) hgt $tagPf hdk hbud
        have hdv := ds_call_decodeVarint (mcs := ($depsId).calleeStackU) (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f
          pa_ch sa_ch ($depsId).codec.varintPhys ($depsId).codec.varintSlots ($depsId).codec.varintStack hstk.2.2.1
          (sub_decode_varint_u_ok ($depsId).codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f pa_ch sa_ch hrf_max hdv_ok)
        v5_ipm_do prog_steps_block
        ipm exit
        prog_ext_call hdv with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
            OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
            ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) curCh ∗
            OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
            ptsToUninit sretPtr 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250)
        · ipm enter as [_, [[[[[[[[[hh, hu2c0], hsret], hin], hch], hvn], hvs], hdata], hcur], hu150]]
          ipm goal split left [hcur, hdata, hh]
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
                        rcases hdv_v : decodeVarint rest_f with edv | ⟨v64, rest_f'⟩
                        · dsimp only
                          ipm enter as [[exists pa', exists sa', [pure hpe, h1_p, hu150_16, hdata', herr, hh']],
                            [hu150, hvs, hvn, hch, hin, hsret, hu2c0]]
                          rcases hpe with ⟨hret0_1, hpa', hsa'⟩
                          ipm have [pure hne_box, herr] consuming herr by err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)
                          have hmf : ChainPB.mergeField curCh $tagVal .varint rest_f 99 = .error edv := by
                            simp [ChainPB.mergeField, ($mErr hdv_v), Bind.bind, Except.bind]
                          have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
                          subst hlin
                          have ⟨_, _, hp_v2, hs_v2, _, _, hpa_v, hsa_v⟩ := ch_lin_err_slack (by omega) hgt hbud
                          obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
                          v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                          v5_ipm_do prog_steps_block
                          v5_branch hbz
                          · exfalso; simp [hret0_1] at hbz
                          · v5_ipm_do prog_steps_block
                            v5_branch hnz
                            · ipm goal apply by dsWp_bupd_of_pures_store ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $pushBid _
                                ⟨_, $pushPures, _, _, _, _, _, rfl⟩
                              ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                              ipm update intro
                              have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                                  ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                              ipm have hvec consuming [hdata', hvs] by hreclose_vec
                              ipm have hpq consuming [hvn, hch, hin] by
                                pq_reclose_chain_flex false fr block (ab 0) curM curCh
                                  (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                              ipm goal apply by wp_ds_chain_push ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $pushBid
                                $pushPf { curM with chain := some curCh } ret1 0 pa' sa' rfl (by decide)
                                (herr_to_dec em hem) hab hsret_b (by omega) (by omega) (by omega) (by omega)
                              dsimp only [ChErrPre]; rw [← hu160_m]; ipm frame!
                            · exfalso; exact hnz (bne_iff_ne.mpr hne_box)
                        · dsimp only
                          ipm enter as [[pure hpok, hcur', hdata', hh'], [hu150, hvs, hvn, hch, hin, hsret, hu2c0]]
                          rcases hpok with ⟨hret0_0, hret1_v⟩
                          subst hret1_v
                          have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
                          have hmf : ChainPB.mergeField curCh $tagVal .varint rest_f 99 = .ok ($updCh, rest_f') := by
                            simp [ChainPB.mergeField, ($mOk hdv_v), Bind.bind, Except.bind]
                          have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf hloop_eq
                          have hbud' := chLoopBudgetU_varint_advance (by omega) hgt (by omega) $tagPf hdk hmf hbud
                          v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                          v5_ipm_do prog_steps_block
                          v5_branch hbz
                          · ipm have exists R_f, [hfld, hRf, pure hset] consuming hch by
                              $lens (mode == .canon) fr block (ab 0 + 0x190#64) curCh
                            have ha_f : (ab 0 + 0x190#64) + $fldOff = ab 0 + $absOff := by bv_omega
                            ipm have hfld consuming hfld by Entails.of_eq (congrArg (fun a => ptsTo a .full _) ha_f)
                            v5_ipm_do prog_steps_block
                            ipm goal apply by ih fr $updCh rest_f' pa_ch sa_ch v8_new
                              (by omega) (by omega) (by simp; omega) (hv8_eq.trans hv8') hloop' hbud'
                            dsimp only [ChLivePre]; ipm frame
                            ipm goal apply by hset $setArg
                            rw [ha_f]; dsimp only [Val.encodeLE]; ipm frame!
                          · exfalso; simp [hret0_0] at hbz
                      · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                    | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                  | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
              | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
            | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
  )

def_ds_ch_varint wp_ds_51 0
def_ds_ch_varint wp_ds_59 1
def_ds_ch_varint wp_ds_63 2

/-- `B55 -> B56 / B200`: Tag 4 (`nextRoot : bytes`). -/
private theorem wp_ds_55
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (wt_f : WireType)
    (keyVal : BitVec 64) (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hv8' : v8'.truncate 64 = 1#64) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ch = .ok ((4#32, wt_f), rest_f))
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      55 (.int .w64 (keyVal &&& 7#64) :: dsChainLoopArgs ab sretPtr v8' (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat))) := by
  have hab0 := hab.1
  have hstk := deps.calleeStackU_bounds
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  have ⟨hbm_p, hbm_s, hbm_can⟩ := chLoopBudgetU_bytes_step (by omega) hgt hdk hbud
  dsimp only [ChLivePre]
  ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hu2c0]
  ipm have exists R_f, [hnr, hRf, pure hset] consuming hch by
    chainFlex_lens_nextRoot (mode == .canon) fr block (ab 0 + 0x190#64) curCh
  have ha1a8 : (ab 0 + 0x190#64) + 0x18#64 = ab 0 + 424#64 := by bv_omega
  ipm have hnr consuming hnr by Entails.of_eq (congrArg (fun a => MaybeZeroCapByteVecOwn fr block a curCh.nextRoot) ha1a8)
  have hbm := ds_call_bytesMerge (mcs := deps.calleeStackU) fr wt_f (ab 0 + 424#64) (ab 1) (ab 0 + 0x150#64)
    dataPtr dq curCh.nextRoot bs rest_f pa_ch sa_ch
    (bytesCostP mode deps.codec.bytesPhys wt_f rest_f)
    (bytesCostS mode deps.codec.bytesSlots wt_f rest_f) deps.codec.bytesStack hstk.2.2.2.1
    (sub_bytes_merge_u_ok deps.codec fr wt_f (ab 0 + 424#64) (ab 1) (ab 0 + 0x150#64) dataPtr dq
      curCh.nextRoot bs rest_f pa_ch sa_ch hrf_max hbm_can)
  v5_ipm_do prog_steps_block
  ipm exit
  prog_ext_call hbm with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
      OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
      R_f ∗ OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
      ptsToUninit sretPtr 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250)
  · ipm enter as [_, [[[[[[[[[[hnr, hRf], hu2c0], hh], hsret], hin], hvn], hvs], hdata], hu150], hcur]]
    ipm goal split left [hnr, hcur, hdata, hh]
    · dsimp only [mkV4GprSpec, matchGprList]
      ipm goal split; · exact ⟨hwt_tr8.symm, by bv_omega, by bv_omega, Nat.lt_of_le_of_lt hrf_max hmax_lt, hbm_p, hbm_s⟩
      · ipm frame!
    · ipm frame!
  · intro rets; rcases rets with _ | ⟨v, rest_r⟩
    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
    · cases v with
      | int w retBm =>
        cases w with
        | w64 =>
          rcases rest_r with _ | ⟨_, _⟩
          · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
            rcases hmb : mergeBytes wt_f rest_f with e_bm | ⟨newBs, rest_f'⟩
            · dsimp only
              ipm enter as [[exists pa', exists sa', [pure hpe, hnr_e, h1_p, hu150_16, hdata', herr, hh']],
                [hu150, hvs, hvn, hRf, hin, hsret, hu2c0]]
              rcases hpe with ⟨hpa_sub, hsa_sub⟩
              ipm have [pure hne_box, herr] consuming herr by err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)
              have hmf : ChainPB.mergeField curCh 4#32 wt_f rest_f 99 = .error e_bm := by
                simp [ChainPB.mergeField, hmb, Bind.bind, Except.bind]
              have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
              subst hlin
              rcases hbud with ⟨hp_in, hs_in, hpa_ch, hsa_ch⟩
              have := top_linear_slack (show cur_ch.length ≤ bs.length by omega) hp_in hpa_ch
              have := top_linear_slack (show cur_ch.length ≤ bs.length by omega) hs_in hsa_ch
              have := deps.codec.stepPhys_bounds; have := deps.codec.stepSlots_bounds
              have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
              have hm1 : deps.topStepPhys * 1 ≤ deps.topStepPhys * cur_ch.length := Nat.mul_le_mul_left _ (by omega)
              have hm2 : deps.topStepSlots * 1 ≤ deps.topStepSlots * cur_ch.length := Nat.mul_le_mul_left _ (by omega)
              dsimp only [bytesCostP, bytesCostS, SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU,
                SpqrDecodeStateDepsU.topStepPhys, SpqrDecodeStateDepsU.topStepSlots] at *
              obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
              v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
              v5_ipm_do prog_steps_block
              v5_branch hnz
              · ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 200 _
                  ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                ipm update intro
                have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                    ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                ipm have hvec consuming [hdata', hvs] by hreclose_vec
                ipm have hnr_e consuming hnr_e by
                  Entails.of_eq (congrArg (fun a => MaybeZeroCapByteVecOwn false block a curCh.nextRoot) ha1a8.symm)
                ipm have hch_e consuming [hnr_e, hRf] by hset false curCh.nextRoot
                ipm have hpq consuming [hvn, hch_e, hin] by
                  pq_reclose_chain_flex false false block (ab 0) curM curCh
                    (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                ipm goal apply by wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 200
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) { curM with chain := some curCh } retBm 0 pa' sa'
                  rfl (by decide) (herr_to_dec em hem) hab hsret_b (by omega) (by omega)
                  (by dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys]; omega)
                  (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots]; omega)
                dsimp only [ChErrPre]; rw [← hu160_m]; ipm frame!
              · exfalso; exact hnz (bne_iff_ne.mpr hne_box)
            · dsimp only
              ipm enter as [[exists pa', exists sa', [pure hpok, hnr', hcur', hdata', hh']],
                [hu150, hvs, hvn, hRf, hin, hsret, hu2c0]]
              rcases hpok with ⟨hret0, hpa_sub, hsa_sub⟩
              have ⟨hle_mb, _⟩ := mergeBytes_suffix hmb
              have hmf : ChainPB.mergeField curCh 4#32 wt_f rest_f 99 =
                  .ok ({ curCh with nextRoot := newBs }, rest_f') := by
                simp [ChainPB.mergeField, hmb, Bind.bind, Except.bind]
              have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf hloop_eq
              have hbud' := chLoopBudgetU_bytes_advance (by omega) hgt (by omega) hdk hmb hpa_sub hsa_sub hbud
              v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
              v5_ipm_do prog_steps_block
              v5_branch hnz
              · exfalso; simp [hret0] at hnz
              · v5_ipm_do prog_steps_block
                ipm have hnr' consuming hnr' by
                  Entails.of_eq (congrArg (fun a => MaybeZeroCapByteVecOwn false block a newBs) ha1a8.symm)
                ipm have hch' consuming [hnr', hRf] by hset false newBs
                ipm goal apply by ih false { curCh with nextRoot := newBs } rest_f' pa' sa' v8_new
                  (by omega) (by omega) (by simp; omega) (hv8_eq.trans hv8') hloop' hbud'
                dsimp only [ChLivePre]; ipm frame!
          · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-- `B47..50`: Tag 6 (`params : Option ChainParamsPB`) -> `ih` or `B202`. -/
private theorem wp_ds_47
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (wt_f : WireType)
    (keyVal : BitVec 64) (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hv8' : v8'.truncate 64 = 1#64) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ch = .ok ((6#32, wt_f), rest_f))
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      47 (.int .w64 (keyVal &&& 7#64) :: dsChainLoopArgs ab sretPtr v8' (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat))) := by
  have hab0 := hab.1
  have hstk := deps.calleeStackU_bounds
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  let cp0 := curCh.params.getD default
  have ⟨hcp_p, hcp_s, hcp_can⟩ := chLoopBudgetU_params_step (cp0 := cp0) rfl (by omega) hgt hlt_dv hdk hbud
  have hcp_can' : mode = .canon →
      (mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () cp0 rest_f 99).isSome = true :=
    fun hm => (hcp_can hm).2
  have cont_49 :
      (ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_f ∗
       ptsTo dataPtr dq bs ∗ VecShell ∗ OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
       OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
       ptsToUninit sretPtr 0x160 ∗ heap pa_ch sa_ch ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
       ptsToU32 (ab 0 + 0x1d0#64) .full 1#32 ∗ ChainParamsPBOwn block (ab 0 + 468#64) .full cp0 ∗
       (∃ₛ R_f : SepProp, R_f ∗
         ⌜∀ v : Option ChainParamsPB, (OptChainParamsPBOwn (ab 0 + 0x1d0#64) .full v ∗ R_f) ⊢
           ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) { curCh with params := v }⌝)) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
        49 (.int .w64 (keyVal &&& 7#64) :: dsChainLoopArgs ab sretPtr v8' (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat))) := by
    ipm enter as [hu150, hcur, hdata, hvs, hvn, hin, hsret, hh, hu2c0, htag1, hcp, exists R_f, [hRf, pure hset]]
    have hcp_call := ds_call_subMessageMerge (sym := 5) (mcs := deps.calleeStackU)
      (msgOwnIn := ChainParamsPBOwn) (msgOwnOut := ChainParamsPBOwn) (mergeField := ChainParamsPB.mergeField)
      wt_f 99 1 (ab 0 + 468#64) (ab 1) (ab 0 + 0x150#64) dataPtr dq cp0 bs rest_f pa_ch sa_ch
      (msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.codec.stepPhys deps.codec.errPhys 1 wt_f () cp0 rest_f 99)
      (msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.codec.stepSlots deps.codec.errSlots 1 wt_f () cp0 rest_f 99)
      (deps.codec.stackNeedU 0 5136) hstk.1
      (sub_message_merge_u_ok (basePtr := dataPtr) (baseBs := bs)
        (merge_chain_params_unified_atom_ok deps.codec
          (ab 0 + 468#64) (ab 1) (ab 0 + 0x150#64)
          (dataPtr + BitVec.ofNat 64 (bs.length - rest_f.length)) dq cp0 rest_f pa_ch sa_ch wt_f
          hrf_max hcp_can' deps.h_code_cp deps.h_ven_cp))
    v5_ipm_do prog_steps_block
    ipm exit
    prog_ext_call hcp_call with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
        OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
        OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
        ptsToUninit sretPtr 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
        ptsToU32 (ab 0 + 0x1d0#64) .full 1#32 ∗ R_f)
    · ipm enter as [_, [[[[[[[[[[[hRf, hcp], htag1], hu2c0], hh], hsret], hin], hvn], hvs], hdata], hu150], hcur]]
      ipm goal split left [hcp, hcur, hdata, hh]
      · dsimp only [mkV4GprSpec, matchGprList]
        ipm goal split
        · exact ⟨hwt_tr8.symm, by bv_omega, by bv_omega, by decide, Nat.lt_of_le_of_lt hrf_max hmax_lt, hcp_p, hcp_s⟩
        · ipm frame!
      · ipm frame!
    · intro rets; rcases rets with _ | ⟨v, rest_r⟩
      · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      · cases v with
        | int w retCp =>
          cases w with
          | w64 =>
            rcases rest_r with _ | ⟨_, _⟩
            · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
              have hfold_opt : ∀ cp : ChainParamsPB,
                  (ptsToU32 (ab 0 + 0x1d0#64) .full 1#32 ∗ ChainParamsPBOwn block (ab 0 + 468#64) .full cp) ⊢
                  OptChainParamsPBOwn (ab 0 + 0x1d0#64) .full (some cp) := by
                intro cp; unfold OptChainParamsPBOwn ChainParamsPBOwn; dsimp only
                rw [show (ab 0 + 0x1d0#64) + 4#64 = ab 0 + 468#64 by bv_omega,
                    show (ab 0 + 0x1d0#64) + 8#64 = (ab 0 + 468#64) + 4#64 by bv_omega]
                ipm enter as [ht, [pure hb, h4, h8]]; ipm goal split
                · exact add_bnd_v5 (p := ab 0) (off := 0x1d0) (sz := 12) (by omega)
                · ipm frame!
              rcases hm_cp : mergeMessage ChainParamsPB.mergeField wt_f cp0 rest_f 99 with e_cp | ⟨cp', rest_f'⟩
              · dsimp only
                ipm enter as [[exists cpErr, exists pa', exists sa', [pure hpe, hcpErr, h1_p, hu150_16, hdata', herr, hh']],
                  [hu150, hvs, hvn, hin, hsret, hu2c0, htag1, hRf]]
                rcases hpe with ⟨hpa_sub, hsa_sub⟩
                ipm have [pure hne_box, herr] consuming herr by err_ptr_ne_zero (block := block) (errPtr := retCp) (k := 1)
                have hmf : ChainPB.mergeField curCh 6#32 wt_f rest_f 99 = .error e_cp := by
                  simp [ChainPB.mergeField, mergeOptMessage_err hm_cp, Bind.bind, Except.bind]
                have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
                clear hcp_can hcp_can'; subst hlin
                rcases hbud with ⟨hp_in, hs_in, hpa_ch, hsa_ch⟩
                have := top_linear_slack (show cur_ch.length ≤ bs.length by omega) hp_in hpa_ch
                have := top_linear_slack (show cur_ch.length ≤ bs.length by omega) hs_in hsa_ch
                have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
                have hm1 : deps.codec.stepPhys * rest_f.length + deps.codec.stepPhys ≤ deps.topStepPhys * cur_ch.length := by
                  have h := Nat.mul_le_mul_left deps.codec.stepPhys (show rest_f.length + 1 ≤ cur_ch.length by omega)
                  rw [Nat.mul_add, Nat.mul_one] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
                have hm2 : deps.codec.stepSlots * rest_f.length + deps.codec.stepSlots ≤ deps.topStepSlots * cur_ch.length := by
                  have h := Nat.mul_le_mul_left deps.codec.stepSlots (show rest_f.length + 1 ≤ cur_ch.length by omega)
                  rw [Nat.mul_add, Nat.mul_one] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
                dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed,
                  SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at *
                rw [hm_cp] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
                obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
                v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                v5_ipm_do prog_steps_block
                v5_branch hnz
                · ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 202 _
                    ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                  ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                  ipm update intro
                  have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                      ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                  ipm have hvec consuming [hdata', hvs] by hreclose_vec
                  ipm have hopt_e consuming [htag1, hcpErr] by hfold_opt cpErr
                  ipm have hch_e consuming [hopt_e, hRf] by hset (some cpErr)
                  ipm have hpq consuming [hvn, hch_e, hin] by
                    pq_reclose_chain_flex false fr block (ab 0) curM { curCh with params := some cpErr }
                      (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                  ipm goal apply by wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 202
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                    { curM with chain := some { curCh with params := some cpErr } } retCp 1 pa' sa'
                    rfl (by decide) (herr_to_dec em hem) hab hsret_b (by omega) (by omega)
                    (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega)
                    (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega)
                  dsimp only [ChErrPre]; rw [← hu160_m]; ipm frame!
                · exfalso; exact hnz (bne_iff_ne.mpr hne_box)
              · dsimp only
                ipm enter as [[exists pa', exists sa', [pure hpok, hcp', hcur', hdata', hh']],
                  [hu150, hvs, hvn, hin, hsret, hu2c0, htag1, hRf]]
                rcases hpok with ⟨hret0, hpa_sub, hsa_sub⟩
                have ⟨hlt_cp, _⟩ := mergeMessage_suffix hm_cp
                have hmf : ChainPB.mergeField curCh 6#32 wt_f rest_f 99 =
                    .ok ({ curCh with params := some cp' }, rest_f') := by
                  simp [ChainPB.mergeField, mergeOptMessage_ok hm_cp, Bind.bind, Except.bind]
                have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf hloop_eq
                have hbud' := chLoopBudgetU_params_advance (cp0 := cp0) rfl (by omega) hgt hlt_dv (Nat.le_of_lt hlt_cp)
                  hdk hm_cp hpa_sub hsa_sub hbud
                v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                v5_ipm_do prog_steps_block
                v5_branch hnz
                · exfalso; simp [hret0] at hnz
                · v5_ipm_do prog_steps_block
                  ipm have hopt' consuming [htag1, hcp'] by hfold_opt cp'
                  ipm have hch' consuming [hopt', hRf] by hset (some cp')
                  ipm goal apply by ih fr { curCh with params := some cp' } rest_f' pa' sa' v8_new
                    (by omega) (by omega) (by simp; omega) (hv8_eq.trans hv8') hloop' hbud'
                  dsimp only [ChLivePre]; ipm frame!
            · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
  dsimp only [ChLivePre]
  ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hu2c0]
  ipm have exists R_f, [hpar, hRf, pure hset] consuming hch by
    chainFlex_lens_params (mode == .canon) fr block (ab 0 + 0x190#64) curCh
  have ha1d0 : (ab 0 + 0x190#64) + 0x40#64 = ab 0 + 0x1d0#64 := by bv_omega
  rw [ha1d0] at hset
  ipm have hpar consuming hpar by Entails.of_eq (congrArg (fun a => OptChainParamsPBOwn a .full curCh.params) ha1d0)
  rcases hopt : curCh.params with _ | cp
  · have hcp0_def : cp0 = default := by dsimp only [cp0]; rw [hopt]; rfl
    ipm have exists tail8, [pure ht8, h0, h4] consuming hpar by optChainParams_none_open (ab 0)
    rcases ht8 with ⟨_, htail8⟩
    v5_ipm_do prog_steps_block
    v5_branch hb1
    · exfalso; revert hb1; decide
    · v5_ipm_do (prog_enter; prog_pure_n 1; prog_isa_raw)
      ipm goal apply by wpOps_progStore_bupd
      ipm update [hu8, hu4] consuming [h0, h4] by optChainParams_none_prep_bupd (ab 0) htail8
      ipm update intro
      v5_ipm_do prog_steps_block
      have hinit := chainParams_init_of_d8_wzr block (ab 0 + 0x1d0#64)
        (by rw [show (ab 0 + 0x1d0#64) + 4#64 = ab 0 + 0x1d4#64 by bv_omega]
            exact add_bnd_v5 (p := ab 0) (off := 0x1d4) (sz := 8) (by omega))
      rw [show (ab 0 + 0x1d0#64) + 8#64 = ab 0 + 0x1d8#64 by bv_omega,
          show (ab 0 + 0x1d0#64) + 4#64 = ab 0 + 468#64 by bv_omega] at hinit
      ipm goal apply by cont_49
      rw [hcp0_def]; ipm frame
      ipm goal apply by Entails.of_eq (sepConj_assoc _ _ _)
      ipm goal split right [hRf]
      · ipm goal apply by hinit
        dsimp only [Val.encodeLE]; rw [hv8']; ipm frame!
      · ipm goal exists R_f; ipm goal split; · ipm frame!
        · exact hset
  · have hcp0_eq : cp0 = cp := by dsimp only [cp0]; rw [hopt]; rfl
    ipm have [pure hb12, h0, h4, h8] consuming hpar by optChainParams_some_open (ab 0) cp
    v5_ipm_do prog_steps_block
    v5_branch hb1
    · have hcp_pack : (ptsTo (ab 0 + 0x1d4#64) .full (leBytes32 cp.maxJump) ∗
          ptsTo (ab 0 + 0x1d8#64) .full (leBytes32 cp.maxOooKeys)) ⊢
          ChainParamsPBOwn block (ab 0 + 468#64) .full cp := by
        unfold ChainParamsPBOwn ptsToU32
        rw [show (ab 0 + 468#64) + 4#64 = ab 0 + 0x1d8#64 by bv_omega,
            show ab 0 + 468#64 = ab 0 + 0x1d4#64 from rfl]
        exact pure_sepConj_intro_left (add_bnd_v5 (p := ab 0) (off := 0x1d4) (sz := 8) (by omega)) Entails.rfl
      ipm have hcp_own consuming [h4, h8] by hcp_pack
      ipm goal apply by cont_49
      rw [hcp0_eq]; dsimp only [ptsToU32]; ipm frame
      ipm goal exists R_f; ipm goal split; · ipm frame!
      · exact hset
    · exfalso; revert hb1; decide

/-- `B57 -> B30 / B58 -> B167`: unknown tag in `ChainPB::merge`, calls `skip_field(depth=99)`. -/
private theorem wp_ds_57
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (tag : BitVec 32)
    (wt_f : WireType) (keyVal : BitVec 64) (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hv8' : v8'.truncate 64 = 1#64) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ch = .ok ((tag, wt_f), rest_f))
    (hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32 ∧ tag ≠ 4#32 ∧ tag ≠ 5#32 ∧ tag ≠ 6#32)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      57 (.int .w64 (keyVal &&& 7#64) :: dsChainLoopArgs ab sretPtr v8' (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) ++
          [.int .w64 (BitVec.zeroExtend 64 tag)]) := by
  have hlin : mode = .linear := chLoopBudgetU_lin_of_skip hgt hdk hne hbud
  subst hlin
  have hab0 := hab.1
  have hsk_stk : deps.codec.skipStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl
    have h2 := deps.codec.baseCalleeStack_bounds.2.1; omega
  rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  have hslack_p := top_linear_slack (show cur_ch.length ≤ bs.length by omega) hphys_in hpa_ch
  have hslack_s := top_linear_slack (show cur_ch.length ≤ bs.length by omega) hslots_in hsa_ch
  have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hsk := ds_call_skipField (mcs := deps.calleeStackU) wt_f tag 99 (ab 1) (ab 0 + 0x150#64)
    dataPtr dq bs rest_f pa_ch sa_ch deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack hsk_stk
    (sub_skip_field_u_ok deps.codec rfl wt_f tag 99 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f pa_ch sa_ch hrf_max)
  prog_steps_block
  prog_ext_call hsk with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
      OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
      ChainFlexOwn false fr block (ab 0 + 0x190#64) curCh ∗
      OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
      ptsToUninit sretPtr 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250)
  · dsimp only [ChLivePre, mkV4GprSpec, matchGprList]
    ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hu2c0]
    ipm goal split left [hcur, hdata, hh]
    · ipm goal split
      · exact ⟨hwt_tr8.symm, by bv_omega, by bv_omega, by decide, by decide, by omega, by omega⟩
      · ipm frame!
    · ipm frame!
  · intro rets; rcases rets with _ | ⟨v, rest_r⟩
    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
    · cases v with
      | int w retSk =>
        cases w with
        | w64 =>
          rcases rest_r with _ | ⟨_, _⟩
          · dsimp only [mkV4GprSpec, matchGprList, List.reverse, List.cons_append, List.nil_append]
            rcases hne with ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩
            rcases hsk_r : skipField wt_f tag rest_f 99 with e_sk | rest_f'
            · dsimp only
              ipm enter as [[exists pa', exists sa', [pure hpe, h1_p, hu150_16, hdata', herr, hh']],
                [hu150, hvs, hvn, hch, hin, hsret, hu2c0]]
              rcases hpe with ⟨hpa', hsa'⟩
              ipm have [pure hne0, herr] consuming herr by err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)
              have hmf : ChainPB.mergeField curCh tag wt_f rest_f 99 = .error e_sk := by
                simp [ChainPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2, beq_false_of_ne ht3,
                  beq_false_of_ne ht4, beq_false_of_ne ht5, beq_false_of_ne ht6, hsk_r, Bind.bind, Except.bind]
              obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
              v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
              v5_ipm_do prog_steps_block
              v5_branch hcz
              · exfalso; exact hne0 (by simpa using hcz)
              · v5_ipm_do prog_steps_block
                ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 167 _
                  ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                ipm update intro
                have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                    ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                ipm have hvec consuming [hdata', hvs] by hreclose_vec
                ipm have hpq consuming [hvn, hch, hin] by
                  pq_reclose_chain_flex false fr block (ab 0) curM curCh
                    (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                ipm goal apply by wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                  { curM with chain := some curCh } retSk 0 pa' sa' rfl (by decide)
                  (herr_to_dec em hem) hab hsret_b (by omega) (by omega)
                  (by dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys] at hslack_p ⊢; omega)
                  (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots] at hslack_s ⊢; omega)
                rw [← hu160_m]; ipm frame!
            · dsimp only
              ipm enter as [[pure hret0, hcur', hdata', hh'], [hu150, hvs, hvn, hch, hin, hsret, hu2c0]]
              have ⟨hle_sk, _⟩ := skipField_suffix hsk_r
              have hmf : ChainPB.mergeField curCh tag wt_f rest_f 99 = .ok (curCh, rest_f') := by
                simp [ChainPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2, beq_false_of_ne ht3,
                  beq_false_of_ne ht4, beq_false_of_ne ht5, beq_false_of_ne ht6, hsk_r, Bind.bind, Except.bind]
              have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf hloop_eq
              have hbud' : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh rest_f' pa_ch sa_ch := by
                have hm1 := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur_ch.length ≤ bs.length - rest_f'.length by omega)
                have hm2 := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur_ch.length ≤ bs.length - rest_f'.length by omega)
                exact ⟨hphys_in, hslots_in, by omega, by omega⟩
              v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
              v5_ipm_do prog_steps_block
              v5_branch hcz
              · ipm goal apply by ih fr curCh rest_f' pa_ch sa_ch v8_new (by omega) (by omega) (by omega) (hv8_eq.trans hv8') hloop' hbud'
                dsimp only [ChLivePre]; ipm frame!
              · exfalso; simp [hret0] at hcz
          · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
      | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

set_option hygiene false in
local macro "ch_dk_err_close" hdk:term:max bupdTac:tactic wpFn:ident "[" extraArg:term:max* "]" : tactic =>
  `(tactic| (
    have hlin : mode = .linear := chLoopBudgetU_lin_of_dk_err hgt $hdk hbud
    subst hlin
    have ⟨hp3, hs3, _, _, hpa_rem, hsa_rem, _, _⟩ := ch_lin_err_slack (by omega) hgt hbud
    obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt $hdk hloop_eq
    $bupdTac
    ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs rest_f
    ipm update intro
    ipm have hvec consuming [hdata, hvs] by hreclose_vec
    ipm have hpq consuming [hvn, hch, hin] by
      pq_reclose_chain_flex false fr block (ab 0) curM curCh
        (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
    ipm goal apply by $wpFn deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      { curM with chain := some curCh } $extraArg* pa_ch sa_ch rfl (herr_to_dec em hem) hab hsret_b
      (by omega) (by omega) (by omega) (by omega)
    dsimp only [ChErrPre]; ipm frame!))

set_option hygiene false in
local macro "ch_dispatch" fn:ident "[" preArgs:term:max* "]" : tactic =>
  `(tactic| (
    ipm goal apply by $fn deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      hreclose_vec hab hbs_max hsret_b curM paBase saBase rest rest_ch0 len_ch ch0 chFuel ih
      herr_to_dec hr0_le_bs hdv0 hlen_le fr curCh cur_ch rest_f $preArgs*
    dsimp only [ChLivePre]; ipm frame!))

/-- `B32..B38, B44..B46`: validate decoded `Chain` key and dispatch to Tags 1..6 or `skipField`. -/
private theorem wp_ds_32
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (keyVal : BitVec 64)
    (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hdv_k : decodeVarint cur_ch = .ok (keyVal, rest_f)) (hlt_dv : rest_f.length < cur_ch.length)
    (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap) (hv8' : v8'.truncate 64 = 1#64)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      32 (dsChainLoopArgs ab sretPtr v8' (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) ++ [.int .w64 keyVal]) := by
  have hab0 := hab.1
  dsimp only [ChLivePre]
  ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hu2c0]
  v5_ipm_do prog_steps_block
  v5_branch hhi
  · ch_dk_err_close (decodeKey_err_of_hi32 hdv_k (bne_iff_ne.mp hhi))
      (ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 142 _
        ⟨_, [(_, _), (_, _), (_, _)], _, _, _, _, _, rfl⟩)
      wp_ds_142 [keyVal]
  · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi
    v5_ipm_do prog_steps_block
    v5_branch hwt6
    · ch_dk_err_close (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (BitVec.ule_iff_le.mp hwt6)))
        (ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 143 _
          ⟨_, [(_, _), (_, _)], _, _, _, _, _, rfl⟩)
        wp_ds_143 [(keyVal &&& 7#64)]
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (fun h => hwt6 (BitVec.ule_iff_le.mpr h))
      v5_ipm_do prog_steps_block
      v5_branch htag0
      · ch_dk_err_close (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0))
          (ipm goal apply by dsWp_bupd_of_pures_br_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 144 165 _
            ⟨_, [(_, _), (_, _)], _, rfl⟩ dsWp_bupd_165)
          wp_ds_144 []
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by simpa using htag0
        obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        let tag : BitVec 32 := (keyVal.truncate 32) >>> 3
        have htag_lt29 : tag.toNat < 2 ^ 29 := by dsimp only [tag]; bv_omega
        v5_ipm_do prog_steps_block
        v5_branch hgt3
        · have hgt3_n : 3 < tag.toNat := (signed_gt3_iff htag_lt29).mp (by simpa [tag] using hgt3)
          v5_ipm_do prog_steps_block
          v5_branch ht4
          · have ht4_eq : tag = 4#32 := by simpa [tag] using ht4
            ch_dispatch wp_ds_55 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 (by rwa [← ht4_eq]) hloop_eq hbud]
          · have ht4_ne : tag ≠ 4#32 := by simpa [tag] using ht4
            v5_ipm_do prog_steps_block
            v5_branch ht5
            · have ht5_eq : tag = 5#32 := by simpa [tag] using ht5
              ch_dispatch wp_ds_63 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hwt_lt (by rwa [← ht5_eq]) hloop_eq hbud]
            · have ht5_ne : tag ≠ 5#32 := by simpa [tag] using ht5
              v5_ipm_do prog_steps_block
              v5_branch ht6
              · have ht6_ne : tag ≠ 6#32 := by simpa [tag] using ht6
                have hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32 ∧ tag ≠ 4#32 ∧ tag ≠ 5#32 ∧ tag ≠ 6#32 :=
                  ⟨fun h => by rw [h] at hgt3_n; exact absurd hgt3_n (by decide),
                   fun h => by rw [h] at hgt3_n; exact absurd hgt3_n (by decide),
                   fun h => by rw [h] at hgt3_n; exact absurd hgt3_n (by decide), ht4_ne, ht5_ne, ht6_ne⟩
                ch_dispatch wp_ds_57 [tag wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hdk hne hloop_eq hbud]
              · have ht6_eq : tag = 6#32 := by simpa [tag] using ht6
                ch_dispatch wp_ds_47 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 (by rwa [← ht6_eq]) hloop_eq hbud]
        · have hle3_n : tag.toNat ≤ 3 := by
            have h := mt (signed_gt3_iff htag_lt29).mpr (by simpa [tag] using hgt3); omega
          v5_ipm_do prog_steps_block
          v5_branch ht1
          · have ht1_eq : tag = 1#32 := by simpa [tag] using ht1
            ch_dispatch wp_ds_51 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hwt_lt (by rwa [← ht1_eq]) hloop_eq hbud]
          · have ht1_ne : tag ≠ 1#32 := by simpa [tag] using ht1
            v5_ipm_do prog_steps_block
            v5_branch ht2
            · have ht2_eq : tag = 2#32 := by simpa [tag] using ht2
              ch_dispatch wp_ds_59 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hwt_lt (by rwa [← ht2_eq]) hloop_eq hbud]
            · have ht2_ne : tag ≠ 2#32 := by simpa [tag] using ht2
              v5_ipm_do prog_steps_block
              v5_branch ht3
              · have ht3_ne : tag ≠ 3#32 := by simpa [tag] using ht3
                have hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32 ∧ tag ≠ 4#32 ∧ tag ≠ 5#32 ∧ tag ≠ 6#32 :=
                  ⟨ht1_ne, ht2_ne, ht3_ne,
                   fun h => by rw [h] at hle3_n; exact absurd hle3_n (by decide),
                   fun h => by rw [h] at hle3_n; exact absurd hle3_n (by decide),
                   fun h => by rw [h] at hle3_n; exact absurd hle3_n (by decide)⟩
                ch_dispatch wp_ds_57 [tag wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hdk hne hloop_eq hbud]
              · have ht3_eq : tag = 3#32 := by simpa [tag] using ht3
                have hdk3 : decodeKey cur_ch = .ok ((3#32, wt_f), rest_f) := by rwa [← ht3_eq]
                obtain ⟨epBaseP, epBaseS, hlinks_bud, hlinks_adv⟩ :=
                  chLoopBudgetU_links_enter (by omega) hgt hlt_dv hdk3 hbud
                have herr_ep : ∀ e, mergeMessage ChainEpochPB.mergeField wt_f default rest_f 99 = .error e →
                    spqrDecodeState bs = .error .stateDecode := by
                  intro e he
                  have hmf : ChainPB.mergeField curCh 3#32 wt_f rest_f 99 = .error e := by
                    simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeRepeatedMessage,
                      he, Bind.bind, Except.bind]
                  obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField
                    hdv0 hlen_le hgt hdk3 hmf hloop_eq
                  exact herr_to_dec em hem
                have hok30 : wt_f = .lengthDelimited →
                    ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                      curM epBaseP epBaseS fr curCh rest_f
                      (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) := by
                  rintro rfl ep rest_f' pa' sa' v8'' hmf hlt_rf hv8'' hlin_b hcan_b
                  have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk3 hmf hloop_eq
                  have hbud' := hlinks_adv ep rest_f' pa' sa' hmf hlin_b hcan_b
                  exact ih fr { curCh with links := curCh.links ++ [ep] } rest_f' pa' sa' v8''
                    (by omega) (by omega) (by simp; omega) hv8'' hloop' hbud'
                ipm goal apply by wp_ds_39 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                  hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f wt_f keyVal
                  (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) pa_ch sa_ch v8'
                  (by omega) hv8' hwt_tr8 (by omega) hlinks_bud herr_ep hok30
                dsimp only [ChLivePre]; ipm frame!

end ChInner

/-- `B30`: inductive `ChainPB::merge` loop (`B30 -> B31 -> B32` / `B127 -> wp_ds_123` or `B128`). -/
private theorem wp_ds_30 (topFuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell topFuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest rest_ch0 : List (BitVec 8))
    (len_ch : BitVec 64) (ch0 : ChainPB) (paBase saBase : Nat)
    (hch0 : ch0 = curM.chain.getD default)
    (hne_cur : cur ≠ []) (hcur_fuel : cur.length - 1 ≤ topFuel) (hcur_le_bs : cur.length ≤ bs.length)
    (hr_lt_cur : rest.length < cur.length) (hr0_lt : rest_ch0.length < rest.length)
    (hr0_drop : rest_ch0 = bs.drop (bs.length - rest_ch0.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hdk_top : decodeKey cur = .ok ((2#32, .lengthDelimited), rest))
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
    (hdv0 : decodeVarint rest = .ok (len_ch, rest_ch0)) (hlen_le : len_ch.toNat ≤ rest_ch0.length)
    (hbud_exit : ∀ ch' pa_ch sa_ch,
      mergeMessage ChainPB.mergeField .lengthDelimited ch0 rest 100 = .ok (ch', rest_ch0.drop len_ch.toNat) →
      (mode = .linear →
        physAvail - deps.topStepPhys * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ pa_ch ∧
        slotsAvail - deps.topStepSlots * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ sa_ch) →
      (mode = .canon → paBase ≤ pa_ch ∧ saBase ≤ sa_ch) →
      TopLoopBudgetU deps bs physAvail slotsAvail { curM with chain := some ch' }
        (rest_ch0.drop len_ch.toNat) pa_ch sa_ch) :
    ∀ chFuel : Nat,
      ChB30IH deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
        curM paBase saBase rest_ch0 len_ch ch0 chFuel := by
  have herr_to_dec : ∀ e, mergeMessage ChainPB.mergeField .lengthDelimited ch0 rest 100 = .error e →
      spqrDecodeState bs = .error .stateDecode := by
    intro e he
    have hm_opt : mergeMessage ChainPB.mergeField .lengthDelimited (curM.chain.getD default) rest 100 = .error e := by
      rwa [← hch0]
    have hmf_top : PqRatchetState.mergeField curM 2#32 .lengthDelimited rest 100 = .error e := by
      simp [PqRatchetState.mergeField, mergeOptMessage_err hm_opt, Bind.bind, Except.bind]
    exact spqrDecodeState_err_of_loopBin hbs_ne (hloop_top.trans (topLoopBin_err_of_field hne_cur hdk_top hmf_top))
  intro chFuel
  induction chFuel using Nat.strongRecOn with
  | ind chFuel ih_strong =>
    intro fr curCh cur_ch pa_ch sa_ch v8' hfuel hcur_le hlinks hv8' hloop_eq hbud
    have hab0 := hab.1
    have hstk := deps.calleeStackU_bounds
    have hmax_lt := deps.codec.h_maxWireLen_lt
    have hcur_max : cur_ch.length ≤ deps.codec.maxWireLen := by omega
    dsimp only [ChLivePre]
    ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hu2c0]
    ipm have exists R_cur, [pure hcur_drop, h158, hRcur, pure hcur_back] consuming hcur by
      subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs cur_ch
    have ha158 : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by bv_omega
    ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur_ch.length))) ha158)
    v5_ipm_do prog_steps_block
    v5_branch hls
    · have hle_lim : cur_ch.length ≤ rest_ch0.length - len_ch.toNat := by
        have h : BitVec.ofNat 64 cur_ch.length ≤ BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat) :=
          BitVec.ule_iff_le.mp hls
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; exact h
      v5_ipm_do prog_steps_block
      v5_branch heq
      · have heq_lim : cur_ch.length = rest_ch0.length - len_ch.toNat :=
          (ofNat_eq_iff (by omega) (by omega)).mp (by simpa using heq)
        have hcur_eq_drop : cur_ch = rest_ch0.drop len_ch.toNat :=
          sub_cursor_eq_drop hcur_drop hr0_drop (by omega) hlen_le heq_lim
        have hmm := mergeMessage_ok_of_exit protoPrefixStep_chainPB_mergeField hdv0 hlen_le heq_lim hloop_eq
        have hm_opt : mergeMessage ChainPB.mergeField .lengthDelimited (curM.chain.getD default) rest 100 =
            .ok (curCh, rest_ch0.drop len_ch.toNat) := by rwa [← hch0]
        have hmf_top : PqRatchetState.mergeField curM 2#32 .lengthDelimited rest 100 =
            .ok ({ curM with chain := some curCh }, rest_ch0.drop len_ch.toNat) := by
          simp [PqRatchetState.mergeField, mergeOptMessage_ok hm_opt, Bind.bind, Except.bind]
        have hloop_next := hloop_top.trans (topLoopBin_step_ok hne_cur hdk_top hmf_top)
        have ⟨hlin_ex, hcan_ex⟩ := chLoopBudgetU_exit hlen_le heq_lim hbud
        have hbud_next := hbud_exit curCh pa_ch sa_ch hmm hlin_ex hcan_ex
        have hdrop_len : (rest_ch0.drop len_ch.toNat).length = rest_ch0.length - len_ch.toNat := List.length_drop
        ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur_ch.length))) ha158.symm)
        ipm have hcur' consuming [h158, hRcur] by hcur_back
        ipm have hpq consuming [hvn, hch, hin] by
          pq_reclose_chain_flex (mode == .canon) fr block (ab 0) curM curCh
            (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
        rw [hcur_eq_drop] at hcur_drop ⊢
        v5_ipm_do (rw [← hdrop_len])
        ipm goal apply by wp_ds_123 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell topFuel
          hB2 hreclose_vec hab hbs_ne (by omega) hsret_b { curM with chain := some curCh }
          (rest_ch0.drop len_ch.toNat) pa_ch sa_ch v8' (by omega) (by omega) hcur_drop
          (by dsimp only [pqMaxVecLen] at hvec_cur ⊢; omega)
          (by dsimp only [pqChainLinksLen]; omega) hv8' hbud_next hloop_next
        ipm frame!
      · have hne_lim : cur_ch.length ≠ rest_ch0.length - len_ch.toNat := fun h => by rw [h] at heq; simp at heq
        have hlin : mode = .linear := chLoopBudgetU_lin_of_eof hle_lim hne_lim hbud
        subst hlin; rcases hbud with ⟨hp_in, hs_in, hpa_ch, hsa_ch⟩
        have := top_linear_slack (show cur_ch.length ≤ bs.length by omega) hp_in hpa_ch
        have := top_linear_slack (show cur_ch.length ≤ bs.length by omega) hs_in hsa_ch
        have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
        obtain ⟨em, hem⟩ := mergeMessage_err_of_eof protoPrefixStep_chainPB_mergeField
          hdv0 hlen_le hle_lim hne_lim hloop_eq
        ipm goal apply by dsWp_bupd_of_pures_br_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 128 165 _
          ⟨_, [(_, _), (_, _)], _, rfl⟩ dsWp_bupd_165
        ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur_ch.length))) ha158.symm)
        ipm have hcur' consuming [h158, hRcur] by hcur_back
        ipm update [hu160, ha1] consuming [hu150, hcur'] by forget_sub_cursor ab dataPtr bs cur_ch
        ipm update intro
        ipm have hvec consuming [hdata, hvs] by hreclose_vec
        ipm have hpq consuming [hvn, hch, hin] by
          pq_reclose_chain_flex false fr block (ab 0) curM curCh
            (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
        ipm goal apply by wp_ds_128 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          { curM with chain := some curCh } pa_ch sa_ch rfl (herr_to_dec em hem) hab hsret_b
          (by omega) (by omega)
          (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega)
          (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega)
        dsimp only [ChErrPre]; ipm frame!
    · have hgt : rest_ch0.length - len_ch.toNat < cur_ch.length := by
        have h : ¬ (BitVec.ofNat 64 cur_ch.length ≤ BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) :=
          fun hle => hls (BitVec.ule_iff_le.mpr hle)
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur_ch.length))) ha158.symm)
      ipm have hcur' consuming [h158, hRcur] by hcur_back
      have ⟨hdv_p, hdv_s, hdv_ok⟩ := chLoopBudgetU_has_varint (by omega) hgt hbud
      have hdv := ds_call_decodeVarint (mcs := deps.calleeStackU) (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur_ch
        pa_ch sa_ch deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack hstk.2.2.1
        (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur_ch
          pa_ch sa_ch hcur_max hdv_ok)
      v5_ipm_do prog_steps_block
      ipm exit
      prog_ext_call hdv with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
          OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
          ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) curCh ∗
          OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
          ptsToUninit sretPtr 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250)
      · ipm enter as [_, [[[[[[[[[hcur', hu2c0], hh], hsret], hin], hch], hvn], hvs], hdata], hu150]]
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
                      rcases hdv_k : decodeVarint cur_ch with edv | ⟨keyVal, rest_f⟩
                      · dsimp only
                        ipm enter as [[exists pa', exists sa', [pure hpe, h1_p, hu150_16, hdata', herr, hh']],
                          [hu150, hvs, hvn, hch, hin, hsret, hu2c0]]
                        rcases hpe with ⟨hret0_1, hpa', hsa'⟩
                        have hdk_none : (decodeKey cur_ch).toOption = none := by
                          unfold decodeKey; simp [hdv_k, Bind.bind, Except.bind, Except.toOption]
                        have hlin : mode = .linear := chLoopBudgetU_lin_of_dk_err hgt hdk_none hbud
                        subst hlin
                        have ⟨_, _, hp_v2, hs_v2, _, _, hpa_v, hsa_v⟩ := ch_lin_err_slack (by omega) hgt hbud
                        obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk_none hloop_eq
                        v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                        v5_ipm_do prog_steps_block
                        v5_branch hbit
                        · ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 167 _
                            ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                          ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                          ipm update intro
                          have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                              ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                          ipm have hvec consuming [hdata', hvs] by hreclose_vec
                          ipm have hpq consuming [hvn, hch, hin] by
                            pq_reclose_chain_flex false fr block (ab 0) curM curCh
                              (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                          ipm goal apply by wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                            { curM with chain := some curCh } ret1 0 pa' sa' rfl (by decide)
                            (herr_to_dec em hem) hab hsret_b (by omega) (by omega) (by omega) (by omega)
                          rw [← hu160_m]; ipm frame!
                        · exfalso; simp [hret0_1] at hbit
                      · dsimp only
                        ipm enter as [[pure hpok, hcur'', hdata', hh'], [hu150, hvs, hvn, hch, hin, hsret, hu2c0]]
                        rcases hpok with ⟨hret0_0, hret1_kv⟩
                        subst hret1_kv
                        have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
                        v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                        v5_ipm_do prog_steps_block
                        v5_branch hbit
                        · exfalso; simp [hret0_0] at hbit
                        · have ih' := ih_strong (cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1) (by omega)
                          ipm goal apply by wp_ds_32 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                            hreclose_vec hab hbs_max hsret_b curM paBase saBase rest rest_ch0 len_ch ch0
                            (cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1) ih' herr_to_dec (by omega) hdv0 hlen_le
                            fr curCh cur_ch rest_f ret1 pa_ch sa_ch v8_new (by omega) hcur_le hgt hdv_k hlt_dv hlinks
                            (hv8_eq.trans hv8') hloop_eq hbud
                          dsimp only [ChLivePre]; ipm frame!
                    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                  | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
            | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

/-! ## 3. Exported Tag 2 Entry (`wp_ds_15`: `B15..B20`, `B29` -> `wp_ds_30`) -/

/-- `B15`: Tag 2 (`PqRatchetState.chain`) entry -> optional `ChainPB` init (`B16`),
wire-type check (`B17 -> B145`), length varint (`B18 -> B19 -> B20 -> B167`),
underflow check (`B29 -> B164`), and `ChainPB::merge` loop (`wp_ds_30`). -/
public theorem wp_ds_15 (topFuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell topFuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (wt : WireType) (keyVal : BitVec 64)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hne_cur : cur ≠ []) (hcur_fuel : cur.length - 1 ≤ topFuel) (hcur_le_bs : cur.length ≤ bs.length)
    (hr_lt_cur : rest.length < cur.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64) (hwt_tr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk_top : decodeKey cur = .ok ((2#32, wt), rest))
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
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
      15 (.int .w64 (keyVal &&& 7#64) :: dsLoopArgs ab sretPtr v8) := by
  have hab0 := hab.1
  have hstk := deps.calleeStackU_bounds
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hr_max : rest.length ≤ deps.codec.maxWireLen := by omega
  let ch0 := curM.chain.getD default
  have hlinks0 : ch0.links.length + rest.length ≤ deps.maxEpochCap := by
    dsimp only [ch0, pqChainLinksLen] at hlinks_cur ⊢
    rcases h : curM.chain with _ | c
    · change ([] : List ChainEpochPB).length + rest.length ≤ deps.maxEpochCap
      rw [h] at hlinks_cur; simp at hlinks_cur ⊢; omega
    · rw [h] at hlinks_cur; simp at hlinks_cur ⊢; omega
  have hlin_err : mode = .linear →
      2 * prostErrStepPhys ≤ curPhys ∧ 2 * prostErrStepSlots ≤ curSlots ∧
      deps.codec.varintPhys + prostErrStepPhys ≤ curPhys ∧
      deps.codec.varintSlots + prostErrStepSlots ≤ curSlots ∧
      physAvail - deps.physNeedU bs ≤ curPhys - 2 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ curSlots - 2 * prostErrStepSlots ∧
      physAvail - deps.physNeedU bs ≤ curPhys - deps.codec.varintPhys - prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ curSlots - deps.codec.varintSlots - prostErrStepSlots := by
    intro hm; subst hm; rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
    have := top_linear_slack hcur_le_bs hp_in hpa
    have := top_linear_slack hcur_le_bs hs_in hsa
    have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
    have := deps.codec.stepPhys_bounds; have := deps.codec.stepSlots_bounds
    have hpos : 0 < cur.length := List.length_pos_iff.mpr hne_cur
    have hm1 : deps.topStepPhys * 1 ≤ deps.topStepPhys * cur.length := Nat.mul_le_mul_left _ (by omega)
    have hm2 : deps.topStepSlots * 1 ≤ deps.topStepSlots * cur.length := Nat.mul_le_mul_left _ (by omega)
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU,
      SpqrDecodeStateDepsU.topStepPhys, SpqrDecodeStateDepsU.topStepSlots] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have herr_top : ∀ e, mergeMessage ChainPB.mergeField wt ch0 rest 100 = .error e →
      spqrDecodeState bs = .error .stateDecode := by
    intro e he
    have hmf : PqRatchetState.mergeField curM 2#32 wt rest 100 = .error e := by
      simp [PqRatchetState.mergeField, mergeOptMessage_err he, Bind.bind, Except.bind]
    exact spqrDecodeState_err_of_loopBin hbs_ne (hloop_top.trans (topLoopBin_err_of_field hne_cur hdk_top hmf))
  have cont_17 :
      (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM (mode == .canon) ch0 rest curPhys curSlots ∗
       ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
        17 (.int .w64 (keyVal &&& 7#64) :: dsLoopArgs ab sretPtr v8) := by
    dsimp only [ChLivePre]
    ipm enter as [[hu150, hcur, hdata, hvs, hvn, hch, hin, hsret, hh], hu2c0]
    v5_ipm_do prog_steps_block
    v5_branch hne2
    · have hwt_ne : wt ≠ .lengthDelimited := by
        intro h; subst h
        have htr : (keyVal &&& 7#64).truncate 8 = 2#8 := by simpa [WireType.toU32] using hwt_tr8.symm
        have heq2 : (keyVal &&& 7#64) = 2#64 := (and7_eq2_iff_truncate8 keyVal).mpr htr
        rw [heq2] at hne2; simp at hne2
      have hmf : PqRatchetState.mergeField curM 2#32 wt rest 100 =
          .error (.unexpectedWireType .lengthDelimited wt) := by
        simp [PqRatchetState.mergeField,
          mergeOptMessage_err (mergeMessage_err_of_wt ChainPB.mergeField (curM.chain.getD default) rest 100 hwt_ne),
          Bind.bind, Except.bind]
      have hlin : mode = .linear := topLoopBudgetU_lin_of_field_err hne_cur hdk_top hmf hbud
      subst hlin; have ⟨hp2, hs2, _, _, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
      have hdec := herr_top _ (mergeMessage_err_of_wt ChainPB.mergeField ch0 rest 100 hwt_ne)
      ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 145 _
        ⟨_, [(_, _), (_, _), (_, _), (_, _), (_, _), (_, _), (_, _)], _, _, _, _, _, rfl⟩
      ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs rest
      ipm update intro
      ipm have hvec consuming [hdata, hvs] by hreclose_vec
      ipm have hpq consuming [hvn, hch, hin] by
        pq_reclose_chain_flex false false block (ab 0) curM ch0
          (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
      ipm goal apply by wp_ds_145 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
        { curM with chain := some ch0 } (keyVal &&& 7#64) curPhys curSlots rfl hdec hab hsret_b
        hp2 hs2 hpa_rem hsa_rem
      dsimp only [ChErrPre]; ipm frame!
    · have heq2 : keyVal &&& 7#64 = 2#64 := by simpa using hne2
      have hwt_ld : wt = .lengthDelimited := by
        have htr : wt.toU32.truncate 8 = 2#8 := hwt_tr8.trans ((and7_eq2_iff_truncate8 keyVal).mp heq2)
        cases wt <;> first | rfl | (exfalso; revert htr; decide)
      subst hwt_ld
      have ⟨hdv_p, hdv_s, hdv_ok⟩ :
          deps.codec.varintPhys ≤ curPhys ∧ deps.codec.varintSlots ≤ curSlots ∧
          (mode = .linear ∨ ∃ len r0, decodeVarint rest = .ok (len, r0)) := by
        cases mode with
        | linear => have ⟨_, _, hp, hs, _, _, _, _⟩ := hlin_err rfl; exact ⟨by omega, by omega, Or.inl rfl⟩
        | canon =>
          have ⟨hvp, hvs⟩ := deps.codec.h_canon_varint rfl
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmc, _, _, _, _, _, _⟩ := top_chain_canon_peel hne_cur hdk_top hbud
          obtain ⟨_, len, r0, _, _, _, hdv, _, _, _⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
          exact ⟨by omega, by omega, Or.inr ⟨len, r0, hdv⟩⟩
      have hdv := ds_call_decodeVarint (mcs := deps.calleeStackU) (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
        curPhys curSlots deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack hstk.2.2.1
        (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
          curPhys curSlots hr_max hdv_ok)
      v5_ipm_do prog_steps_block
      ipm exit
      prog_ext_call hdv with (ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
          OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
          ChainFlexOwn (mode == .canon) (mode == .canon) block (ab 0 + 0x190#64) ch0 ∗
          OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
          ptsToUninit sretPtr 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250)
      · ipm enter as [_, [[[[[[[[[hh, hu2c0], hsret], hin], hch], hvn], hvs], hdata], hcur], hu150]]
        ipm goal split left [hcur, hdata, hh]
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
                      rcases hdv0 : decodeVarint rest with edv | ⟨len_ch, rest_ch0⟩
                      · dsimp only
                        ipm enter as [[exists pa', exists sa', [pure hpe, h1_p, hu150_16, hdata', herr, hh']],
                          [hu150, hvs, hvn, hch, hin, hsret, hu2c0]]
                        rcases hpe with ⟨hret0_1, hpa', hsa'⟩
                        ipm have [pure hne0, herr] consuming herr by err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)
                        have hmf : PqRatchetState.mergeField curM 2#32 .lengthDelimited rest 100 = .error edv := by
                          simp [PqRatchetState.mergeField,
                            mergeOptMessage_err (mergeMessage_err_of_dv ChainPB.mergeField (curM.chain.getD default) 99 hdv0),
                            Bind.bind, Except.bind]
                        have hlin : mode = .linear := topLoopBudgetU_lin_of_field_err hne_cur hdk_top hmf hbud
                        subst hlin; have ⟨_, _, hp_v1, hs_v1, _, _, hpa_v, hsa_v⟩ := hlin_err rfl
                        have hdec := herr_top edv (mergeMessage_err_of_dv ChainPB.mergeField ch0 99 hdv0)
                        v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                        v5_ipm_do prog_steps_block
                        v5_branch hbz
                        · exfalso; simp [hret0_1] at hbz
                        · v5_ipm_do prog_steps_block
                          v5_branch hcz
                          · exfalso; exact hne0 (by simpa using hcz)
                          · v5_ipm_do prog_steps_block
                            ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 167 _
                              ⟨_, [(_, _)], _, _, _, _, _, rfl⟩
                            ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
                            ipm update intro
                            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                                ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                            ipm have hvec consuming [hdata', hvs] by hreclose_vec
                            ipm have hpq consuming [hvn, hch, hin] by
                              pq_reclose_chain_flex false false block (ab 0) curM ch0
                                (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                            ipm goal apply by wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                              { curM with chain := some ch0 } ret1 0 pa' sa' rfl (by decide) hdec hab hsret_b
                              (by omega) (by omega) (by omega) (by omega)
                            rw [← hu160_m]; ipm frame!
                      · dsimp only
                        ipm enter as [[pure hpok, hcur', hdata', hh'], [hu150, hvs, hvn, hch, hin, hsret, hu2c0]]
                        rcases hpok with ⟨hret0_0, hret1_len⟩
                        subst hret1_len
                        have ⟨hr0_lt, _⟩ := decodeVarint_suffix hdv0
                        v5_ipm_do (refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8_new hv8_eq => ?_)
                        v5_ipm_do prog_steps_block
                        v5_branch hbz
                        · ipm have exists R_cur, [pure hr0_drop, h158, hRcur, pure hcur_back] consuming hcur' by
                            subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_ch0
                          have ha158 : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by bv_omega
                          ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 rest_ch0.length))) ha158)
                          v5_ipm_do prog_steps_block
                          v5_branch hcc
                          · have hgt_len : rest_ch0.length < ret1.toNat := by
                              have h : BitVec.ofNat 64 rest_ch0.length < ret1 := BitVec.ult_iff_lt.mp hcc
                              rw [BitVec.lt_def, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (show rest_ch0.length < 2 ^ 64 by omega)] at h; exact h
                            have hmf : PqRatchetState.mergeField curM 2#32 .lengthDelimited rest 100 = .error .bufferUnderflow := by
                              simp [PqRatchetState.mergeField,
                                mergeOptMessage_err (mergeMessage_err_of_underflow ChainPB.mergeField (curM.chain.getD default) 99 hdv0 hgt_len),
                                Bind.bind, Except.bind]
                            have hlin : mode = .linear := topLoopBudgetU_lin_of_field_err hne_cur hdk_top hmf hbud
                            subst hlin; have ⟨hp2, hs2, _, _, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
                            have hdec := herr_top .bufferUnderflow
                              (mergeMessage_err_of_underflow ChainPB.mergeField ch0 99 hdv0 hgt_len)
                            ipm goal apply by dsWp_bupd_of_pures_br_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 164 165 _
                              ⟨_, [(_, _)], _, rfl⟩ dsWp_bupd_165
                            ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 rest_ch0.length))) ha158.symm)
                            ipm have hcur'' consuming [h158, hRcur] by hcur_back
                            ipm update [hu160, ha1] consuming [hu150, hcur''] by forget_sub_cursor ab dataPtr bs rest_ch0
                            ipm update intro
                            ipm have hvec consuming [hdata', hvs] by hreclose_vec
                            ipm have hpq consuming [hvn, hch, hin] by
                              pq_reclose_chain_flex false false block (ab 0) curM ch0
                                (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
                            ipm goal apply by wp_ds_164 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                              { curM with chain := some ch0 } curPhys curSlots rfl hdec hab hsret_b
                              hp2 hs2 hpa_rem hsa_rem
                            dsimp only [ChErrPre]; ipm frame!
                          · have hlen_le : ret1.toNat ≤ rest_ch0.length := by
                              have h : ¬ (BitVec.ofNat 64 rest_ch0.length < ret1) :=
                                fun hlt => hcc (BitVec.ult_iff_lt.mpr hlt)
                              rw [BitVec.lt_def, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (show rest_ch0.length < 2 ^ 64 by omega)] at h; omega
                            have hsub_eq : BitVec.ofNat 64 rest_ch0.length - ret1 =
                                BitVec.ofNat 64 (rest_ch0.length - ret1.toNat) := sub_len_bv (by omega) hlen_le
                            obtain ⟨paBase, saBase, hch_bud0, hbud_exit⟩ :=
                              chLoopBudgetU_enter (ch0 := ch0) rfl hne_cur hdk_top hr_lt_cur hdv0 hr0_lt hlen_le hbud
                            ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 rest_ch0.length))) ha158.symm)
                            ipm have hcur'' consuming [h158, hRcur] by hcur_back
                            v5_ipm_do (rw [hsub_eq])
                            ipm goal apply by wp_ds_30 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                              topFuel hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest_ch0 ret1 ch0
                              paBase saBase rfl hne_cur hcur_fuel hcur_le_bs hr_lt_cur hr0_lt hr0_drop hvec_cur
                              hdk_top hloop_top hdv0 hlen_le hbud_exit
                              (rest_ch0.length - (rest_ch0.length - ret1.toNat))
                              (mode == .canon) ch0 rest_ch0 curPhys curSlots v8_new
                              (Nat.le_refl _) (Nat.le_refl _) (by omega) (hv8_eq.trans hv8) rfl hch_bud0
                            dsimp only [ChLivePre]; ipm frame!
                        · exfalso; simp [hret0_0] at hbz
                    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                  | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
            | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
  ipm enter as [hu150, hcur, hdata, hvs, hpq, hu2c0, hsret, hh]
  ipm have [pure hbpq, hvn, hopt_ch, hin] consuming hpq by pqRatchetState_open block (ab 0) curM
  rcases hch_opt : curM.chain with _ | ch
  · have hch0_def : ch0 = default := by dsimp only [ch0]; rw [hch_opt]; rfl
    ipm have exists tail, [pure htp, h0, h8] consuming hopt_ch by optChain_none_open block (ab 0)
    rcases htp with ⟨hb80, htail⟩
    v5_ipm_do prog_steps_block
    v5_branch hne
    · exfalso; revert hne; decide
    · v5_ipm_do (prog_enter; prog_pure_n 17)
      ipm goal apply by wpOps_progStore_bupd
      ipm update [hu190, [hu198, [hu1a0, [hu1b0, [hu1b8, [hu1c0, [hu1d0, [ht8, hu1dc]]]]]]]] consuming [h0, h8] by
        optChain_none_prep_bupd (ab 0) htail
      ipm update intro
      have ha198 : ab 0 + 0x198#64 = (ab 0 + 0x190#64) + 8#64 := by bv_omega
      have ha1a0 : ab 0 + 0x1a0#64 = (ab 0 + 0x160#64) + 0x40#64 := by bv_omega
      have ha1b8 : ab 0 + 0x1b8#64 = (ab 0 + 0x160#64) + 0x58#64 := by bv_omega
      have ha1c0 : ab 0 + 0x1c0#64 = (ab 0 + 0x160#64) + 0x60#64 := by bv_omega
      have ha1d0 : ab 0 + 0x1d0#64 = (ab 0 + 0x160#64) + 0x70#64 := by bv_omega
      ipm have hu198 consuming hu198 by Entails.of_eq (congrArg (fun a => ptsToUninit a 8) ha198)
      ipm have hu1a0 consuming hu1a0 by Entails.of_eq (congrArg (fun a => ptsToUninit a 16) ha1a0)
      ipm have hu1b8 consuming hu1b8 by Entails.of_eq (congrArg (fun a => ptsToUninit a 8) ha1b8)
      ipm have hu1c0 consuming hu1c0 by Entails.of_eq (congrArg (fun a => ptsToUninit a 16) ha1c0)
      ipm have hu1d0 consuming hu1d0 by Entails.of_eq (congrArg (fun a => ptsToUninit a 4) ha1d0)
      v5_ipm_do prog_steps_block
      ipm goal apply by cont_17
      rw [hch0_def]; dsimp only [ChLivePre]; ipm frame
      ipm goal apply by chainFlex_default_of_b16 (mode == .canon) (mode == .canon) block (ab 0)
        (tail8 := (tail.drop 60).take 8) hb80 (by simp [htail])
      rw [ha198, ha1a0, ha1b8, ha1c0, ha1d0]; ipm frame!
  · have hlin : mode = .linear := by
      cases hm : mode with
      | linear => rfl
      | canon =>
        subst hm; obtain ⟨hnone, _⟩ := top_chain_canon_peel hne_cur hdk_top hbud
        rw [hch_opt] at hnone; cases hnone
    subst hlin
    have hch0_eq : ch0 = ch := by dsimp only [ch0]; rw [hch_opt]; rfl
    ipm have hch_p consuming hopt_ch by optChain_some_open block (ab 0) ch
    ipm have exists cap, exists R_c, [pure hcap63, h0, hRc, pure hback] consuming hch_p by
      chainPB_expose_cap block (ab 0 + 0x190#64) ch
    v5_ipm_do prog_steps_block
    v5_branch hne
    · ipm have hch_own consuming [h0, hRc] by hback
      ipm have hch_fl consuming hch_own by chainPBOwn_to_flex_false block (ab 0 + 0x190#64) ch
      ipm goal apply by cont_17
      rw [hch0_eq]; dsimp only [ChLivePre]; ipm frame!
    · exfalso; exact cap_add_one_ne_zero hcap63 (by by_contra h; exact hne (bne_iff_ne.mpr h))

end ChainBlocks

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain
