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
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain
import GeneratedLean.SpqrAtoms
import GeneratedLean.VDec.SpqrV5DecodeStateDecomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# SPQR v1.6.0 `spqr::decode_state` V5 Entry, Top-Level Loop, & `AbiCallOk` (`ProtoDecodeStateLoop`)

ProofLib V5 (`ProofLib.Arm64.V5` + `wpBlockTerm` + `Arm64ProgLinked` +
`abiCallOk_of_wpProgCall_sret_first`) proof of `spqr_decode_state_deps_u_ok` (unified over
`BudgetMode`) and `spqr_decode_state_deps_ok` for `_RNvCs9vWyNfiRYgx_4spqr12decode_state`
(`spqrDecodeStateAtom`). Covers blocks `B0..B8`, `B25..B26`, composing
`ProtoDecodeStateEpilogue`, `ProtoDecodeStateVN`, and `ProtoDecodeStateChain`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU64 ptsToUninit
  sepConj_emp emp_sepConj sepConj_mono_left sepExists_intro
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_intro
)
open AtomSep.ObjLink (CodeAtom LinkPlacement roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (AtomVeneersLoaded fnSpecAt_mono atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId SymId CallConvId Val wpOps wpBlockTerm wpBlockStep)
open ProofLib.Core.V5 (MidProg progArch wpProgCall_enter)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx arm64V4Arch callConvToCallSig? FrameChunksAbLayout allocaRes
  atomLiveVeneersLoaded_of_atomVeneersLoaded
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_sret_first
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState spqrDecodeState)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType RECURSION_LIMIT decodeVarint decodeKey skipField
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word PqRatchetStatePBOwn PqRatchetStateResultOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  spqrDecodeStateAtom decodeVarint_suffix skipField_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (wt_not_lt6 wt_lt6 err_ptr_ne_zero)
open LibsignalBinary.Generated.Spqr (cst8_off0Atom cst8_off0AtomId)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeLoopCanon sub_decode_varint_u_ok sub_skip_field_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU pqRatchetStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDeps SpqrDecodeStateDepsU TopLoopBudgetU
  pqMaxVecLen pqChainLinksLen
  topLoopBudgetU_init topLoopBudgetU_has_varint topLoopBudgetU_lin_of_dk_err topLoopBudgetU_lin_of_skip
  spqrDecodeState_err_of_loopBin topLoopBin_err_of_dk topLoopBin_err_of_field topLoopBin_step_ok
  pqRatchetStatePBOwn_default_of_niche_pts
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (
  dsSelfSym dsSymAddr dsExt dsProg DsAllocaOk dsAllocaOk_1312 dsAllocaOk_of_frameChunks
  dsPost DsWp dsLoopArgs
  ptsToUninit_split_len ptsTo_u64_to_uninit add_bnd_v5
  wpOps_progStore_bupd wpOps_progLoad_bupd
  ds_call_decodeVarint ds_call_skipField
  ds_callee_target ds_syms_ok ds_dataRefs_ok
  forget_sub_cursor DsB2Cont
  wp_ds_122 wp_ds_129 wp_ds_130 wp_ds_131 wp_ds_132 wp_ds_134 wp_ds_179
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN (wp_ds_9 wp_ds_21)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (
  chain_epoch_grow_one_u_ok subCursor_expose_len
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain (wp_ds_15)
open GeneratedLean.VDec.SpqrV5DecodeStateDecomp (
  spqrDecodeState_cc spqrDecodeState_ccTable spqrDecodeState_hints spqrDecodeState_l2 spqrDecodeState_lowerSoundWith
)

/-! ## 1. Small Pure & V5 Helpers -/

private theorem and7_eq_wt_u64 {keyVal : BitVec 64} {wt : WireType}
    (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    keyVal &&& 7#64 = wt.toU32.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have htr := congrArg BitVec.toNat hwt_tr8
  have hwt_u32_lt : wt.toU32.toNat < 6 := by cases wt <;> decide
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htr
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  exact htr.symm

private theorem ofNat_eq_zero_of_lt {n : Nat} (hlt : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact this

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

private theorem wpOps_progPure_bupd {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {op : ProofLib.V4.CorePureOp} {args : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (hRest : ∀ env',
      (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest env' k) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest env' k) :
    (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.pure op args :: rest) env k) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.pure op args :: rest) env k := by
  let A := progArch arm64V4Arch .erased P ext cfg onExit
  change (|==> wpOps A .erased ext cfg ab onExit (.pure op args :: rest) env k) ⊢
    wpOps A .erased ext cfg ab onExit (.pure op args :: rest) env k
  dsimp only [wpOps, ProofLib.V4.wpOp]
  cases op with
  | bin bop w =>
    by_cases hdiv : bop.isDiv = true
    · simp only [hdiv, A.emitLeak_erased]
      change (|==> (emp ∗ wpOps A .erased ext cfg ab onExit rest _ k)) ⊢
        (emp ∗ wpOps A .erased ext cfg ab onExit rest _ k)
      rw [emp_sepConj]
      exact hRest _
    · simp only [hdiv, Bool.false_eq_true, ↓reduceIte]
      exact hRest _
  | _ => exact hRest _

private theorem wpOps_pures_bupd {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    (pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId))
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (hK : ∀ env',
      (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest env' k) ⊢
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

private theorem dsWp_bupd_of_pures_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (bid : Nat) (args : List Val)
    (hBlk : ∃ ps, ∃ pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId), ∃ sym cc argVars rest t,
      spqrDecodeState_l2.blocks[bid]? =
      some { params := ps, ops := pures.map (fun x => .pure x.1 x.2) ++ .call sym cc argVars :: rest, term := t }) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab bid args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  rcases hBlk with ⟨ps, pures, sym, cc, argVars, rest, t, hEq⟩
  rw [hEq, A.emitLeak_erased]
  change (|==> (emp ∗ wpOps A .erased _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps A .erased _ _ _ _ _ _ _)
  rw [emp_sepConj]
  exact wpOps_pures_bupd pures fun _ =>
    (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch dsProg
      (dsExt onExit pl ctx deps.calleeStackU) {} ab (fun o _ => onExit o) ..).elim_bupd

private theorem dsWp_bupd_of_pures_br {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (bid tgt : Nat) (args : List Val)
    (hBlk : ∃ ps, ∃ pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId), ∃ brArgs,
      spqrDecodeState_l2.blocks[bid]? =
      some { params := ps, ops := pures.map (fun x => .pure x.1 x.2), term := .br tgt brArgs })
    (hTgt : ∀ a,
      (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab tgt a) ⊢
        DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab tgt a) :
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
  dsimp only
  rw [← List.append_nil (List.map (fun x => ProofLib.V4.Op.pure x.1 x.2) pures)]
  refine wpOps_pures_bupd pures (rest := []) fun env' => ?_
  dsimp only [wpOps, ProofLib.V4.wpTerm]
  exact hTgt _

private theorem wpOps_progLoad_materialize_uninit {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
          (.load w addrVar :: rest) env k) :
    (ptsToUninit addr len ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k :=
  (ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad P ext cfg ab onExit w addrVar rest env k).elim_uninit
    addr len R h

private theorem ds_atomVeneersLoaded_of_atomNoVeneers {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {offs : List Nat}
    (hven : AtomNoVeneers pl atom.id offs)
    (hall : (atom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || offs.contains r.offset) = true := by decide) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  have hno : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt atom.id r.offset = none := by
    intro r hr hkind
    have hall' := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    simp only [hk, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hall'
    exact veneerAt_of_all hven hall'
  ipm enter as _
  ipm goal apply by atomVeneersLoaded_of_relocs hno
  ipm frame!

private theorem entails_ite_right {c : Prop} [Decidable c] {P Q R : SepProp}
    (ht : c → P ⊢ Q) (hf : ¬c → P ⊢ R) : P ⊢ if c then Q else R := by
  split_ifs with h
  · exact ht h
  · exact hf h

local macro "v5_branch" h:ident : tactic =>
  `(tactic| v5_ipm_do (refine entails_ite_right (fun $h => ?_) (fun $h => ?_)))

/-! ## 2. Top-Level Unknown Field (`B25..B26`) & Inductive Key Loop (`B2..B8`) -/

section OuterLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)

/-- `B25..B26`: unknown top-level field -> `skip_field(..., 100)` -> `B122` or `B134`. -/
private theorem wp_ds_25 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (tag : BitVec 32) (wt : WireType)
    (keyVal : BitVec 64) (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hne_cur : cur ≠ []) (hrest_fuel : rest.length ≤ fuel) (hcur_le : cur.length ≤ bs.length)
    (hr_lt_cur : rest.length < cur.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64) (hwt_tr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32)
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      25 (.int .w64 (keyVal &&& 7#64) :: dsLoopArgs ab sretPtr v8 ++ [.int .w64 (BitVec.zeroExtend 64 tag)]) := by
  have hlin : mode = .linear := topLoopBudgetU_lin_of_skip hne_cur hdk hne.1 hne.2.1 hne.2.2 hbud
  subst hlin
  have hsk_stk : deps.codec.skipStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl
    have h2 := deps.codec.baseCalleeStack_bounds.2.1; omega
  have hmax_lt := deps.codec.h_maxWireLen_lt
  rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hm_cur_p := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length by omega)
  have hm_cur_s := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length by omega)
  dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_in hs_in
  have hsk_call := ds_call_skipField (mcs := deps.calleeStackU)
    wt tag 100 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest curPhys curSlots
    deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack hsk_stk
    (sub_skip_field_u_ok deps.codec rfl wt tag 100 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
      curPhys curSlots (by omega))
  let F25 : SepProp :=
    ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
    PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
    ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160
  prog_enter; prog_pure_n 4
  prog_ext_call hsk_call with F25
  · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, F25]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hwt_tr8.symm, by bv_omega, by bv_omega, by decide, by decide, by omega, by omega⟩ Entails.rfl))
    sep_perm
  · intro rets
    dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    refine matchGprList_1_frame (rets := rets) fun retSk hrets => ?_
    subst hrets
    refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8' hv8'_eq => by
      ipm enter as [hpostSk, [hu150, hvs, hpq, hu2c0, hsret]]
      rcases hne with ⟨ht1, ht2, ht3⟩
      rcases hsk_r : skipField wt tag rest 100 with e_sk | rest'
      · dsimp only
        ipm have exists pa', exists sa', [pure hpe, h1_p, hu150_16, hdata', herr, hh'] from hyp hpostSk
        rcases hpe with ⟨hpa', hsa'⟩
        ipm have [pure hne0, herr] consuming herr by
          err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)
        have hmf : PqRatchetState.mergeField curM tag wt rest 100 = .error e_sk := by
          simp [PqRatchetState.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2,
            beq_false_of_ne ht3, hsk_r, Bind.bind, Except.bind]
        have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_field hne_cur hdk hmf))
        v5_ipm_do prog_steps_block
        v5_branch hcz
        · exfalso; exact hne0 (by simpa using hcz)
        · v5_ipm_do prog_steps_block
          ipm goal apply by dsWp_bupd_of_pures_br deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 134 179 _
            ⟨_, [(_, _), (_, _)], _, rfl⟩
            (fun a => dsWp_bupd_of_pures_call deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 179 a
              ⟨_, [(_, _), (_, _), (_, _), (_, _)], _, _, _, _, _, rfl⟩)
          ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
          ipm update intro
          have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
              ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
          ipm have hvec consuming [hdata', hvs] by hreclose_vec
          ipm goal apply by wp_ds_134 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
            curM retSk 0 pa' sa' rfl hdec hab hsret_b
            (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega)
            (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega)
          rw [← hu160_m]; ipm frame!
      · dsimp only
        ipm have [pure hret0, hcur', hdata', hh'] from hyp hpostSk
        have ⟨hle_sk, _⟩ := skipField_suffix hsk_r
        have hmf : PqRatchetState.mergeField curM tag wt rest 100 = .ok (curM, rest') := by
          simp [PqRatchetState.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2,
            beq_false_of_ne ht3, hsk_r, Bind.bind, Except.bind]
        have hloop' := hloop.trans (topLoopBin_step_ok hne_cur hdk hmf)
        have hbud' : TopLoopBudgetU deps bs physAvail slotsAvail curM rest' curPhys curSlots := by
          have hm1 := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length - rest'.length by omega)
          have hm2 := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length - rest'.length by omega)
          exact ⟨hp_in, hs_in, by omega, by omega⟩
        v5_ipm_do prog_steps_block
        v5_branch hcz
        · ipm have exists R_c, [pure hrest'_drop, h158, hRc, pure hback] consuming hcur' by
            subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs rest'
          ipm have hcur'' consuming [h158, hRc] by hback
          ipm goal apply by wp_ds_122 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
            hB2 hreclose_vec hab hbs_ne (by omega) hsret_b curM rest' curPhys curSlots v8'
            (by omega) (by omega) hrest'_drop (by omega) (by omega) (hv8'_eq.trans hv8) hbud' hloop'
          ipm frame!
        · exfalso; simp [hret0] at hcz

/-- `B2..B8`: inductive top-level `PqRatchetState::decode` key loop. -/
private theorem wp_ds_2 (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) :
    ∀ (fuel : Nat),
      DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih_strong =>
    intro curM cur curPhys curSlots v8 hne_cur hfuel hcur_le _hcur_drop hvec_cur hlinks_cur hv8 hbud hloop
    have hstk := deps.calleeStackU_bounds
    have hcur_pos : 0 < cur.length := List.length_pos_iff.mpr hne_cur
    have ⟨hdv_p, hdv_s, hdv_ok⟩ := topLoopBudgetU_has_varint hne_cur hbud
    have hlin_err : mode = .linear →
        prostErrStepPhys ≤ curPhys ∧ prostErrStepSlots ≤ curSlots ∧
        physAvail - deps.physNeedU bs ≤ curPhys - prostErrStepPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ curSlots - prostErrStepSlots ∧
        physAvail - deps.physNeedU bs ≤ curPhys - deps.codec.varintPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ curSlots - deps.codec.varintSlots := by
      intro hm; subst hm
      rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have hm1 := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length by omega)
      have hm2 := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length by omega)
      dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_in hs_in ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hdv_call := ds_call_decodeVarint (mcs := deps.calleeStackU)
      (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur curPhys curSlots
      deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack hstk.2.2.1
      (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur
        curPhys curSlots (by omega) hdv_ok)
    let F2 : SepProp :=
      ptsToUninit (ab 0) 0x150 ∗ VecShell ∗
      PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160
    prog_enter; prog_pure_n 2
    prog_ext_call hdv_call with F2
    · dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, F2]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by bv_omega, hdv_p, hdv_s⟩ Entails.rfl))
      sep_perm
    · intro rets
      dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
      refine matchGprList_2_frame (rets := rets) fun ret0 ret1 hrets => ?_
      subst hrets
      refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 rfl fun v8' hv8'_eq => by
        ipm enter as [hpostDv, [hu150, hvs, hpq, hu2c0, hsret]]
        rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
        · dsimp only
          ipm have exists pa', exists sa', [pure hpe, h1_p, hu150_16, hdata', herr, hh'] from hyp hpostDv
          rcases hpe with ⟨hret0_1, hpa', hsa'⟩
          have hdk_none : (decodeKey cur).toOption = none := by
            unfold decodeKey; simp [hdv_k, Bind.bind, Except.bind, Except.toOption]
          have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_none hbud
          subst hlin; have ⟨_, _, _, _, hpa_v, hsa_v⟩ := hlin_err rfl
          have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_none))
          v5_ipm_do prog_steps_block
          v5_branch hbit
          · ipm goal apply by dsWp_bupd_of_pures_call deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 179 _
              ⟨_, [(_, _), (_, _), (_, _), (_, _)], _, _, _, _, _, rfl⟩
            ipm update ha1 consuming h1_p by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
            ipm update intro
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            ipm have hvec consuming [hdata', hvs] by hreclose_vec
            ipm goal apply by wp_ds_179 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              curM ret1 0 pa' sa' rfl hdec hab hsret_b (by omega) (by omega)
            rw [← hu160_m]; ipm frame!
          · exfalso; simp [hret0_1] at hbit
        · dsimp only
          ipm have [pure hpok, hcur', hdata', hh'] from hyp hpostDv
          rcases hpok with ⟨hret0_0, hret1_kv⟩
          have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
          v5_ipm_do prog_steps_block
          v5_branch hbit
          · exfalso; simp [hret0_0] at hbit
          · rw [hret1_kv]
            v5_ipm_do prog_steps_block
            v5_branch hhi
            · have hdk_err := decodeKey_err_of_hi32 hdv_k (bne_iff_ne.mp hhi)
              have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_err hbud
              subst hlin; have ⟨hp1, hs1, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
              have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_err))
              ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 130 _
                ⟨_, [(_, _), (_, _), (_, _)], _, _, _, _, _, rfl⟩
              ipm update [hu160, ha1] consuming [hu150, hcur'] by forget_sub_cursor ab dataPtr bs rest
              ipm update intro
              ipm have hvec consuming [hdata', hvs] by hreclose_vec
              ipm goal apply by wp_ds_130 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                curM keyVal curPhys curSlots rfl hdec hab hsret_b hp1 hs1 hpa_rem hsa_rem
              ipm frame!
            · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi
              v5_ipm_do prog_steps_block
              v5_branch hwt6
              · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (by
                  simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hwt6; omega)
                have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_err hbud
                subst hlin; have ⟨hp1, hs1, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
                have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_err))
                ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 131 _
                  ⟨_, [(_, _), (_, _)], _, _, _, _, _, rfl⟩
                ipm update [hu160, ha1] consuming [hu150, hcur'] by forget_sub_cursor ab dataPtr bs rest
                ipm update intro
                ipm have hvec consuming [hdata', hvs] by hreclose_vec
                ipm goal apply by wp_ds_131 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                  curM (keyVal &&& 7#64) curPhys curSlots rfl hdec hab hsret_b hp1 hs1 hpa_rem hsa_rem
                ipm frame!
              · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := by
                  simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hwt6; omega
                v5_ipm_do prog_steps_block
                v5_branch htag0
                · have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)
                  have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_err hbud
                  subst hlin; have ⟨hp1, hs1, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
                  have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_err))
                  ipm goal apply by dsWp_bupd_of_pures_br deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 132 133 _
                    ⟨_, [(_, _), (_, _)], _, rfl⟩
                    (fun a => dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 133 a
                      ⟨_, [(_, _), (_, _)], _, _, _, _, _, rfl⟩)
                  ipm update [hu160, ha1] consuming [hu150, hcur'] by forget_sub_cursor ab dataPtr bs rest
                  ipm update intro
                  ipm have hvec consuming [hdata', hvs] by hreclose_vec
                  ipm goal apply by wp_ds_132 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                    curM curPhys curSlots rfl hdec hab hsret_b hp1 hs1 hpa_rem hsa_rem
                  ipm frame!
                · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by simpa using htag0
                  obtain ⟨wt, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
                  let tag : BitVec 32 := (keyVal.truncate 32) >>> 3
                  have ih_next := ih_strong (cur.length - 1) (by omega)
                  v5_ipm_do prog_steps_block
                  v5_branch ht3
                  · have ht3_eq : tag = 3#32 := by simpa [tag] using ht3
                    rw [and7_eq_wt_u64 hwt_lt hwt_tr8]
                    ipm goal apply by wp_ds_21 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                      (cur.length - 1) ih_next hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt
                      curPhys curSlots v8' (by omega) hlt_dv hcur_le hvec_cur hlinks_cur (hv8'_eq.trans hv8)
                      (by rwa [← ht3_eq]) hbud hloop
                    ipm frame!
                  · have ht3_ne : tag ≠ 3#32 := by simpa [tag] using ht3
                    v5_ipm_do prog_steps_block
                    v5_branch ht2
                    · have ht2_eq : tag = 2#32 := by simpa [tag] using ht2
                      ipm goal apply by wp_ds_15 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                        (cur.length - 1) ih_next hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt
                        keyVal curPhys curSlots v8' hne_cur (Nat.le_refl _) hcur_le hlt_dv hvec_cur hlinks_cur
                        (hv8'_eq.trans hv8) hwt_tr8 (by rwa [← ht2_eq]) hbud hloop
                      ipm frame!
                    · have ht2_ne : tag ≠ 2#32 := by simpa [tag] using ht2
                      v5_ipm_do prog_steps_block
                      v5_branch ht1
                      · have ht1_ne : tag ≠ 1#32 := by simpa [tag] using ht1
                        ipm goal apply by wp_ds_25 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                          (cur.length - 1) ih_next hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest tag wt
                          keyVal curPhys curSlots v8' hne_cur (by omega) hcur_le hlt_dv hvec_cur hlinks_cur
                          (hv8'_eq.trans hv8) hwt_tr8 hdk ⟨ht1_ne, ht2_ne, ht3_ne⟩ hbud hloop
                        ipm frame!
                      · have ht1_eq : tag = 1#32 := by simpa [tag] using ht1
                        rw [and7_eq_wt_u64 hwt_lt hwt_tr8]
                        ipm goal apply by wp_ds_9 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                          (cur.length - 1) ih_next hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt
                          curPhys curSlots v8' (by omega) hlt_dv hcur_le hvec_cur hlinks_cur (hv8'_eq.trans hv8)
                          (by rwa [← ht1_eq]) hbud hloop
                        ipm frame!

end OuterLoop

/-! ## 3. Entry Block (`B0..B1`), `Arm64ProgLinked`, & Top-Level `AbiCallOk` -/

/-- Pack initialized `B1` stack stores into `ProstSubCursorOwn` + `PqRatchetStatePBOwn ... default`
and enter `wp_ds_2`. -/
private theorem wp_ds_1_handoff {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)
    {t1 t2 t3 : List (BitVec 8)}
    (hreclose_vec : (ptsTo bufPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hbuf_b : bufPtr.toNat + bs.length ≤ 2 ^ 64)
    (hp_need : deps.physNeedU bs ≤ physAvail) (hs_need : deps.slotsNeedU bs ≤ slotsAvail)
    (hcan : mode = .canon →
      (mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100).isSome = true)
    (ht1 : t1.length = 40) (ht2 : t2.length = 72) (ht3 : t3.length = 216) :
    (ptsToUninit (ab 0) 0x150 ∗
     ptsTo (ab 1) .full (leBytes64 (ab 0 + 0x150#64)) ∗
     ptsTo (ab 0 + 0x150#64) .full (leBytes64 bufPtr) ∗
     ptsTo (ab 0 + 0x158#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
     ptsTo (ab 0 + 0x160#64) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (ab 0 + 0x168#64) .full t1 ∗
     ptsTo (ab 0 + 0x190#64) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (ab 0 + 0x198#64) .full t2 ∗
     ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
     ptsTo (ab 0 + 0x1e8#64) .full t3 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsTo bufPtr dq bs ∗ VecShell ∗
     ptsToUninit sretPtr 0x160 ∗
     heap physAvail slotsAvail) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      2 (dsLoopArgs ab sretPtr ((1#64).zeroExtend 128)) := by
  have hab0 := hab.1
  have hab1 := hab.2.1
  ipm enter as [hu150, ha1, h150, h158, h160, ht1_p, h190, ht2_p, h1e0, ht3_p, hu2c0, hdata, hvs, hsret, hh]
  have hcur_init :
      (ptsTo (ab 1) .full (leBytes64 (ab 0 + 0x150#64)) ∗
       ptsTo (ab 0 + 0x150#64) .full (leBytes64 bufPtr) ∗
       ptsTo (ab 0 + 0x158#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ⊢
      ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) bufPtr bs bs := by
    refine Entails.trans ?_ (prostSubCursorOwn_init (ab 1) (ab 0 + 0x150#64) bufPtr bs)
    unfold ProstBufCursorOwn ptsToU64
    rw [show (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 by rw [BitVec.add_assoc]; rfl]
    refine pure_sepConj_intro_left
      ⟨hab1, add_bnd_v5 (p := ab 0) (off := 0x150) (sz := 16) (by omega), hbuf_b⟩ ?_
    ipm enter as [a, b, c]; ipm frame!
  have hpq_init :
      (ptsTo (ab 0 + 0x160#64) .full (leBytes64 vecNoneNicheWord) ∗
       ptsTo (ab 0 + 0x168#64) .full t1 ∗
       ptsTo (ab 0 + 0x190#64) .full (leBytes64 vecNoneNicheWord) ∗
       ptsTo (ab 0 + 0x198#64) .full t2 ∗
       ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
       ptsTo (ab 0 + 0x1e8#64) .full t3) ⊢
      PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full default := by
    have h := pqRatchetStatePBOwn_default_of_niche_pts block (ab 0 + 0x160#64)
      (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)) ht1 ht2 ht3
    rw [show (ab 0 + 0x160#64) + 8#64 = ab 0 + 0x168#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x160#64) + 0x38#64 = ab 0 + 0x198#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x160#64) + 0x88#64 = ab 0 + 0x1e8#64 by rw [BitVec.add_assoc]; rfl] at h
    dsimp only [ptsToU64] at h
    ipm enter as [a, b, c, d, e, f]; ipm goal apply by h; ipm frame!
  ipm have hcur consuming [ha1, h150, h158] by hcur_init
  ipm have hpq consuming [h160, ht1_p, h190, ht2_p, h1e0, ht3_p] by hpq_init
  ipm goal apply by wp_ds_2 deps vecHdrPtr sretPtr bufPtr dq bs physAvail slotsAvail ab VecShell
    hreclose_vec hab hbs_ne hbs_max hsret_b bs.length
    default bs physAvail slotsAvail _ hbs_ne (Nat.le_refl _) (Nat.le_refl _) (by simp)
    (by have := deps.h_maxWire_le_vec; change 0 + bs.length ≤ _; omega)
    (by have := deps.h_maxWire_le_epoch; change 0 + bs.length ≤ _; omega)
    (by decide) (topLoopBudgetU_init deps hp_need hs_need hcan) rfl
  ipm frame!

private theorem wp_ds_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (hLayout : FrameChunksAbLayout spqrDecodeState_hints.frameSize spqrDecodeState_hints.chunks ab)
    (hvec_b : vecHdrPtr.toNat + 24 ≤ 2 ^ 64) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hbs_lt62 : bs.length < 2 ^ 62)
    (hp_need : deps.physNeedU bs ≤ physAvail) (hs_need : deps.slotsNeedU bs ≤ slotsAvail)
    (hcan : mode = .canon →
      (mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100).isSome = true) :
    (ctx ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap physAvail slotsAvail ∗
     allocaRes spqrDecodeState_l2.allocas ab) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      0 [.int .w64 sretPtr, .int .w64 vecHdrPtr] := by
  have hall_eq : allocaRes spqrDecodeState_l2.allocas ab =
      (⌜(ab 0).toNat + 1296 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1296 ∗
       ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) := rfl
  rw [hall_eq, sepConj_emp]
  ipm enter as [hctx, hsret, hvec, hh, [pure hab0, ha0, pure hab1, ha1]]
  have hab : DsAllocaOk ab := dsAllocaOk_of_frameChunks hLayout hab0 hab1
  have hu0_split : ptsToUninit (ab 0) 1296 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1288) := by
    rw [show (1296 : Nat) = 8 + 1288 from rfl]
    exact ptsToUninit_split_len (ab 0) 8 1288 (by decide)
  have hopen_vec : SpqrByteVecOwn block vecHdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
        ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
            else emp)) := Entails.rfl
  ipm have exists cap, exists bufPtr, [pure hvp, hcap, hbuf, hlen, hrest_vec] consuming hvec by hopen_vec
  rcases hvp with ⟨_, hlen_cap, hcap_63, hbuf_ne, hbuf_b⟩
  ipm have [ha0_8, ha0_rest] consuming ha0 by Entails.of_eq hu0_split
  by_cases hbs_nil : bs = []
  · have hreclose_empty :
        (ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
         ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
         ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
         (if cap = 0 then emp
          else ptsTo bufPtr dq bs ∗
            (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
             else emp))) ⊢
        SpqrByteVecOwn block vecHdrPtr dq bs := by
      unfold SpqrByteVecOwn ptsToU64
      ipm enter as [a, b, c, d]; ipm goal exists cap; ipm goal exists bufPtr
      ipm goal split; · exact ⟨hvec_b, hlen_cap, hcap_63, hbuf_ne, hbuf_b⟩
      · ipm frame!
    have hsret_sp : ptsToUninit sretPtr 0x160 =
        (ptsToUninit sretPtr 8 ∗
         ptsToUninit (sretPtr + 8#64) 40 ∗
         ptsToUninit (sretPtr + 0x30#64) 8 ∗
         ptsToUninit (sretPtr + 0x38#64) 72 ∗
         ptsToUninit (sretPtr + 0x80#64) 8 ∗
         ptsToUninit (sretPtr + 0x88#64) 216) := by
      rw [show (0x160 : Nat) = 8 + (40 + (8 + (72 + (8 + 216)))) from rfl]
      repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
      simp only [BitVec.add_assoc]; rfl
    ipm have [hs0, hs8, hs30, hs38, hs80, hs88] consuming hsret by Entails.of_eq hsret_sp
    v5_ipm_do (prog_enter; prog_pure_n 3; prog_store; prog_pure_n 4)
    ipm exit
    refine Entails.trans ?_ (wpOps_progLoad_materialize_uninit (sretPtr + 8#64) 40
      (ptsToUninit (sretPtr + 0x38#64) 72 ∗ ptsToUninit (sretPtr + 0x88#64) 216 ∗
       ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 0x30#64) 8 ∗ ptsToUninit (sretPtr + 0x80#64) 8 ∗
       ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 1288 ∗ ptsToUninit (ab 1) 8 ∗
       ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
       ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
       ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
       (if cap = 0 then emp
        else ptsTo bufPtr dq bs ∗
          (if dq = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
           else emp)) ∗
       heap physAvail slotsAvail)
      fun t1 ht1 =>
      Entails.trans ?_ (wpOps_progLoad_materialize_uninit (sretPtr + 0x38#64) 72
        (ptsTo (sretPtr + 8#64) .full t1 ∗ ptsToUninit (sretPtr + 0x88#64) 216 ∗
         ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 0x30#64) 8 ∗ ptsToUninit (sretPtr + 0x80#64) 8 ∗
         ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 1288 ∗ ptsToUninit (ab 1) 8 ∗
         ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
         ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
         ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
         (if cap = 0 then emp
          else ptsTo bufPtr dq bs ∗
            (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
             else emp)) ∗
         heap physAvail slotsAvail)
        fun t2 ht2 =>
        Entails.trans ?_ (wpOps_progLoad_materialize_uninit (sretPtr + 0x88#64) 216
          (ptsTo (sretPtr + 8#64) .full t1 ∗ ptsTo (sretPtr + 0x38#64) .full t2 ∗
           ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 0x30#64) 8 ∗ ptsToUninit (sretPtr + 0x80#64) 8 ∗
           ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 1288 ∗ ptsToUninit (ab 1) 8 ∗
           ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
           ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
           ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
           (if cap = 0 then emp
            else ptsTo bufPtr dq bs ∗
              (if dq = .full then
                ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
               else emp)) ∗
           heap physAvail slotsAvail)
          fun t3 ht3 => ?_)))
    · sep_perm
    · sep_perm
    · sep_perm
    · ipm enter as [ht3_p, ht1_p, ht2_p, hs0, hs30, hs80, ha0_8, ha0_rest, ha1, hcap, hbuf, hlen, hrest_vec, hh]
      v5_ipm_do prog_steps_block
      v5_branch hlen0
      · ipm goal apply by dsWp_bupd_of_pures_store deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 129 _
          ⟨_, [(_, _), (_, _)], _, _, _, _, _, rfl⟩
        ipm update hu0_8 consuming ha0_8 by ptsTo_u64_to_uninit (ab 0) 0#64
        ipm update intro
        ipm have hvec' consuming [hcap, hbuf, hlen, hrest_vec] by hreclose_empty
        ipm goal apply by wp_ds_129 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab t1 t2 t3
          hbs_nil hab hsret_b ht1 ht2 ht3
        rw [hu0_split]; ipm frame!
      · exfalso; apply hlen0; simp [hbs_nil]
  · v5_ipm_do prog_steps_block
    v5_branch hlen0
    · exfalso; exact hbs_nil (List.eq_nil_of_length_eq_zero (ofNat_eq_zero_of_lt (by omega) (by simpa using hlen0)))
    · have hcap_ne : cap ≠ 0 := by
        have hpos : 0 < bs.length := List.length_pos_iff.mpr hbs_nil; omega
      simp only [hcap_ne, ↓reduceIte]
      ipm have [hdata, hbuf_tail] from hyp hrest_vec
      let VecShell : SepProp :=
        ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
        ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
         else emp)
      have hreclose_vec : (ptsTo bufPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs := by
        unfold SpqrByteVecOwn VecShell ptsToU64
        ipm enter as [hd, a, b, c, d]; ipm goal exists cap; ipm goal exists bufPtr
        simp only [hcap_ne, ↓reduceIte]
        ipm goal split; · exact ⟨hvec_b, hlen_cap, hcap_63, hbuf_ne, hbuf_b⟩
        · ipm frame!
      have hro_bytes : cst8_off0Atom.bytes = leBytes64 1#64 := by decide
      have hro_pts : ctx ⊢
          ptsTo ((progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {}
            (fun o _ => onExit o)).symAddr (dsExt onExit pl ctx deps.calleeStackU) 0)
            .discarded (leBytes64 1#64) := by
        change ctx ⊢ ptsTo (pl.atomAddr cst8_off0AtomId) .discarded (leBytes64 1#64)
        rw [← hro_bytes]
        exact Entails.trans deps.h_ro_cst8_0 (roDataAtomLoaded_noRelocs (by rfl) (by decide))
      ipm have hro consuming hctx by hro_pts
      have hu_b1 : ptsToUninit (ab 0 + 8#64) 1288 =
          (ptsToUninit (ab 0 + 8#64) 0x148 ∗
           ptsToUninit (ab 0 + 0x150#64) 8 ∗
           ptsToUninit (ab 0 + 0x158#64) 8 ∗
           ptsToUninit (ab 0 + 0x160#64) 8 ∗
           ptsToUninit (ab 0 + 0x168#64) 40 ∗
           ptsToUninit (ab 0 + 0x190#64) 8 ∗
           ptsToUninit (ab 0 + 0x198#64) 72 ∗
           ptsToUninit (ab 0 + 0x1e0#64) 8 ∗
           ptsToUninit (ab 0 + 0x1e8#64) 216 ∗
           ptsToUninit (ab 0 + 0x2c0#64) 0x250) := by
        rw [show (1288 : Nat) = 0x148 + (8 + (8 + (8 + (40 + (8 + (72 + (8 + (216 + 0x250)))))))) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      ipm have [hu148, hu150, hu158, hu160, hu168, hu190, hu198, hu1e0, hu1e8, hu2c0] consuming ha0_rest by
        Entails.of_eq hu_b1
      v5_ipm_do (prog_enter; prog_pure_n 2)
      let R_b1 : SepProp :=
        ptsTo ((progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {}
          (fun o _ => onExit o)).symAddr (dsExt onExit pl ctx deps.calleeStackU) 0) .discarded (leBytes64 1#64) ∗
        ptsToUninit sretPtr 0x160 ∗ heap physAvail slotsAvail ∗ ptsToUninit (ab 1) 8 ∗
        ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
        ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr dq bs ∗
        (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) ∗
        ptsTo (ab 0) .full (leBytes64 0#64) ∗
        ptsToUninit (ab 0 + 8#64) 0x148 ∗ ptsToUninit (ab 0 + 0x150#64) 8 ∗
        ptsToUninit (ab 0 + 0x158#64) 8 ∗ ptsToUninit (ab 0 + 0x160#64) 8 ∗
        ptsToUninit (ab 0 + 0x190#64) 8 ∗ ptsToUninit (ab 0 + 0x1e0#64) 8 ∗
        ptsToUninit (ab 0 + 0x2c0#64) 0x250
      ipm exit
      refine Entails.trans ?_ (wpOps_progLoad_materialize_uninit (ab 0 + 0x168#64) 40
        (ptsToUninit (ab 0 + 0x198#64) 72 ∗ ptsToUninit (ab 0 + 0x1e8#64) 216 ∗ R_b1)
        fun t1 ht1 =>
        Entails.trans ?_ (wpOps_progLoad_materialize_uninit (ab 0 + 0x198#64) 72
          (ptsTo (ab 0 + 0x168#64) .full t1 ∗ ptsToUninit (ab 0 + 0x1e8#64) 216 ∗ R_b1)
          fun t2 ht2 =>
          Entails.trans ?_ (wpOps_progLoad_materialize_uninit (ab 0 + 0x1e8#64) 216
            (ptsTo (ab 0 + 0x168#64) .full t1 ∗ ptsTo (ab 0 + 0x198#64) .full t2 ∗ R_b1)
            fun t3 ht3 => ?_)))
      · dsimp only [R_b1]
        refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
        sep_perm
      · sep_perm
      · sep_perm
      · dsimp only [R_b1]
        ipm enter as [ht3_p, ht1_p, ht2_p, hro', hsret, hh, ha1, hcap, hbuf, hlen, hdata, hbuf_tail, ha0_8, hu148, hu150, hu158, hu160, hu190, hu1e0, hu2c0]
        ipm have ha1 consuming ha1 by Entails.of_eq (congrArg (fun a => ptsToUninit a 8) hab.2.2.symm)
        v5_ipm_do prog_steps_block
        rw [dsAllocaOk_1312 hab,
          show word64OfBytesLE (List.take ProofLib.V4.MemW.w64.bytes (List.drop 0 (leBytes64 1#64))) 0 = 1#64 by decide]
        ipm have ha1 consuming H by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (ab 0 + 0x150#64))) hab.2.2)
        ipm goal apply by dsWp_bupd_of_pures_call deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 2 _
          ⟨_, [(_, _), (_, _)], _, _, _, _, _, rfl⟩
        ipm update hu0_8 consuming ha0_8 by ptsTo_u64_to_uninit (ab 0) 0#64
        ipm update intro
        have hu150_m : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 0x148) = ptsToUninit (ab 0) 0x150 :=
          (ptsToUninit_split_len (ab 0) 8 0x148 (by decide)).symm
        ipm goal apply by wp_ds_1_handoff deps vecHdrPtr sretPtr bufPtr dq bs physAvail slotsAvail ab VecShell
          hreclose_vec hab hbs_nil hbs_max hsret_b (by omega) hp_need hs_need hcan ht1 ht2 ht3
        rw [← hu150_m]
        dsimp only [VecShell, vecNoneNicheWord, nicheMinus3Word, Val.encodeLE]
        ipm frame!

private theorem ds_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs selfStk : Nat} (hle : mcs ≤ selfStk) :
    Arm64ExtSound onExit ctx (dsExt onExit pl ctx mcs)
      (fun s => if s == dsSelfSym then selfStk else mcs) .sysv := by
  intro s cId c sig sp hCall hCc hSig
  by_cases hSelf : s = dsSelfSym
  · subst hSelf
    simp only [beq_self_eq_true, ↓reduceIte] at hSig
    have hMono : ∃ sig0, callConvToCallSig? c mcs .sysv = some sig0 ∧
        sig0.stackNeed ≤ sig.stackNeed ∧
        sig0.argLocs = sig.argLocs ∧
        sig0.retLocs = sig.retLocs ∧
        sig0.flavor = sig.flavor := by
      match cId with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        dsimp only [dsExt, spqrDecodeState_ccTable, GeneratedLean.VDec.SpqrV5DecodeStateDecomp.spqrDecodeState_ccEntries,
          ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
        injection hCc with hEq; subst hEq
        dsimp only [callConvToCallSig?] at hSig
        injection hSig with hSigEq; subst hSigEq
        exact ⟨_, rfl, hle, rfl, rfl, rfl⟩
      | n + 8 =>
        dsimp only [dsExt, spqrDecodeState_ccTable, GeneratedLean.VDec.SpqrV5DecodeStateDecomp.spqrDecodeState_ccEntries,
          ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
        simp only [beq_false_of_ne (show (0 : Nat) ≠ n + 8 by omega),
          beq_false_of_ne (show (1 : Nat) ≠ n + 8 by omega),
          beq_false_of_ne (show (2 : Nat) ≠ n + 8 by omega),
          beq_false_of_ne (show (3 : Nat) ≠ n + 8 by omega),
          beq_false_of_ne (show (4 : Nat) ≠ n + 8 by omega),
          beq_false_of_ne (show (5 : Nat) ≠ n + 8 by omega),
          beq_false_of_ne (show (6 : Nat) ≠ n + 8 by omega),
          beq_false_of_ne (show (7 : Nat) ≠ n + 8 by omega)] at hCc
        cases hCc
    rcases hMono with ⟨sig0, hSig0, hStk, hArgs, hRets, hFlav⟩
    refine Entails.trans (hCall c sig0 hCc hSig0) ?_
    exact fnSpecAt_mono (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hStk hArgs hRets hFlav
  · have hne : (s == dsSelfSym) = false := beq_false_of_ne hSelf
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hSig
    exact hCall c sig hCc hSig

private theorem ds_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block) :
    Arm64ProgLinked onExit ctx dsProg (dsExt onExit pl ctx deps.calleeStackU)
      (fun s => if s == dsSelfSym then deps.stackNeedU else deps.calleeStackU) .sysv := by
  have hle : deps.calleeStackU ≤ deps.stackNeedU := by
    dsimp only [SpqrDecodeStateDepsU.stackNeedU]; omega
  have hVen : ctx ⊢ AtomVeneersLoaded spqrDecodeStateAtom pl :=
    ds_atomVeneersLoaded_of_atomNoVeneers deps.h_ven_ds
  refine arm64ProgLinked_add (cc := spqrDecodeState_cc)
    (arm64ProgLinked_empty (ds_ext_sound hle))
    rfl ?_
  intro envCtx hSymAddr _hInd hCcs hCalls
  simp only [dsSelfSym, beq_self_eq_true, ↓reduceIte]
  have hStackEq : deps.stackNeedU = spqrDecodeState_hints.frameSize + deps.calleeStackU := rfl
  rw [hStackEq]
  exact spqrDecodeState_lowerSoundWith
    onExit pl ctx envCtx deps.calleeStackU (fun _ => deps.calleeStackU)
    deps.h_code_ds hVen
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hC => by
      have ⟨hTgt, hWeak⟩ := ds_callee_target pl desc hMem
      have hNeSelf : desc.sym ≠ dsSelfSym := by
        simp only [spqrDecodeState_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hFlav : desc.flavor = .sysv := by
        simp only [spqrDecodeState_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hFlav] at hSig
      have hFn := hCalls desc.sym desc.ccId calleeCc sig spec hCc
        (by simp [beq_false_of_ne hNeSelf, hSig]) hC
      exact ⟨hWeak, by rwa [← hTgt]⟩)
    (by rw [hSymAddr]; exact ds_syms_ok pl)
    (by rw [hSymAddr]; exact ds_dataRefs_ok pl)

public section

/-- Verified unified `0-sorry` `AbiCallOk` contract for `spqr::decode_state` (`spqrDecodeStateAtom`)
parameterized over `BudgetMode` and `SpqrDecodeStateDepsU`. -/
theorem spqr_decode_state_deps_u_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hcan : mode = .canon →
      (mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100).isSome = true) :
    AbiCallOk onExit (pl.atomAddr spqrDecodeStateAtom.id) ctx
      (spqrDecodeStateSpec heap block vecHdrPtr sretPtr dq bs
        physAvail slotsAvail (deps.physNeedU bs) (deps.slotsNeedU bs)
        deps.stackNeedU) := by
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    ⌜xs = [vecHdrPtr] ∧ x8 = sretPtr ∧
      vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecHdrPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      bs.length < 2 ^ 62 ∧
      deps.physNeedU bs ≤ physAvail ∧ deps.slotsNeedU bs ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x160 ∗
    SpqrByteVecOwn block vecHdrPtr dq bs ∗
    heap physAvail slotsAvail
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - deps.physNeedU bs ≤ physAfter ∧ slotsAvail - deps.slotsNeedU bs ≤ slotsAfter⌝ ∗
      PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗
      heap physAfter slotsAfter
  refine abiCallOk_of_wpProgCall_sret_first
    (tp := 0#64) (sym := dsSelfSym) (ccId := 0) (cc := spqrDecodeState_cc) (nArgs := 1)
    (ds_prog_linked deps) rfl (by simp [dsSelfSym, spqrDecodeStateSpec])
    preFn postFn
    (fun rb => by
      dsimp only [spqrDecodeStateSpec, preFn, ProofLib.Arm64.V5.aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨hx0, hx8, h1, h2, h3, h4, h5, h6, h7⟩ => ?_
      exact pure_sepConj_intro_left ⟨by simp [hx0], hx8, h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  intro x8 xs hxsLen
  rcases xs with _ | ⟨x0, _ | _⟩
  · cases hxsLen
  · dsimp only [preFn]
    ipm enter as [hctx, [pure hpre, hsret, hvec, hh]]
    rcases hpre with ⟨hx0, hx8, hvec_b, _, hsret_b, _, hbs_lt62, hp_need, hs_need⟩
    injection hx0 with hx0; subst x0; subst x8
    ipm exit
    refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_
    rw [emp_sepConj]
    have hLookup : dsProg.fns dsSelfSym =
        some { fn := spqrDecodeState_l2, cc := 0,
               abPred := FrameChunksAbLayout spqrDecodeState_hints.frameSize spqrDecodeState_hints.chunks } := by
      simp [dsProg, MidProg.add]
    refine wpProgCall_enter (A := arm64V4Arch) hLookup rfl fun ab hLayout => ?_
    change (((ctx ∗ ptsToUninit sretPtr 0x160) ∗ SpqrByteVecOwn block vecHdrPtr dq bs) ∗ heap physAvail slotsAvail) ∗
        ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic spqrDecodeState_l2.allocas ab ⊢ _
    rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
    refine Entails.trans ?_ (wp_ds_0 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      hLayout hvec_b hsret_b hbs_max hbs_lt62 hp_need hs_need hcan)
    sep_perm
  · cases hxsLen

private noncomputable def spqrDecodeStateDepsToU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrDecodeStateDeps onExit pl ctx m) :
    SpqrDecodeStateDepsU onExit pl ctx .linear m.Heap m.Block where
  codec := spqrProtoCodecDepsToU deps.codec
  maxEpochCap := deps.maxEpochCap
  h_maxWire_le_vec := deps.h_maxWire_le_vec
  h_maxWire_le_epoch := deps.h_maxWire_le_epoch
  h_maxEpochCap_req := fun _ => deps.h_maxEpochCap_req
  growEpochPhys := deps.growEpochPhys
  growEpochSlots := deps.growEpochSlots
  growEpochStack := 112 + Nat.max deps.codec.allocStack deps.codec.reallocStack
  dropPqStack := deps.dropPqStack
  dropInnerStack := deps.dropInnerStack
  v1MergeStack := deps.v1MergeStack
  h_canon_stacks := fun h => nomatch h
  h_lin_growEpochStack := fun _ => Nat.le_refl _
  h_ro_cst8_0 := deps.h_ro_cst8_0
  h_code_ds := deps.h_code_ds
  h_ven_ds := deps.h_ven_ds
  h_code_cp := deps.h_code_cp
  h_ven_cp := deps.h_ven_cp
  h_code_ed := deps.h_code_ed
  h_ven_ed := deps.h_ven_ed
  memcpy_ok := deps.memcpy_ok
  grow_epoch_ok := fun hdrPtr bufPtr links pa sa hmax _ =>
    chain_epoch_grow_one_u_ok deps hdrPtr bufPtr links pa sa hmax
  drop_pq_ok := fun _ => deps.drop_pq_ok
  drop_opt_inner_ok := fun _ => deps.drop_opt_inner_ok
  merge_v1_ok := fun wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa hb hv _ =>
    deps.merge_v1_ok wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa hb hv
  merge_v1_vec_le := deps.merge_v1_vec_le

/-- Verified `0-sorry` `AbiCallOk` contract for `spqr::decode_state` (`spqrDecodeStateAtom`)
given `deps : SpqrDecodeStateDeps onExit pl ctx m`. -/
theorem spqr_decode_state_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrDecodeStateDeps onExit pl ctx m)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) :
    AbiCallOk onExit (pl.atomAddr spqrDecodeStateAtom.id) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs
        physAvail slotsAvail (deps.physNeed bs.length) (deps.slotsNeed bs.length)
        deps.stackNeed) :=
  spqr_decode_state_deps_u_ok (spqrDecodeStateDepsToU deps) vecHdrPtr sretPtr dq bs
    physAvail slotsAvail hbs_max (fun h => nomatch h)

end

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop
