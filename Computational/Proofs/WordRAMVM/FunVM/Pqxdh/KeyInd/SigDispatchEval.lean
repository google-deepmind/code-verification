/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigGenSpkEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigSessHandlersEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigMiscHandlersEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval

/-!
# `SigDispatchEval` — Entry `sigHandleFn` Dispatch, `SigRespUsedInv` Preservation, & `fitsW`

Proves `EvalOk` for the 2nd entry function `sigHandleFn` (`SigProg.lean`), dispatching all 14
`KeyIndQuery` tags plus the `forgery.isSome` freeze guard, with split RO (`mOff → mOff + 1`) vs
online (`mOn → mOn + 1`) `FCost` bounds, `SigRespUsedInv` preservation across all 14 handlers,
and `FVal.fitsW w` preservation on return values via `sigVMStateToFVal_fitsW`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDispatchEval

open OracleComp
open _root_.SignalPqxdh (PrimQuery SigQuery DdhQuery Bytes Setup QueryBudget KeyIndQuery
  KeyIndResponse SessionId primSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.SignalPqxdh.Security.FgGapDh (parseRoSecrets)
open MainSecurity (Fits)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FEnv FVar FStmt FFunc FProg FCost OracleHandler
  mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (optToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle
  SigCostBounded DdhCostBounded)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (mkRespNone keyIndQueryToFVal
  keyIndRespToFVal sessionIdToFVal preKeyBundleToFVal handshakeHdrToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort primUnitStep
  primUnitBulk primUnitHeap)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery queryBytesLe
  respBytesLe keyIndRespToFVal_fitsW)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (effTargetOrd sigHandleFn sigFProg
  idSigHandleInitPrin idSigHandleCorruptIK idSigHandleGenSPK idSigHandleGenOPK
  idSigHandleInitiate idSigHandleAccept idSigHandleTestSess idSigHandleRevealSess
  idSigHandleRegisterKey idSigHandleRevealSpkSk idSigHandleRoQuery)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees SigVMState sigVMStateToFVal
  SigVMInv SigVMStructInv envAgrees_mkCalleeEnv evalOk_block evalOk_peel nat_le_ble sigVMStateToFVal_fitsW
  sigFProg_get_handleInitPrin sigFProg_get_handleCorruptIK sigFProg_get_handleGenSPK
  sigFProg_get_handleGenOPK sigFProg_get_handleInitiate sigFProg_get_handleAccept
  sigFProg_get_handleTestSess sigFProg_get_handleRevealSess sigFProg_get_handleRegisterKey
  sigFProg_get_handleRevealSpkSk sigFProg_get_handleRoQuery)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (fcost_add_steps_eq
  fcost_add_bulk_eq fcost_add_q_eq fcost_add_heap_eq sigInitSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (EmitShortSig ddhUnitStep
  ddhUnitBulk ddhUnitHeap)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval (primUnitStep_mono
  primUnitHeap_mono)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (sigHandleRoQuerySpec
  eval_sigHandleRoQueryFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval (sigHandleInitPrinSpec
  eval_sigHandleInitPrinFn sigHandleCorruptIKSpec eval_sigHandleCorruptIKFn sigHandleGenOPKSpec
  eval_sigHandleGenOPKFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigGenSpkEval (sigHandleGenSPKSpec
  eval_sigHandleGenSPKFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigSessHandlersEval (sigHandleTestSessSpec
  eval_sigHandleTestSessFn sigHandleRevealSessSpec eval_sigHandleRevealSessFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigMiscHandlersEval (sigHandleRegisterKeySpec
  eval_sigHandleRegisterKeyFn sigHandleRevealSpkSkSpec eval_sigHandleRevealSpkSkFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval (sigInitiateFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateEval (sigHandleInitiateSpec
  sigHandleInitiatePostKoskSpec sigSetForgery eval_sigHandleInitiateFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval (SigRespUsedInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptEval (sigHandleAcceptSpec
  eval_sigHandleAcceptFn)

public section

/-! ## 1. `sigHandleSpec` & Unified Split-Aware Cost Predicate -/

/-- Complete `FunVM` specification for the `sigHandleFn` entry point (`idSigHandle`): freezes once
    `vs.st.inner.forgery.isSome`, else dispatches all 14 `KeyIndQuery` constructors. -/
@[expose] def sigHandleSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes)
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (targetOrdEff : Nat) (vs : SigVMState S) (gq : KeyIndQuery S) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  if vs.st.inner.forgery.isSome then
    pure (vs, .noneResp)
  else
    match gq with
    | .initPrin u => sigHandleInitPrinSpec emitPrim targetOrdEff vs u
    | .corruptIK u => sigHandleCorruptIKSpec (W := W) vs u
    | .genSPK u j => sigHandleGenSPKSpec emitPrim emitSig vs u j
    | .genOPK u j o => sigHandleGenOPKSpec emitPrim vs u j o
    | .initiateOPK u i bundle => sigHandleInitiateSpec emitPrim emitDdh vs true (.sendOPK u i) u bundle
    | .initiateNoOPK u i bundle => sigHandleInitiateSpec emitPrim emitDdh vs false (.sendNoOPK u i) u bundle
    | .acceptOPK k j o hdr => sigHandleAcceptSpec emitPrim emitDdh vs true k j o.val (.recvOPK k j o) hdr
    | .acceptNoOPK k j l hdr => sigHandleAcceptSpec emitPrim emitDdh vs false k j l.val (.recvNoOPK k j l) hdr
    | .testSession sid => sigHandleTestSessSpec (W := W) vs sid
    | .roQuery secrets => sigHandleRoQuerySpec emitPrim emitDdh vs secrets
    | .revealDhSecrets => pure (vs, .noneResp)
    | .revealSessionKey sid => sigHandleRevealSessSpec (W := W) vs sid
    | .registerKey sk => sigHandleRegisterKeySpec emitPrim vs sk
    | .revealSpkSk u j => sigHandleRevealSpkSkSpec (W := W) vs u j

/-- Split RO vs online `FCost` bound for `sigHandleFn` given current online/offline counts
    `(mOn, mOff)`, `vs`, query `gq`, and byte cap `maxB`. -/
@[expose] def sigHandleCostOk {S : Setup} (cS cB cH mOn mOff maxB : Nat)
    (vs : SigVMState S) (gq : KeyIndQuery S) (c : FCost) : Prop :=
  match gq with
  | .roQuery secrets =>
      (parseRoSecrets secrets = none →
        c.q = 0 ∧
        c.steps ≤ 200 * (vs.roTree.height + 1) + 230 ∧
        c.bulk ≤ 4 * (vs.roTree.height + 1) * secrets.length + 96 ∧
        c.heap ≤ 140 * (vs.roTree.height + 1) + 290) ∧
      ((parseRoSecrets secrets).isSome = true →
        c.q ≤ 4 * vs.fgSess.length + 4 ∧
        c.steps ≤ 4 * 132000 * cS + vs.fgSess.length * (4 * ddhUnitStep cS + 78) +
          200 * (vs.roTree.height + 1) + 430 ∧
        c.bulk ≤ 4 * 132000 * cB + vs.fgSess.length * (4 * ddhUnitBulk cB + 160) +
          768 * (vs.roTree.height + 1) + 320 ∧
        c.heap ≤ 4 * 132000 * cH + vs.fgSess.length * (4 * ddhUnitHeap cH + 44) +
          140 * (vs.roTree.height + 1) + 690)
  | _ =>
      c.q ≤ 19 * mOn + 4 * (mOff + mOn) + 18 ∧
      c.steps ≤ (20 * mOn + 18) * primUnitStep (cS + 2) maxB + 370 * mOn +
        (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 1300 ∧
      c.bulk ≤ (20 * mOn + 18) * primUnitBulk cB maxB + (19 * mOn + 3) * maxB +
        (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 3500 ∧
      c.heap ≤ (20 * mOn + 18) * primUnitHeap (cH + 3) maxB + 360 * mOn + 2 * maxB +
        (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 4700

/-! ## 2. `SigRespUsedInv` Preservation Across `sigInitSpec` & All Non-Accept Handlers -/

theorem sigInitSpec_respUsedInv {ι : Type} {W : OracleSpec ι} {S : Setup}
    (tO : Nat) (b : QueryBudget) (targetPk : Bytes) :
    ∀ vs ∈ support (sigInitSpec (W := W) tO S b targetPk), SigRespUsedInv vs := by
  intro vs hMem
  simp only [sigInitSpec, mem_support_bind_iff, mem_support_pure_iff] at hMem
  rcases hMem with ⟨_, _, rfl⟩
  intro r hr; cases hr

private theorem evalOk_and_support {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop} {Q : α → Prop}
    (h : EvalOk oracleSem p fuel s env comp post) (hQ : ∀ a ∈ support comp, Q a) :
    EvalOk oracleSem p fuel s env comp (fun a e c => post a e c ∧ Q a) := by
  obtain ⟨m, hm1, hm2, hm3⟩ := h
  exact ⟨m, hm1, fun t ht => ⟨hm2 t ht, hQ t.1 (by rw [← hm1, support_map]; exact ⟨t, ht, rfl⟩)⟩, hm3⟩

private theorem sigRespUsedInv_of_same_resp {S : Setup} {vs vs' : SigVMState S}
    (hRU : SigRespUsedInv vs)
    (hR : vs'.st.inner.fg.base.respSessions = vs.st.inner.fg.base.respSessions)
    (hO : vs'.st.inner.fg.base.usedRecvOPK = vs.st.inner.fg.base.usedRecvOPK)
    (hN : vs'.st.inner.fg.base.usedRecvNoOPK = vs.st.inner.fg.base.usedRecvNoOPK) :
    SigRespUsedInv vs' := by
  intro r hr; rw [hR] at hr; rw [hO, hN]; exact hRU r hr

private theorem sigRespUsedInv_initPrin {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {tO : Nat} {vs : SigVMState S} {u : Fin S.N_id} (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleInitPrinSpec emitPrim tO vs u), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleInitPrinSpec] at hr
  split at hr
  · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
  · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
    rcases hr with ⟨_, _, _, _, rfl⟩; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl

private theorem sigRespUsedInv_corruptIK {ι : Type} {W : OracleSpec ι} {S : Setup}
    {vs : SigVMState S} {u : Fin S.N_id} (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleCorruptIKSpec (W := W) vs u), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleCorruptIKSpec] at hr
  split at hr
  · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
  · simp only [mem_support_pure_iff] at hr; subst hr; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl

private theorem sigRespUsedInv_genSPK {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
    {vs : SigVMState S} {u : Fin S.N_id} {j : Fin S.N_recv} (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleGenSPKSpec emitPrim emitSig vs u j), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleGenSPKSpec] at hr
  split at hr
  · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
  · split at hr
    · split at hr
      · split at hr
        · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
        · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
          rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl
      · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
        rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl
    · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU

private theorem sigRespUsedInv_genOPK {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {vs : SigVMState S} {u : Fin S.N_id} {j : Fin S.N_recv} {o : Fin S.N_opk} (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleGenOPKSpec emitPrim vs u j o), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleGenOPKSpec] at hr
  split at hr
  · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
  · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
    rcases hr with ⟨_, _, _, _, rfl⟩; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl

private theorem sigRespUsedInv_initiate {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {vs : SigVMState S} {isOpk : Bool} {sid : SessionId S} {u : Fin S.N_id} {bundle : _root_.SignalPqxdh.PreKeyBundleInput}
    (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleInitiateSpec emitPrim emitDdh vs isOpk sid u bundle), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleInitiateSpec] at hr
  rw [mem_support_bind_iff] at hr; rcases hr with ⟨fg?, _, hr⟩
  cases fg? with
  | some fg => simp only [mem_support_pure_iff] at hr; subst hr; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl
  | none =>
    dsimp only at hr
    by_cases hCond : (if isOpk = true then bundle.opkB?.isSome else !bundle.opkB?.isSome) = true
    · simp only [hCond, ↓reduceIte] at hr
      split at hr
      · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
      · split at hr
        · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
        · rw [mem_support_bind_iff] at hr; rcases hr with ⟨koskOk, _, hr⟩
          split at hr
          · dsimp only [sigHandleInitiatePostKoskSpec] at hr
            simp only [mem_support_bind_iff] at hr
            rcases hr with ⟨_, _, _, _, _, _, sigOk, _, hr⟩
            split at hr
            · rw [mem_support_bind_iff] at hr; rcases hr with ⟨enc?, _, hr⟩
              cases enc? with
              | none => simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
              | some p =>
                dsimp only [sigInitiateFinishSpec] at hr
                simp only [mem_support_bind_iff] at hr
                rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr⟩
                split at hr <;> (simp only [mem_support_bind_iff, mem_support_pure_iff] at hr; rcases hr with ⟨_, _, rfl⟩; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl)
            · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
          · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
    · have hCondF : (if isOpk = true then bundle.opkB?.isSome else !bundle.opkB?.isSome) = false :=
        Bool.eq_false_iff.mpr hCond
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hr
      simp only [mem_support_pure_iff] at hr; subst hr; exact hRU

private theorem sigRespUsedInv_testSess {ι : Type} {W : OracleSpec ι} {S : Setup}
    {vs : SigVMState S} {sid : SessionId S} (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleTestSessSpec (W := W) vs sid), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleTestSessSpec] at hr
  split at hr
  · split at hr <;> (simp only [mem_support_pure_iff] at hr; subst hr)
    · exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl
    · exact hRU
  · split at hr
    · split at hr <;> (simp only [mem_support_pure_iff] at hr; subst hr)
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        by_cases hEq : (y.sid == sid) = true
        · simp only [hEq, ↓reduceIte]; exact hRU y hy
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact hRU y hy
      · exact hRU
    · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU

private theorem sigRespUsedInv_revealSess {ι : Type} {W : OracleSpec ι} {S : Setup}
    {vs : SigVMState S} {sid : SessionId S} (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleRevealSessSpec (W := W) vs sid), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleRevealSessSpec] at hr
  split at hr
  · split at hr <;> (simp only [mem_support_pure_iff] at hr; subst hr)
    · exact hRU
    · exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl
  · split at hr
    · split at hr <;> (simp only [mem_support_pure_iff] at hr; subst hr)
      · exact hRU
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        by_cases hEq : (y.sid == sid) = true
        · simp only [hEq, ↓reduceIte]; exact hRU y hy
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact hRU y hy
    · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU

private theorem sigRespUsedInv_registerKey {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {vs : SigVMState S} {sk : Bytes} (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleRegisterKeySpec emitPrim vs sk), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleRegisterKeySpec] at hr
  split at hr
  · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
  · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
    rcases hr with ⟨_, _, _, _, rfl⟩; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl

private theorem sigRespUsedInv_revealSpkSk {ι : Type} {W : OracleSpec ι} {S : Setup}
    {vs : SigVMState S} {u : Fin S.N_id} {j : Fin S.N_recv} (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleRevealSpkSkSpec (W := W) vs u j), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleRevealSpkSkSpec] at hr
  split at hr <;> (simp only [mem_support_pure_iff] at hr; subst hr)
  · exact hRU
  · exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl

private theorem sigRespUsedInv_roQuery {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {vs : SigVMState S} {secrets : Bytes} (hRU : SigRespUsedInv vs) :
    ∀ r ∈ support (sigHandleRoQuerySpec emitPrim emitDdh vs secrets), SigRespUsedInv r.1 := by
  intro r hr; dsimp only [sigHandleRoQuerySpec] at hr
  cases hP : parseRoSecrets secrets with
  | none =>
    rw [hP] at hr; dsimp only at hr
    split at hr
    · simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
      rcases hr with ⟨_, _, rfl⟩; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl
  | some tup =>
    rcases tup with ⟨d1, d2, d3, d4?, ss⟩
    rw [hP] at hr; dsimp only at hr
    simp only [mem_support_bind_iff] at hr
    rcases hr with ⟨_, _, _, _, _, _, hr⟩
    cases d4? with
    | none =>
      simp only [pure_bind, mem_support_bind_iff] at hr
      rcases hr with ⟨hit?, _, hr⟩
      cases hit? with
      | some _ => simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
      | none =>
        simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
        rcases hr with ⟨_, _, rfl⟩; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl
    | some d4 =>
      simp only [mem_support_bind_iff] at hr
      rcases hr with ⟨_, _, hit?, _, hr⟩
      cases hit? with
      | some _ => simp only [mem_support_pure_iff] at hr; subst hr; exact hRU
      | none =>
        simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
        rcases hr with ⟨_, _, rfl⟩; exact sigRespUsedInv_of_same_resp hRU rfl rfl rfl

/-! ## 3. Compact Dispatch Helpers (Zero `omega`) -/

private theorem add_shift_le {A A' k d K s : Nat}
    (h : s ≤ A + k) (hA : A ≤ A') (hk : d + k ≤ K) : d + s ≤ A' + K :=
  Nat.le_trans (Nat.add_le_add_left h d)
    (by rw [Nat.add_left_comm]; exact Nat.add_le_add hA hk)

private def sigOnlineCost (cS cB cH mOn mOff maxB kS kH : Nat) (c : FCost) : Prop :=
  c.q ≤ 19 * mOn + 4 * (mOff + mOn) + 18 ∧
  c.steps ≤ (20 * mOn + 18) * primUnitStep (cS + 2) maxB + 370 * mOn +
    (mOff + mOn) * (4 * ddhUnitStep cS + 68) + kS ∧
  c.bulk ≤ (20 * mOn + 18) * primUnitBulk cB maxB + (19 * mOn + 3) * maxB +
    (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 3500 ∧
  c.heap ≤ (20 * mOn + 18) * primUnitHeap (cH + 3) maxB + 360 * mOn + 2 * maxB +
    (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + kH

private theorem sigOnlineCost_shift {cS cB cH mOn mOff maxB kS kH kS' kH' : Nat} {c0 c : FCost}
    (h : sigOnlineCost cS cB cH mOn mOff maxB kS' kH' c)
    (hq : c0.q = 0) (hb : c0.bulk = 0) (hs : c0.steps + kS' ≤ kS) (hh : c0.heap + kH' ≤ kH) :
    sigOnlineCost cS cB cH mOn mOff maxB kS kH (c0 + c) := by
  simp only [sigOnlineCost, fcost_add_q_eq, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hq, hb, Nat.zero_add]
  exact ⟨h.1, add_shift_le h.2.1 (Nat.le_refl _) hs, h.2.2.1, add_shift_le h.2.2.2 (Nat.le_refl _) hh⟩

private def OnlinePost {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes)
    (cS cB cH mOn mOff kS kH : Nat) (vs : SigVMState S) (gq : KeyIndQuery S)
    (r : SigVMState S × KeyIndResponse) (e' : FEnv) (c : FCost) : Prop :=
  e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
  r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
  r.1.st.inner.signBudget ≤ vs.st.inner.signBudget ∧
  SigVMStructInv S (mOn + 1) mOff r.1 ∧ SigRespUsedInv r.1 ∧
  ∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig → 2 ^ 17 ≤ maxB →
    SigVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
    SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
    sigOnlineCost cS cB cH mOn mOff maxB kS kH c

private theorem OnlinePost.shift {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
    {cS cB cH mOn mOff kS kH kS' kH' : Nat} {vs : SigVMState S} {gq : KeyIndQuery S}
    {r : SigVMState S × KeyIndResponse} {e' : FEnv} {c0 c : FCost}
    (h : OnlinePost emitPrim emitSig cS cB cH mOn mOff kS' kH' vs gq r e' c)
    (hq : c0.q = 0) (hb : c0.bulk = 0) (hs : c0.steps + kS' ≤ kS) (hh : c0.heap + kH' ≤ kH) :
    OnlinePost emitPrim emitSig cS cB cH mOn mOff kS kH vs gq r e' (c0 + c) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hSh hShS hMB hInv hQb =>
    let ⟨h1, h2, h3⟩ := h.2.2.2.2.2 hSh hShS hMB hInv hQb
    ⟨h1, h2, sigOnlineCost_shift h3 hq hb hs hh⟩⟩

private theorem sigHandleCostOk_of_online {S : Setup} {cS cB cH mOn mOff maxB : Nat}
    {vs : SigVMState S} {gq : KeyIndQuery S} {c : FCost}
    (hNotRo : isRoQuery gq = false) (h : sigOnlineCost cS cB cH mOn mOff maxB 1300 4700 c) :
    sigHandleCostOk cS cB cH mOn mOff maxB vs gq c := by
  cases gq with
  | roQuery _ => simp [isRoQuery] at hNotRo
  | _ => exact h

private theorem on_steps_of_parts {cS mOn mOff maxB a b k kS s : Nat}
    (h : s ≤ a * primUnitStep (cS + 2) maxB + b * mOn + (mOff + mOn) * (4 * ddhUnitStep cS + 68) + k)
    (ha : a ≤ 20 * mOn + 18) (hb : b ≤ 370) (hk : k ≤ kS) :
    s ≤ (20 * mOn + 18) * primUnitStep (cS + 2) maxB + 370 * mOn +
      (mOff + mOn) * (4 * ddhUnitStep cS + 68) + kS :=
  Nat.le_trans h (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right mOn hb)) _) hk)

private theorem on_bulk_of_parts {cB mOn mOff maxB a b k s : Nat}
    (h : s ≤ a * primUnitBulk cB maxB + b * maxB + (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + k)
    (ha : a ≤ 20 * mOn + 18) (hb : b ≤ 19 * mOn + 3) (hk : k ≤ 3500) :
    s ≤ (20 * mOn + 18) * primUnitBulk cB maxB + (19 * mOn + 3) * maxB +
      (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 3500 :=
  Nat.le_trans h (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right maxB hb)) _) hk)

private theorem on_heap_of_parts {cH mOn mOff maxB a b b2 k kH s : Nat}
    (h : s ≤ a * primUnitHeap (cH + 3) maxB + b * mOn + b2 * maxB + (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + k)
    (ha : a ≤ 20 * mOn + 18) (hb : b ≤ 360) (hb2 : b2 ≤ 2) (hk : k ≤ kH) :
    s ≤ (20 * mOn + 18) * primUnitHeap (cH + 3) maxB + 360 * mOn + 2 * maxB +
      (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + kH :=
  Nat.le_trans h (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right mOn hb)) (Nat.mul_le_mul_right maxB hb2)) _) hk)

private theorem on_steps_lin {cS mOn mOff maxB a b k kS s : Nat}
    (h : s ≤ a * primUnitStep (cS + 2) maxB + b * mOn + k)
    (ha : a ≤ 20 * mOn + 18) (hb : b ≤ 370) (hk : k ≤ kS) :
    s ≤ (20 * mOn + 18) * primUnitStep (cS + 2) maxB + 370 * mOn +
      (mOff + mOn) * (4 * ddhUnitStep cS + 68) + kS :=
  on_steps_of_parts (Nat.le_trans h (Nat.add_le_add_right (Nat.le_add_right _ _) k)) ha hb hk

private theorem on_bulk_lin {cB mOn mOff maxB a b k s : Nat}
    (h : s ≤ a * primUnitBulk cB maxB + b * maxB + k)
    (ha : a ≤ 20 * mOn + 18) (hb : b ≤ 19 * mOn + 3) (hk : k ≤ 3500) :
    s ≤ (20 * mOn + 18) * primUnitBulk cB maxB + (19 * mOn + 3) * maxB +
      (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 3500 :=
  on_bulk_of_parts (Nat.le_trans h (Nat.add_le_add_right (Nat.le_add_right _ _) k)) ha hb hk

private theorem on_heap_lin {cH mOn mOff maxB a b b2 k kH s : Nat}
    (h : s ≤ a * primUnitHeap (cH + 3) maxB + b * mOn + b2 * maxB + k)
    (ha : a ≤ 20 * mOn + 18) (hb : b ≤ 360) (hb2 : b2 ≤ 2) (hk : k ≤ kH) :
    s ≤ (20 * mOn + 18) * primUnitHeap (cH + 3) maxB + 360 * mOn + 2 * maxB +
      (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + kH :=
  on_heap_of_parts (Nat.le_trans h (Nat.add_le_add_right (Nat.le_add_right _ _) k)) ha hb hb2 hk

private theorem on_q_le_of_le {mOn mOff k q : Nat} (hq : q ≤ k) (hk : k ≤ 18) :
    q ≤ 19 * mOn + 4 * (mOff + mOn) + 18 :=
  Nat.le_trans hq (Nat.le_trans hk (Nat.le_add_left 18 _))

private theorem sigOnlineCost_pure_lin {cS cB cH mOn mOff maxB aS kS0 aB kB0 aH kH0 kS kH : Nat} {c : FCost}
    (hMB : 2 ^ 17 ≤ maxB) (hq : c.q = 0)
    (hs : c.steps ≤ aS * mOn + kS0) (hb : c.bulk ≤ aB * mOn + kB0) (hh : c.heap ≤ aH * mOn + kH0)
    (haS : aS ≤ 370) (hkS : kS0 ≤ kS) (haB : aB ≤ 19) (hkB : kB0 ≤ 3500) (haH : aH ≤ 360) (hkH : kH0 ≤ kH) :
    sigOnlineCost cS cB cH mOn mOff maxB kS kH c := by
  refine ⟨hq ▸ Nat.zero_le _,
    on_steps_lin (a := 0) (by simpa only [Nat.zero_mul, Nat.zero_add] using hs) (Nat.zero_le _) haS hkS, ?_,
    on_heap_lin (a := 0) (b2 := 0) (by simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] using hh) (Nat.zero_le _) haH (Nat.zero_le _) hkH⟩
  have hb' : c.bulk ≤ 0 * primUnitBulk cB maxB + (aB * mOn) * maxB + kB0 := by
    simp only [Nat.zero_mul, Nat.zero_add]
    exact Nat.le_trans hb (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 17) hMB)) kB0)
  exact on_bulk_lin hb' (Nat.zero_le _) (Nat.le_trans (Nat.mul_le_mul_right mOn haB) (Nat.le_add_right _ 3)) hkB

private theorem cost_ro_none_add {hRO len s0 h0 : Nat} {c : FCost}
    (hq : c.q = 0) (hs : c.steps ≤ 200 * (hRO + 1) + 200)
    (hb : c.bulk ≤ 4 * (hRO + 1) * len + 96) (hh : c.heap ≤ 140 * (hRO + 1) + 260)
    (hs0 : s0 ≤ 30) (hh0 : h0 ≤ 30) :
    c.q = 0 ∧ s0 + c.steps ≤ 200 * (hRO + 1) + 230 ∧
    c.bulk ≤ 4 * (hRO + 1) * len + 96 ∧ h0 + c.heap ≤ 140 * (hRO + 1) + 290 :=
  ⟨hq, add_shift_le hs (Nat.le_refl _) (Nat.add_le_add_right hs0 200),
   hb, add_shift_le hh (Nat.le_refl _) (Nat.add_le_add_right hh0 260)⟩

private theorem cost_ro_some_add {cS cB cH fgLen hRO s0 h0 : Nat} {c : FCost}
    (hq : c.q ≤ 4 * fgLen + 4)
    (hs : c.steps ≤ 4 * 132000 * cS + fgLen * (4 * ddhUnitStep cS + 78) + 200 * (hRO + 1) + 400)
    (hb : c.bulk ≤ 4 * 132000 * cB + fgLen * (4 * ddhUnitBulk cB + 160) + 768 * (hRO + 1) + 320)
    (hh : c.heap ≤ 4 * 132000 * cH + fgLen * (4 * ddhUnitHeap cH + 44) + 140 * (hRO + 1) + 660)
    (hs0 : s0 ≤ 30) (hh0 : h0 ≤ 30) :
    c.q ≤ 4 * fgLen + 4 ∧
    s0 + c.steps ≤ 4 * 132000 * cS + fgLen * (4 * ddhUnitStep cS + 78) + 200 * (hRO + 1) + 430 ∧
    c.bulk ≤ 4 * 132000 * cB + fgLen * (4 * ddhUnitBulk cB + 160) + 768 * (hRO + 1) + 320 ∧
    h0 + c.heap ≤ 4 * 132000 * cH + fgLen * (4 * ddhUnitHeap cH + 44) + 140 * (hRO + 1) + 690 :=
  ⟨hq, add_shift_le hs (Nat.le_refl _) (Nat.add_le_add_right hs0 400),
   hb, add_shift_le hh (Nat.le_refl _) (Nat.add_le_add_right hh0 660)⟩

/-! ## 4. Split Online Dispatch Helpers (`tag < 6` & `6 ≤ tag`) -/

private def sigHandleLt6Stmt : FStmt := seqList [
  .constNat 4 0, .natOp 5 .eq 3 4,
  .ifTrue 5 (.call 0 idSigHandleInitPrin [0, 6]) (seqList [
  .constNat 4 1, .natOp 5 .eq 3 4,
  .ifTrue 5 (.call 0 idSigHandleCorruptIK [0, 6]) (seqList [
  .constNat 4 2, .natOp 5 .eq 3 4,
  .ifTrue 5 (seqList [.getField 7 6 0, .getField 8 6 1, .call 0 idSigHandleGenSPK [0, 7, 8]]) (seqList [
  .constNat 4 3, .natOp 5 .eq 3 4,
  .ifTrue 5 (seqList [.getField 7 6 0, .getField 8 6 1, .getField 9 8 0, .getField 10 8 1,
    .call 0 idSigHandleGenOPK [0, 7, 9, 10]]) (seqList [
  .constNat 4 4, .natOp 5 .eq 3 4,
  .ifTrue 5 (seqList [.constBool 7 true, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0,
    .getField 11 9 1, .call 0 idSigHandleInitiate [0, 7, 8, 10, 11]])
    (seqList [.constBool 7 false, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0,
      .getField 11 9 1, .call 0 idSigHandleInitiate [0, 7, 8, 10, 11]]) ]) ]) ]) ]) ]

private def sigHandleGe6Stmt : FStmt := seqList [
  .constNat 4 6, .natOp 5 .eq 3 4,
  .ifTrue 5 (seqList [.constBool 7 true, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0,
    .getField 9 9 1, .getField 11 9 0, .getField 12 9 1,
    .call 0 idSigHandleAccept [0, 7, 8, 10, 11, 12]]) (seqList [
  .constNat 4 7, .natOp 5 .eq 3 4,
  .ifTrue 5 (seqList [.constBool 7 false, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0,
    .getField 9 9 1, .getField 11 9 0, .getField 12 9 1,
    .call 0 idSigHandleAccept [0, 7, 8, 10, 11, 12]]) (seqList [
  .constNat 4 8, .natOp 5 .eq 3 4,
  .ifTrue 5 (.call 0 idSigHandleTestSess [0, 6]) (seqList [
  .constNat 4 10, .natOp 5 .eq 3 4,
  .ifTrue 5 (mkRespNone 0 0 12 13) (seqList [
  .constNat 4 11, .natOp 5 .eq 3 4,
  .ifTrue 5 (.call 0 idSigHandleRevealSess [0, 6]) (seqList [
  .constNat 4 12, .natOp 5 .eq 3 4,
  .ifTrue 5 (.call 0 idSigHandleRegisterKey [0, 6])
    (seqList [.getField 7 6 0, .getField 8 6 1, .call 0 idSigHandleRevealSpkSk [0, 7, 8]])
  ]) ]) ]) ]) ]) ]

section OnlineDispatch

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat} {S : Setup}

private theorem eval_tag_eq_true {e : FEnv} {v0 v6 : FVal} {tag k kS kH mOn mOff fuel : Nat}
    {sT sE : FStmt} {p : FProg} {vs : SigVMState S} {gq : KeyIndQuery S}
    {comp : OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse)}
    (hA : EnvAgrees e [(0, v0), (3, .nat tag), (6, v6)]) (hEq : tag = k)
    (hCont : ∀ e', EnvAgrees e' [(0, v0), (6, v6)] →
      EvalOk oracleSem p fuel sT e' comp (OnlinePost emitPrim emitSig cS cB cH mOn mOff (kS - 3) (kH - 4) vs gq))
    (hS : Nat.ble 3 kS = true := by rfl) (hH : Nat.ble 4 kH = true := by rfl) :
    EvalOk oracleSem p fuel (.seq (.constNat 4 k) (.seq (.natOp 5 .eq 3 4) (.ifTrue 5 sT sE))) e comp
      (OnlinePost emitPrim emitSig cS cB cH mOn mOff kS kH vs gq) := by
  subst hEq
  refine evalOk_peel (n := 2) hA rfl fun e1 hA1 =>
    EvalOk.ifTrue_true (by rw [hA1.get 5 rfl]; simp [SigEvalBase.runBinOp])
      ((hCont e1 (.cons (hA1.get 0 rfl) (.cons (hA1.get 6 rfl) .nil))).conseq rfl fun r e'' c hp => by
        have h1 := hp.shift (c0 := { steps := 1 }) rfl rfl (Nat.le_refl _) (Nat.le_refl _)
        exact h1.shift rfl rfl
          (by simp only [fcost_add_steps_eq, Nat.zero_add, ← Nat.add_assoc, Nat.reduceAdd]; rw [Nat.add_comm]; exact Nat.le_of_eq (Nat.sub_add_cancel (nat_le_ble hS)))
          (by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.reduceAdd]; rw [Nat.add_comm]; exact Nat.le_of_eq (Nat.sub_add_cancel (nat_le_ble hH))))

private theorem eval_tag_eq_false {e : FEnv} {v0 v6 : FVal} {tag k kS kH mOn mOff fuel : Nat}
    {sT sE : FStmt} {p : FProg} {vs : SigVMState S} {gq : KeyIndQuery S}
    {comp : OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse)}
    (hA : EnvAgrees e [(0, v0), (3, .nat tag), (6, v6)]) (hNe : tag ≠ k)
    (hCont : ∀ e', EnvAgrees e' [(0, v0), (3, .nat tag), (6, v6)] →
      EvalOk oracleSem p fuel sE e' comp (OnlinePost emitPrim emitSig cS cB cH mOn mOff (kS - 3) (kH - 4) vs gq))
    (hS : Nat.ble 3 kS = true := by rfl) (hH : Nat.ble 4 kH = true := by rfl) :
    EvalOk oracleSem p fuel (.seq (.constNat 4 k) (.seq (.natOp 5 .eq 3 4) (.ifTrue 5 sT sE))) e comp
      (OnlinePost emitPrim emitSig cS cB cH mOn mOff kS kH vs gq) := by
  refine evalOk_peel (n := 2) hA rfl fun e1 hA1 =>
    EvalOk.ifTrue_false (by rw [hA1.get 5 rfl]; simp [SigEvalBase.runBinOp, beq_eq_false_iff_ne.mpr hNe])
      ((hCont e1 (.cons (hA1.get 0 rfl) (.cons (hA1.get 3 rfl) (.cons (hA1.get 6 rfl) .nil)))).conseq rfl fun r e'' c hp => by
        have h1 := hp.shift (c0 := { steps := 1 }) rfl rfl (Nat.le_refl _) (Nat.le_refl _)
        exact h1.shift rfl rfl
          (by simp only [fcost_add_steps_eq, Nat.zero_add, ← Nat.add_assoc, Nat.reduceAdd]; rw [Nat.add_comm]; exact Nat.le_of_eq (Nat.sub_add_cancel (nat_le_ble hS)))
          (by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.reduceAdd]; rw [Nat.add_comm]; exact Nat.le_of_eq (Nat.sub_add_cancel (nat_le_ble hH))))

private theorem dispatch_call_online {tO : Nat} {b : QueryBudget} {e : FEnv} {fn : FFunc} {fid : Nat}
    {args : List FVar} {argVals : List FVal} {vs : SigVMState S} {gq : KeyIndQuery S}
    {mOn mOff fuel' kS kH : Nat}
    {comp : OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse)}
    {postBody : SigVMState S × KeyIndResponse → FEnv → FCost → Prop}
    (hFn : (sigFProg tO S b)[fid]? = some fn) (hAr : args.length = fn.arity) (hArgs : args.map e = argVals)
    (hBody : EvalOk oracleSem (sigFProg tO S b) fuel' fn.body (mkCalleeEnv argVals) comp postBody)
    (hRU : ∀ r ∈ support comp, SigRespUsedInv r.1)
    (hPost : ∀ r eF cF, postBody r eF cF → SigRespUsedInv r.1 →
      OnlinePost emitPrim emitSig cS cB cH mOn mOff (kS - (args.length + 2)) kH vs gq r (Function.update e 0 (eF 0)) cF)
    (hS : Nat.ble (args.length + 2) kS = true := by rfl) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) (.call 0 fid args) e comp
      (OnlinePost emitPrim emitSig cS cB cH mOn mOff kS kH vs gq) := by
  refine EvalOk.call hFn hAr ?_
  rw [hArgs]
  refine (evalOk_and_support hBody hRU).conseq rfl fun r eF cF ⟨hp, hRU'⟩ =>
    (hPost r eF cF hp hRU').shift (c0 := { steps := args.length + 2 }) rfl rfl
      (by rw [Nat.add_comm]; exact Nat.le_of_eq (Nat.sub_add_cancel (nat_le_ble hS))) (Nat.le_of_eq (Nat.zero_add kH))

private theorem eval_sigHandleLt6 (hS : SetupFits32 S)
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hSig : SigCostBounded qCostSig cS cB cH)
    (hDdh : DdhCostBounded qCostDdh cS cB cH) (tO : Nat) (b : QueryBudget) {mOn mOff fuel' : Nat}
    (hF5 : mOff + mOn + 5 ≤ fuel') (hF2 : mOn + 2 ≤ fuel')
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (hRU : SigRespUsedInv vs)
    (hFg : vs.st.inner.forgery.isSome = false) {gq : KeyIndQuery S} {e : FEnv} {tag : Nat} {pay : FVal}
    (hQ : keyIndQueryToFVal gq = .tagged tag pay) (hLt6 : tag < 6)
    (hA : EnvAgrees e [(0, sigVMStateToFVal vs), (3, .nat tag), (6, pay)]) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) sigHandleLt6Stmt e
      (sigHandleSpec emitPrim emitSig emitDdh (effTargetOrd tO b) vs gq)
      (OnlinePost emitPrim emitSig cS cB cH mOn mOff 1280 4680 vs gq) := by
  dsimp only [sigHandleLt6Stmt, sigHandleSpec, seqList]
  simp only [hFg, Bool.false_eq_true, ↓reduceIte]
  have doInit : ∀ (isOpk : Bool) (u : Fin S.N_id) (iVal : Nat) (sid : SessionId S)
      (hSid : sessionIdToFVal sid = .tagged (if isOpk then 0 else 1) (.tuple [.nat u.val, .nat iVal]))
      (bundle : _root_.SignalPqxdh.PreKeyBundleInput) (gq' : KeyIndQuery S) (eU : FEnv) {kS kH : Nat}
      (hQbEq : ∀ maxB, queryBytesLe maxB gq' → ShcrEvalBase.bundleBytesLe maxB bundle)
      (hA' : EnvAgrees eU [(0, sigVMStateToFVal vs), (6, .tuple [.nat u.val, .tuple [.nat iVal, preKeyBundleToFVal bundle]])])
      (hKS : Nat.ble 1215 kS = true := by rfl) (hKH : Nat.ble 4610 kH = true := by rfl),
      EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
        (seqList [.constBool 7 isOpk, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0, .getField 11 9 1,
          .call 0 idSigHandleInitiate [0, 7, 8, 10, 11]]) eU
        (sigHandleInitiateSpec emitPrim emitDdh vs isOpk sid u bundle)
        (OnlinePost emitPrim emitSig cS cB cH mOn mOff kS kH vs gq') := by
    intro isOpk u iVal sid hSid bundle gq' eU kS kH hQbEq hA' hKS hKH
    refine evalOk_peel (n := 5) hA' rfl fun e1 hA1 =>
      (dispatch_call_online (kS := kS - 5) (kH := kH - 2) (sigFProg_get_handleInitiate tO S b) rfl
        (by simp only [List.map_cons, List.map_nil, hA1.get 0 rfl, hA1.get 7 rfl, hA1.get 8 rfl, hA1.get 10 rfl, hA1.get 11 rfl])
        (eval_sigHandleInitiateFn hO hC hDdh tO b hF5 vs hSt isOpk sid u iVal hSid bundle)
        (sigRespUsedInv_initiate hRU) (hS := by have := nat_le_ble hKS; exact Nat.ble_eq.mpr (by exact Nat.le_sub_of_add_le (Nat.le_trans (nat_le_ble rfl) this)))
        fun r eF cF ⟨heF0, hTp, hSb, hSt', hq, hB⟩ hRU' =>
          ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun hSh _ hMB hInv hQb => by
            obtain ⟨hInv', hResp', hs, hb, hh⟩ := hB hSh hMB hInv (hQbEq _ hQb)
            exact ⟨hInv', hResp', hq,
              on_steps_of_parts hs (Nat.le_refl _) (Nat.le_refl _)
                (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (Nat.le_trans (nat_le_ble rfl) (nat_le_ble hKS)))),
              hb, on_heap_of_parts hh (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                (Nat.le_sub_of_add_le (Nat.le_trans (nat_le_ble rfl) (nat_le_ble hKH)))⟩⟩).conseq rfl
        fun _ _ _ hp => hp.shift rfl rfl
          (by simp only [fcost_add_steps_eq, Nat.zero_add, Nat.reduceAdd]; rw [Nat.add_comm]; exact Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (nat_le_ble rfl) (nat_le_ble hKS))))
          (by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]; rw [Nat.add_comm]; exact Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (nat_le_ble rfl) (nat_le_ble hKH))))
  cases gq with
  | initPrin u =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_true hA rfl fun e hA =>
      dispatch_call_online (sigFProg_get_handleInitPrin tO S b) rfl
        (by simp only [List.map_cons, List.map_nil, hA.get 0 rfl, hA.get 6 rfl])
        (eval_sigHandleInitPrinFn hO hC tO b hF2 vs hSt u) (sigRespUsedInv_initPrin hRU)
        fun r eF cF ⟨heF0, hTp, hSb, hSt', hq, hB⟩ hRU' =>
          ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun {maxB} hSh _ hMB hInv _ => by
            obtain ⟨hInv', hResp', hs, hb, hh⟩ := hB hSh hMB hInv
            refine ⟨hInv', hResp', on_q_le_of_le hq (nat_le_ble rfl), ?_, ?_, ?_⟩
            · have hs' : cF.steps ≤ 1 * primUnitStep (cS + 2) maxB + 10 * mOn + 100 := by
                rw [Nat.one_mul, Nat.add_comm (primUnitStep (cS + 2) maxB) (10 * mOn)]
                exact Nat.le_trans hs (Nat.add_le_add_right (Nat.add_le_add_left (primUnitStep_mono (Nat.le_add_right cS 2)) _) _)
              exact on_steps_lin hs' (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (nat_le_ble rfl) (nat_le_ble rfl)
            · exact on_bulk_lin (a := 1) (b := 0) (by simpa using hb) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (Nat.zero_le _) (nat_le_ble rfl)
            · have hh' : cF.heap ≤ 1 * primUnitHeap (cH + 3) maxB + 12 * mOn + 0 * maxB + 180 := by
                simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
                rw [Nat.add_comm (primUnitHeap (cH + 3) maxB) (12 * mOn)]
                exact Nat.le_trans hh (Nat.add_le_add_right (Nat.add_le_add_left (primUnitHeap_mono (Nat.le_add_right cH 3)) _) _)
              exact on_heap_lin hh' (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (nat_le_ble rfl) (Nat.zero_le _) (nat_le_ble rfl)⟩
  | corruptIK u =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_true hA rfl fun e hA =>
      dispatch_call_online (sigFProg_get_handleCorruptIK tO S b) rfl
        (by simp only [List.map_cons, List.map_nil, hA.get 0 rfl, hA.get 6 rfl])
        (eval_sigHandleCorruptIKFn tO b hF2 vs hSt u) (sigRespUsedInv_corruptIK hRU)
        fun r eF cF ⟨heF0, hTp, hSb, hSt', hq, hs, hb, hh, hB⟩ hRU' =>
          ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun _ _ hMB hInv _ =>
            let ⟨hInv', hResp'⟩ := hB hInv
            ⟨hInv', hResp', sigOnlineCost_pure_lin hMB hq hs hb hh (nat_le_ble rfl) (nat_le_ble rfl)
              (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl)⟩⟩
  | genSPK u j =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
      eval_tag_eq_true hA rfl fun e hA => evalOk_peel (n := 2) hA rfl fun eU hAU =>
        (dispatch_call_online (kS := 1269) (kH := 4668) (sigFProg_get_handleGenSPK tO S b) rfl
          (by simp only [List.map_cons, List.map_nil, hAU.get 0 rfl, hAU.get 7 rfl, hAU.get 8 rfl])
          (eval_sigHandleGenSPKFn hS hO hC hSig tO b hF2 vs hSt u j) (sigRespUsedInv_genSPK hRU)
          fun r eF cF ⟨heF0, hTp, hSb, hSt', hq, hB⟩ hRU' =>
            ⟨by simp only [Function.update_self, heF0], hTp, hSb, hSt', hRU', fun hSh hShS hMB hInv _ => by
              obtain ⟨hInv', hResp', hs, hb, hh⟩ := hB hSh hShS hMB hInv
              refine ⟨hInv', hResp', on_q_le_of_le hq (nat_le_ble rfl), ?_, ?_, ?_⟩
              · exact on_steps_lin (by rw [Nat.add_comm (4 * primUnitStep (cS + 2) _) (24 * mOn)]; exact hs)
                  (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (nat_le_ble rfl) (nat_le_ble rfl)
              · exact on_bulk_lin (a := 4) (b := 1) (by simpa only [Nat.one_mul] using hb)
                  (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 3 _)) (nat_le_ble rfl)
              · exact on_heap_lin (a := 4) (b := 28) (b2 := 1) (by rw [Nat.one_mul, Nat.add_comm (4 * primUnitHeap (cH + 3) _) (28 * mOn)]; exact hh)
                  (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl)⟩).conseq rfl
          fun _ _ _ hp => hp.shift rfl rfl (nat_le_ble rfl) (nat_le_ble rfl)
  | genOPK u j o =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
      eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_true hA rfl fun e hA =>
        evalOk_peel (n := 4) hA rfl fun eU hAU =>
          (dispatch_call_online (kS := 1264) (kH := 4664) (sigFProg_get_handleGenOPK tO S b) rfl
            (by simp only [List.map_cons, List.map_nil, hAU.get 0 rfl, hAU.get 7 rfl, hAU.get 9 rfl, hAU.get 10 rfl])
            (eval_sigHandleGenOPKFn hO hC tO b hF2 vs hSt u j o) (sigRespUsedInv_genOPK hRU)
            fun r eF cF ⟨heF0, hTp, hSb, hSt', hq, hB⟩ hRU' =>
              ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun {maxB} hSh _ hMB hInv _ => by
                obtain ⟨hInv', hResp', hs, hb, hh⟩ := hB hSh hMB hInv
                refine ⟨hInv', hResp', on_q_le_of_le hq (nat_le_ble rfl), ?_, ?_, ?_⟩
                · have hs' : cF.steps ≤ 1 * primUnitStep (cS + 2) maxB + 18 * mOn + 100 := by
                    rw [Nat.one_mul, Nat.add_comm (primUnitStep (cS + 2) maxB) (18 * mOn)]
                    exact Nat.le_trans hs (Nat.add_le_add_right (Nat.add_le_add_left (primUnitStep_mono (Nat.le_add_right cS 2)) _) _)
                  exact on_steps_lin hs' (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (nat_le_ble rfl) (nat_le_ble rfl)
                · exact on_bulk_lin (a := 1) (b := 0) (by simpa using hb) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (Nat.zero_le _) (nat_le_ble rfl)
                · have hh' : cF.heap ≤ 1 * primUnitHeap (cH + 3) maxB + 20 * mOn + 0 * maxB + 120 := by
                    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
                    rw [Nat.add_comm (primUnitHeap (cH + 3) maxB) (20 * mOn)]
                    exact Nat.le_trans hh (Nat.add_le_add_right (Nat.add_le_add_left (primUnitHeap_mono (Nat.le_add_right cH 3)) _) _)
                  exact on_heap_lin hh' (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (nat_le_ble rfl) (Nat.zero_le _) (nat_le_ble rfl)⟩).conseq rfl
            fun _ _ _ hp => hp.shift rfl rfl (nat_le_ble rfl) (nat_le_ble rfl)
  | initiateOPK u i bundle =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
      eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
        eval_tag_eq_true hA rfl fun e hA => doInit true u i.val (.sendOPK u i) rfl bundle _ e (fun _ h => h) hA
  | initiateNoOPK u i bundle =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
      eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
        eval_tag_eq_false hA (by decide) fun e hA =>
          doInit false u i.val (.sendNoOPK u i) rfl bundle _ e (fun _ h => h) (.cons (hA.get 0 rfl) (.cons (hA.get 6 rfl) .nil))
  | _ => simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, _⟩; exact absurd hLt6 (by decide)

private theorem eval_sigHandleGe6 (hS : SetupFits32 S)
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel' : Nat}
    (hF5 : mOff + mOn + 5 ≤ fuel') (hF2 : mOn + 2 ≤ fuel') (hF1 : 1 ≤ fuel')
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (hRU : SigRespUsedInv vs)
    (hFg : vs.st.inner.forgery.isSome = false) {gq : KeyIndQuery S} {e : FEnv} {tag : Nat} {pay : FVal}
    (hQ : keyIndQueryToFVal gq = .tagged tag pay) (hGe6 : ¬ tag < 6) (hNe9 : tag ≠ 9)
    (hA : EnvAgrees e [(0, sigVMStateToFVal vs), (3, .nat tag), (6, pay)]) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) sigHandleGe6Stmt e
      (sigHandleSpec emitPrim emitSig emitDdh (effTargetOrd tO b) vs gq)
      (OnlinePost emitPrim emitSig cS cB cH mOn mOff 1280 4680 vs gq) := by
  dsimp only [sigHandleGe6Stmt, sigHandleSpec, seqList]
  simp only [hFg, Bool.false_eq_true, ↓reduceIte]
  have doAccept : ∀ (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
      (hdr : _root_.SignalPqxdh.HandshakeHdr) (gq' : KeyIndQuery S) (eU : FEnv) {kS kH : Nat}
      (hSid : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
              (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
      (hQbEq : ∀ maxB, queryBytesLe maxB gq' → ShcrEvalBase.hdrBytesLe maxB hdr)
      (hA' : EnvAgrees eU [(0, sigVMStateToFVal vs), (6, .tuple [.nat k.val, .tuple [.nat j.val, .tuple [.nat thirdVal, handshakeHdrToFVal hdr]]])])
      (hKS : Nat.ble 970 kS = true := by rfl) (hKH : Nat.ble 1060 kH = true := by rfl),
      EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
        (seqList [.constBool 7 isOpk, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0,
          .getField 9 9 1, .getField 11 9 0, .getField 12 9 1, .call 0 idSigHandleAccept [0, 7, 8, 10, 11, 12]]) eU
        (sigHandleAcceptSpec emitPrim emitDdh vs isOpk k j thirdVal sid hdr)
        (OnlinePost emitPrim emitSig cS cB cH mOn mOff kS kH vs gq') := by
    intro isOpk k j thirdVal sid hdr gq' eU kS kH hSid hQbEq hA' hKS hKH
    refine evalOk_peel (n := 7) hA' rfl fun e1 hA1 => ?_
    refine (EvalOk.call (sigFProg_get_handleAccept tO S b) rfl ?_).conseq rfl fun r e' c hp => hp
    simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      hA1.get 0 rfl, hA1.get 7 rfl, hA1.get 8 rfl, hA1.get 10 rfl, hA1.get 11 rfl, hA1.get 12 rfl]
    refine (eval_sigHandleAcceptFn hS hO hC hDdh tO b hF5 vs hSt hRU isOpk k j thirdVal sid hdr hSid).conseq rfl
      fun r eF cF ⟨heF0, hTp, hSb, hSt', hRU', hq, hB⟩ => ?_
    have hp : OnlinePost emitPrim emitSig cS cB cH mOn mOff (kS - 15) (kH - 2) vs gq' r (Function.update e1 0 (eF 0)) cF :=
      ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun hSh _ hMB hInv hQb => by
        obtain ⟨hInv', hResp', hs, hb, hh⟩ := hB hSh hMB hInv (hQbEq _ hQb)
        refine ⟨hInv', hResp',
          Nat.le_trans hq (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right mOn (nat_le_ble rfl)) _) (nat_le_ble rfl)),
          on_steps_of_parts hs (Nat.add_le_add (Nat.mul_le_mul_right mOn (nat_le_ble rfl)) (nat_le_ble rfl)) (nat_le_ble rfl)
            (Nat.le_sub_of_add_le (Nat.le_trans (nat_le_ble rfl) (nat_le_ble hKS))),
          on_bulk_of_parts hb (Nat.add_le_add (Nat.mul_le_mul_right mOn (nat_le_ble rfl)) (nat_le_ble rfl))
            (Nat.le_trans (Nat.mul_le_mul_right mOn (nat_le_ble rfl)) (Nat.le_add_right _ 3)) (nat_le_ble rfl),
          on_heap_of_parts (b2 := 0) (by simpa using hh) (Nat.add_le_add (Nat.mul_le_mul_right mOn (nat_le_ble rfl)) (nat_le_ble rfl))
            (nat_le_ble rfl) (Nat.zero_le _) (Nat.le_sub_of_add_le (Nat.le_trans (nat_le_ble rfl) (nat_le_ble hKH)))⟩⟩
    have hp1 := hp.shift (c0 := { steps := 8 }) rfl rfl (Nat.le_refl _) (Nat.le_refl _)
    exact hp1.shift rfl rfl
      (by simp only [fcost_add_steps_eq, Nat.zero_add, ← Nat.add_assoc, Nat.reduceAdd]; rw [Nat.add_comm]; exact Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (nat_le_ble rfl) (nat_le_ble hKS))))
      (by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]; rw [Nat.add_comm]; exact Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (nat_le_ble rfl) (nat_le_ble hKH))))
  cases gq with
  | acceptOPK k j o hdr =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_true hA rfl fun e hA =>
      doAccept true k j o.val (.recvOPK k j o) hdr _ e ⟨fun _ => ⟨o, rfl, rfl⟩, fun h => nomatch h⟩ (fun _ h => h) hA
  | acceptNoOPK k j l hdr =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_true hA rfl fun e hA =>
      doAccept false k j l.val (.recvNoOPK k j l) hdr _ e ⟨(fun h => nomatch h), fun _ => ⟨l, rfl, rfl⟩⟩ (fun _ h => h) hA
  | testSession sid =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
      eval_tag_eq_true hA rfl fun e hA =>
        dispatch_call_online (sigFProg_get_handleTestSess tO S b) rfl
          (by simp only [List.map_cons, List.map_nil, hA.get 0 rfl, hA.get 6 rfl])
          (eval_sigHandleTestSessFn tO b hF2 vs hSt sid) (sigRespUsedInv_testSess hRU)
          fun r eF cF ⟨heF0, hTp, hSb, hSt', hq, hs, hb, hh, hB⟩ hRU' =>
            ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun _ _ hMB hInv _ =>
              let ⟨hInv', hResp'⟩ := hB hInv
              ⟨hInv', hResp', sigOnlineCost_pure_lin hMB hq hs hb hh (nat_le_ble rfl) (nat_le_ble rfl)
                (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl)⟩⟩
  | revealDhSecrets =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
      eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_true hA rfl fun e hA =>
        evalOk_block hA rfl rfl fun eN hAN =>
          ⟨hAN.get 0 rfl, rfl, Nat.le_refl _, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU,
            fun _ _ _ hInv _ => ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _), trivial,
              Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _), Nat.zero_le _,
              Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _)⟩⟩
  | revealSessionKey sid =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
      eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
        eval_tag_eq_true hA rfl fun e hA =>
          dispatch_call_online (sigFProg_get_handleRevealSess tO S b) rfl
            (by simp only [List.map_cons, List.map_nil, hA.get 0 rfl, hA.get 6 rfl])
            (eval_sigHandleRevealSessFn tO b hF2 vs hSt sid) (sigRespUsedInv_revealSess hRU)
            fun r eF cF ⟨heF0, hTp, hSb, hSt', hq, hs, hb, hh, hB⟩ hRU' =>
              ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun _ _ hMB hInv _ =>
                let ⟨hInv', hResp'⟩ := hB hInv
                ⟨hInv', hResp', sigOnlineCost_pure_lin hMB hq hs hb hh (nat_le_ble rfl) (nat_le_ble rfl)
                  (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl)⟩⟩
  | registerKey sk =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
      eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
        eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_true hA rfl fun e hA =>
          dispatch_call_online (sigFProg_get_handleRegisterKey tO S b) rfl
            (by simp only [List.map_cons, List.map_nil, hA.get 0 rfl, hA.get 6 rfl])
            (eval_sigHandleRegisterKeyFn hO hC tO b hF1 vs hSt sk) (sigRespUsedInv_registerKey hRU)
            fun r eF cF ⟨heF0, hTp, hSb, hSt', hq, hB⟩ hRU' =>
              ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun hSh _ hMB hInv _ => by
                obtain ⟨hInv', hResp', hs, hb, hh⟩ := hB hSh hMB hInv
                exact ⟨hInv', hResp', on_q_le_of_le hq (nat_le_ble rfl),
                  on_steps_lin (a := 2) (b := 0) (by simpa using hs) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (Nat.zero_le _) (nat_le_ble rfl),
                  on_bulk_lin (a := 2) (b := 0) (by simpa using hb) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (Nat.zero_le _) (nat_le_ble rfl),
                  on_heap_lin (a := 2) (b := 0) (b2 := 0) (by simpa using hh) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)) (Nat.zero_le _) (Nat.zero_le _) (nat_le_ble rfl)⟩⟩
  | revealSpkSk u j =>
    simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, rfl⟩
    refine eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
      eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
        eval_tag_eq_false hA (by decide) fun e hA => eval_tag_eq_false hA (by decide) fun e hA =>
          evalOk_peel (n := 2) hA rfl fun eU hAU =>
            (dispatch_call_online (kS := 1260) (kH := 4656) (sigFProg_get_handleRevealSpkSk tO S b) rfl
              (by simp only [List.map_cons, List.map_nil, hAU.get 0 rfl, hAU.get 7 rfl, hAU.get 8 rfl])
              (eval_sigHandleRevealSpkSkFn tO b hF2 vs hSt u j) (sigRespUsedInv_revealSpkSk hRU)
              fun r eF cF ⟨heF0, hTp, hSb, hSt', hq, hs, hb, hh, hB⟩ hRU' =>
                ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun _ _ hMB hInv _ =>
                  let ⟨hInv', hResp'⟩ := hB hInv
                  ⟨hInv', hResp', sigOnlineCost_pure_lin (aB := 0) (kB0 := 0) hMB hq hs (by rw [hb]; exact Nat.zero_le _) hh
                    (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl)⟩⟩).conseq rfl
              fun _ _ _ hp => hp.shift rfl rfl (nat_le_ble rfl) (nat_le_ble rfl)
  | roQuery _ => simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, _⟩; exact absurd rfl hNe9
  | _ => simp only [keyIndQueryToFVal, FVal.tagged.injEq] at hQ; rcases hQ with ⟨rfl, _⟩; exact absurd (by decide) hGe6

end OnlineDispatch

private theorem keyIndQueryToFVal_tagged_nonRo {S : Setup} (gq : KeyIndQuery S)
    (hNotRo : isRoQuery gq = false) :
    ∃ tag pay, keyIndQueryToFVal gq = .tagged tag pay ∧ tag ≠ 9 := by
  cases gq with
  | roQuery _ => simp [isRoQuery] at hNotRo
  | _ => exact ⟨_, _, rfl, by decide⟩

/-! ## 5. Main Theorem: `eval_sigHandleFn` & `fitsW` Preservation -/

/-- Evaluator correctness for the 2nd entry function `sigHandleFn` (`idSigHandle`): dispatches all
    14 `KeyIndQuery` tags plus `forgery.isSome` freeze, preserving `SigVMStructInv`, `SigRespUsedInv`,
    `SigVMInv`, `targetParty`, `signBudget ≤`, `respBytesLe`, and split RO vs online `FCost` bounds. -/
theorem eval_sigHandleFn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {oracleSem : OracleHandler W}
    {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
    {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
    {cS cB cH : Nat} {S : Setup} (hS : SetupFits32 S)
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hSig : SigCostBounded qCostSig cS cB cH)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : max (mOff + mOn + 6) (2 * Nat.log2 (mOff + mOn + 1) + 5) ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (hRU : SigRespUsedInv vs)
    (gq : KeyIndQuery S) :
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq])
      (sigHandleSpec emitPrim emitSig emitDdh (effTargetOrd tO b) vs gq)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget ≤ vs.st.inner.signBudget ∧
        SigVMStructInv S mOn' mOff' r.1 ∧
        SigRespUsedInv r.1 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
          SigVMInv S mOn' mOff' maxB r.1 ∧ respBytesLe maxB r.2 ∧
          sigHandleCostOk cS cB cH mOn mOff maxB vs gq c) := by
  intro mOn' mOff'
  have hFuelOn : mOff + mOn + 6 ≤ fuel := Nat.le_trans (Nat.le_max_left _ _) hFuel
  have hFuelLog : 2 * Nat.log2 (mOff + mOn + 1) + 5 ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) hFuel
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
    ⟨fuel - 1, (Nat.sub_add_cancel (Nat.le_trans (nat_le_ble rfl) (Nat.le_trans (Nat.le_add_left 6 _) hFuelOn))).symm⟩
  have hF5 : mOff + mOn + 5 ≤ fuel' := Nat.le_of_succ_le_succ hFuelOn
  have hF2 : mOn + 2 ≤ fuel' :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left mOn mOff) 2)
      (Nat.le_trans (Nat.add_le_add_left (nat_le_ble rfl) _) hF5)
  have hF1 : 1 ≤ fuel' := Nat.le_trans (nat_le_ble rfl) (Nat.le_trans (Nat.le_add_left 2 mOn) hF2)
  have hFRo : max (vs.fgSess.length + 3) (vs.roTree.height + 3) ≤ fuel' := by
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · exact Nat.le_trans (Nat.add_le_add_right hSt.fgSess_len 3)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left mOn mOff) 3)
          (Nat.le_trans (Nat.add_le_add_left (nat_le_ble rfl) _) hF5))
    · exact Nat.le_trans (Nat.add_le_add_right hSt.roHeight_le 3) (Nat.le_of_succ_le_succ hFuelLog)
  have hMonoOn : mOn ≤ mOn' := by
    cases hRo : isRoQuery gq <;> simp only [mOn', hRo, ↓reduceIte, Bool.false_eq_true]
    · exact Nat.le_succ _
    · exact Nat.le_refl _
  have hMonoOff : mOff ≤ mOff' := by
    cases hRo : isRoQuery gq <;> simp only [mOff', hRo, ↓reduceIte, Bool.false_eq_true]
    · exact Nat.le_refl _
    · exact Nat.le_succ _
  dsimp only [sigHandleFn, seqList]
  have hA0 := envAgrees_mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]
  cases hFgOpt : vs.st.inner.forgery with
  | some fg =>
    have hA0' := hA0.rebind 0 (sigVMStateToFVal vs) (by rw [hA0.get 0 rfl])
    refine evalOk_peel (n := 4) hA0' (by simp only [SigEvalBase.runPrefix, SigEvalBase.runBlock, SigEvalBase.runAtom,
      SigEvalBase.rmBind, SigEvalBase.rmBind2, SigEvalBase.rmTuple, SigEvalBase.rmTag, SigEvalBase.rmNat,
      SigEvalBase.rmGet, SigEvalBase.rmSet, SigEvalBase.mkRegMap, SigEvalBase.mkRegMapAux, sigVMStateToFVal,
      hFgOpt, optToFVal, SigEvalBase.runBinOp]; rfl) fun e1 hA1 => ?_
    have hA1 := hA1.rebind 0 (sigVMStateToFVal vs) (by rw [hA1.get 0 rfl]; simp only [sigVMStateToFVal, hFgOpt, optToFVal])
    dsimp only [sigHandleSpec]; simp only [hFgOpt, Option.isSome_some, ↓reduceIte]
    refine EvalOk.ifTrue_true (hA1.get 5 rfl) (evalOk_block hA1 rfl rfl fun eN hAN =>
      ⟨hAN.get 0 rfl, rfl, Nat.le_refl _, hSt.mono hMonoOn hMonoOff, hRU,
        fun _ _ _ hInv _ => ⟨hInv.mono hMonoOn hMonoOff, trivial, ?_⟩⟩)
    cases gq with
    | roQuery secrets =>
      simp only [sigHandleCostOk, fcost_add_q_eq, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.reduceAdd]
      exact ⟨fun _ => ⟨trivial, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 230 _), Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 290 _)⟩,
        fun _ => ⟨Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 430 _), Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 690 _)⟩⟩
    | _ =>
      simp only [sigHandleCostOk, fcost_add_q_eq, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.reduceAdd]
      exact ⟨Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 1300 _), Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 4700 _)⟩
  | none =>
    have hFg : vs.st.inner.forgery.isSome = false := by simp [hFgOpt]
    refine evalOk_peel (n := 4) hA0 (by simp only [SigEvalBase.runPrefix, SigEvalBase.runBlock, SigEvalBase.runAtom,
      SigEvalBase.rmBind, SigEvalBase.rmBind2, SigEvalBase.rmTuple, SigEvalBase.rmTag, SigEvalBase.rmNat,
      SigEvalBase.rmGet, SigEvalBase.rmSet, SigEvalBase.mkRegMap, SigEvalBase.mkRegMapAux, sigVMStateToFVal,
      hFgOpt, optToFVal, SigEvalBase.runBinOp]; rfl) fun e1 hA1 => ?_
    have hA1 := hA1.rebind 0 (sigVMStateToFVal vs) (by rw [hA1.get 0 rfl]; simp only [sigVMStateToFVal, hFgOpt, optToFVal])
    refine EvalOk.ifTrue_false (hA1.get 5 rfl) ?_
    cases hRo : isRoQuery gq with
    | true =>
      cases gq with
      | roQuery secrets =>
        dsimp only [sigHandleSpec]; simp only [hFg, Bool.false_eq_true, ↓reduceIte]
        refine evalOk_peel (n := 4) hA1 rfl fun e2 hA2 => EvalOk.ifTrue_true (hA2.get 5 rfl) ?_
        refine EvalOk.call (sigFProg_get_handleRoQuery tO S b) rfl ?_
        simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, hA2.get 0 rfl, hA2.get 6 rfl]
        refine (evalOk_and_support (eval_sigHandleRoQueryFn hO hC hDdh tO b vs hSt secrets hFRo)
          (sigRespUsedInv_roQuery hRU)).conseq rfl fun r eF cF ⟨⟨heF0, hTp, hSb, hSt', hInv', hNone, hSome⟩, hRU'⟩ =>
          ⟨by simp only [Function.update_self, heF0], hTp, hSb.le, hSt', hRU', fun _ _ hMB hInv hQb => by
            obtain ⟨hInvOut, hRespOut⟩ := hInv' hMB hQb hInv
            refine ⟨hInvOut, hRespOut, ?_, ?_⟩
            · intro hN; obtain ⟨hq, hs, hb, hh⟩ := hNone hN
              simp only [fcost_add_q_eq, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, ← Nat.add_assoc, Nat.reduceAdd]
              exact cost_ro_none_add hq hs hb hh (nat_le_ble rfl) (nat_le_ble rfl)
            · intro hSm; obtain ⟨hq, hs, hb, hh⟩ := hSome hSm
              simp only [fcost_add_q_eq, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, ← Nat.add_assoc, Nat.reduceAdd]
              exact cost_ro_some_add hq hs hb hh (nat_le_ble rfl) (nat_le_ble rfl)⟩
      | _ => simp [isRoQuery] at hRo
    | false =>
      simp only [mOn', mOff', hRo, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨tag, pay, hQ, hNe9⟩ := keyIndQueryToFVal_tagged_nonRo gq hRo
      have hA1' := hA1.rebind 1 (.tagged tag pay) (by rw [hA1.get 1 rfl, hQ])
      refine evalOk_peel (n := 4) hA1' rfl fun e2 hA2 => ?_
      refine EvalOk.ifTrue_false (by rw [hA2.get 5 rfl]; simp [SigEvalBase.runBinOp, beq_eq_false_iff_ne.mpr hNe9]) ?_
      refine evalOk_peel (n := 2) hA2 rfl fun e3 hA3 => ?_
      have hA3b : EnvAgrees e3 [(0, sigVMStateToFVal vs), (3, .nat tag), (6, pay)] :=
        .cons (hA3.get 0 rfl) (.cons (hA3.get 3 rfl) (.cons (hA3.get 6 rfl) .nil))
      have liftPost : ∀ {r e' c}, OnlinePost emitPrim emitSig cS cB cH mOn mOff 1280 4680 vs gq r e' c →
          e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
          r.1.st.inner.targetParty = vs.st.inner.targetParty ∧ r.1.st.inner.signBudget ≤ vs.st.inner.signBudget ∧
          SigVMStructInv S (mOn + 1) mOff r.1 ∧ SigRespUsedInv r.1 ∧
          ∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig → 2 ^ 17 ≤ maxB →
            SigVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
            SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
            sigHandleCostOk cS cB cH mOn mOff maxB vs gq
              (({} + { steps := 1 } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 }) +
               ({ steps := 1 } + (({} + { steps := 1, heap := 2 } + { steps := 1 } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 }) +
                ({ steps := 1 } + (({} + { steps := 1, heap := 2 } + { steps := 1, heap := 2 }) + ({ steps := 1 } + c)))))) := by
        intro r e' c hp
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, fun hSh hShS hMB hInv hQb => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hp.2.2.2.2.2 hSh hShS hMB hInv hQb
        refine ⟨h1, h2, sigHandleCostOk_of_online hRo ?_⟩
        have hLift := sigOnlineCost_shift (kS := 1300) (kH := 4700) h3 (c0 := { steps := 13, heap := 16 }) rfl rfl (nat_le_ble rfl) (nat_le_ble rfl)
        simpa only [sigOnlineCost, fcost_add_q_eq, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq,
          Nat.zero_add, ← Nat.add_assoc, Nat.reduceAdd] using hLift
      by_cases hLt6 : tag < 6
      · exact EvalOk.ifTrue_true (by rw [hA3.get 5 rfl]; simp [SigEvalBase.runBinOp, Syntax.FBinOp.eval, decide_eq_true hLt6])
          ((eval_sigHandleLt6 hS hO hC hSig hDdh tO b hF5 hF2 vs hSt hRU hFg hQ hLt6 hA3b).conseq rfl fun _ _ _ hp => liftPost hp)
      · exact EvalOk.ifTrue_false (by rw [hA3.get 5 rfl]; simp [SigEvalBase.runBinOp, Syntax.FBinOp.eval, decide_eq_false hLt6])
          ((eval_sigHandleGe6 hS hO hC hDdh tO b hF5 hF2 hF1 vs hSt hRU hFg hQ hLt6 hNe9 hA3b).conseq rfl fun _ _ _ hp => liftPost hp)

/-- `FVal.fitsW w` preservation for the `(st', resp)` tuple returned by `sigHandleFn`. -/
theorem sigHandleRet_fitsW {S : Setup} {mOn mOff maxB w : Nat}
    {vs : SigVMState S} {resp : KeyIndResponse}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hB : Fits w maxB) (hM : Fits w (mOn + mOff + 1))
    (hSB : Fits w vs.st.inner.signBudget)
    (hInv : SigVMInv S mOn mOff maxB vs) (hResp : respBytesLe maxB resp) :
    (FVal.tuple [sigVMStateToFVal vs, keyIndRespToFVal resp]).fitsW w := by
  simp only [FVal.fitsW, FVal.fitsWList, List.length_cons, List.length_nil, and_true]
  exact ⟨Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw),
    sigVMStateToFVal_fitsW hw hS hB hM hSB hInv, keyIndRespToFVal_fitsW hw hB hResp⟩

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDispatchEval
