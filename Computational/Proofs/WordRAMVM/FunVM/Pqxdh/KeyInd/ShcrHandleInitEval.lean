/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# SH-CR `FunVM` `handleInitiateFn` (fn 59) Evaluation & Coupling

Provides:
1. `shcrContToFVal`, `ShcrContOut`, `shcrContApply`, and `PausedFresh`.
2. `handleInitiateSpec` and `eval_handleInitiateFn` (fn 59, parameterized by `sIdxEff`, `isOpk`, `canPause`),
   establishing `c.q ≤ 18 * mOn + 11`, `FCost` bounds, `ShcrVMStructInv`/`ShcrVMInv` preservation, and `PausedFresh`.
3. `evalDistEq_handleInitiateSpec_stage1` (under `mOn ≤ b.q_total`, `effSIdx` clamping agrees with `sIdx`,
   and unused `ekASk`/`kemCoins` draws on `!sigOk` are discarded via `OracleComp.EvalDistEq.bind_const`) and
   `evalDistEq_handleInitiateSpec_stage2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup Bytes DRKey PrincipalEntry PreKeyBundleInput SessionId KeyIndQuery KeyIndResponse QueryBudget PrimQuery primSpec Primitives PrimBaseSpec primBaseImpl sampleScalar32 sampleCoins32)
open _root_.SignalPqxdh.Security (embedUnif primQ resolveSigPkPrim findHonestPrincipalPrim koskBundleOkPrim)
open _root_.SignalPqxdh.Security.RoKem (KeyIndShCrState PausedShCrData applyShCrFinish preCheckKeyIndPrim checkBundleSigsPrim finishKeyIndBasePrim runKeyIndShCrInitiatePrim pqxdhKeyIndShCrPrimImpl tryPauseKeyIndQueryPrim)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FStmt FFunc FProg FEnv FCost OracleHandler evalFStmt mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (HandlesPrimOracle CryptoInstalled primAnsToFVal primQueryOp optToFVal idCheckBundleSigs idPrimKemEncaps seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId effSIdx idSidEq idFindPrinById idHasBytes idFindHonestPrin idIsGameSpk idIsGameOpk idIsAdvReg idKoskBundleOk idSessionPartner idFindPartner idFindSessBySid idEvalRo idFinishInitiate sidEqFn findPrinByIdFn hasBytesFn findHonestPrinFn isGameSpkFn isGameOpkFn isAdvRegFn koskBundleOkFn sessionPartnerFn findPartnerFn findSessBySidFn evalRoFn finishInitiateFn mkContNone handleInitiateFn preKeyBundleToFVal sessionIdToFVal keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded ShcrVMState ShcrVMInv prinEntryToFVal spkEntryToFVal opkEntryToFVal initSessToFVal pausedToFVal shcrVMStateToFVal bundleBytesLe shortAns_kemEncaps_len evalDistEq_simulateQ_sampleBytes_32 RegMap rmGet rmSet rmGetList EnvAgrees envAgrees_mkCalleeEnv evalOk_peel_regs evalOk_block_regs evalOk_call_regs evalOk_seq_call_regs evalOk_seq_call_pure_regs evalOk_seq_randBytes_regs evalOk_ifTrue_true_regs evalOk_ifTrue_false_regs NExpr nv nle_trans nadd_le fuel_succ_of_add_le)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_findPrinByIdFn eval_findInitSessFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (fcost_add_steps fcost_add_bulk fcost_add_q fcost_add_heap EmitShort primUnitStep primUnitBulk primUnitHeap crypto_get_checkBundleSigs checkBundleSigsSpec eval_checkBundleSigs_ok findHonestPrinSpec eval_findHonestPrinFn koskBundleOkSpec eval_koskBundleOkFn simulateQ_primQueryOp_kemEncaps simulateQ_primQ_kemEncaps simulateQ_primQ_sigVerify simulateQ_primBaseImpl_embedUnif simulateQ_checkBundleSigsSpec simulateQ_findHonestPrinSpec simulateQ_findHonestPrincipalPrim simulateQ_koskBundleOkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (ShcrVMStructInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval (stripProv stripProvHst eval_call_kemEncaps finishInitiateSpec eval_finishInitiateFn evalDistEq_finishInitiateSpec)

/-! ## 1. Continuation Encoding, `PausedFresh`, & `handleInitiateSpec` -/

/-- Wire encoding of the Stage-1/Stage-2 handler continuation result:
    `.inl (st', resp)` continues (tag 0), `.inr (st', chosenPk)` pauses Stage 1 (tag 1). -/
@[expose] def shcrContToFVal {S : Setup} :
    (ShcrVMState S × KeyIndResponse) ⊕ (ShcrVMState S × Bytes) → FVal
  | .inl (vs, resp) => .tagged 0 (.tuple [shcrVMStateToFVal vs, keyIndRespToFVal resp])
  | .inr (vs, pk)   => .tagged 1 (.tuple [shcrVMStateToFVal vs, .bytes pk])

/-- Logical output of `handleInitiateSpec` / `dispatchSpec`: either a normal `(resp, hst')`
    transition or a paused Stage-1 initiation `(sid, bundle, (uIdx, uEntry))`. -/
abbrev ShcrContOut (S : Setup) :=
  (KeyIndResponse × KeyIndShCrState S) ⊕
  (SessionId S × PreKeyBundleInput × Nat × PrincipalEntry)

/-- Apply a `ShcrContOut S` outcome to a `ShcrVMState S` with updated RO tree `t'`. -/
@[expose] def shcrContApply {S : Setup} (vs : ShcrVMState S) (t' : AvlTree) :
    ShcrContOut S → (ShcrVMState S × KeyIndResponse) ⊕ (ShcrVMState S × Bytes)
  | .inl (resp, hst') => .inl ({ vs with hst := hst', roTree := t' }, resp)
  | .inr p            => .inr ({ vs with chosenPk := p.2.1.pqspkB, paused? := some p }, p.2.1.pqspkB)

/-- The paused session (if any) has a send-side `SessionId` not yet present in `sessions`. -/
@[expose] def PausedFresh {S : Setup} (vs : ShcrVMState S) : Prop :=
  ∀ p, vs.paused? = some p →
    (match p.1 with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False) ∧
    (∀ s ∈ vs.hst.base.sessions, s.sid ≠ p.1)

/-- Pure `OracleComp` specification for `handleInitiateFn` (fn 59). -/
@[expose] def handleInitiateSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (sIdxEff : Nat) (vs : ShcrVMState S) (isOpk canPause : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) :
    OracleComp (unifSpec + W) (ShcrContOut S) :=
  if (if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome) then
    if (vs.hst.base.sessions.find? fun s => s.sid == sid).isSome then
      pure (.inl (.noneResp, vs.hst))
    else
      match vs.hst.base.principals.find? fun p => p.1 == u.val with
      | none => pure (.inl (.noneResp, vs.hst))
      | some (uIdx, uEntry) => do
        let koskOk ← koskBundleOkSpec emitPrim vs.hst.base.principals
          vs.hst.base.spkBundles vs.hst.base.opkEntries vs.hst.base.advKeys bundle
        if !koskOk then
          pure (.inl (.noneResp, vs.hst))
        else do
          let peer? ← findHonestPrinSpec emitPrim vs.hst.base.principals bundle.ikB
          let sigPk := match peer? with | some (_, pe) => pe.ikAPk | none => bundle.ikB
          let sigOk ← checkBundleSigsSpec emitPrim sigPk bundle.spkB bundle.spkSig
            bundle.pqspkB bundle.pqspkSig
          if !sigOk then
            pure (.inl (.noneResp, vs.hst))
          else if canPause && (vs.hst.sendCount == sIdxEff) then
            pure (.inr (sid, bundle, (uIdx, uEntry)))
          else do
            let ekASk ← sampleBytes (W := W) 32
            let kemCoins ← sampleBytes (W := W) 32
            match ← emitPrim (.kemEncaps bundle.pqspkB kemCoins) with
            | none => pure (.inl (.noneResp, { vs.hst with sendCount := vs.hst.sendCount + 1 }))
            | some (ss, kemCt) =>
              Sum.inl <$> finishInitiateSpec emitPrim vs sid bundle uEntry ekASk ss kemCt
  else
    pure (.inl (.noneResp, vs.hst))

/-! ## 2. Evaluation of `handleInitiateFn` (fn 59) -/

section EvalHandleInit
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {oracleSem : OracleHandler W}
  {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {cS cB cH : Nat}

private def hInitPostSigsStmt (sIdxEff : Nat) : FStmt :=
  seqList [
    .ifTrue 2 (seqList [.getField 20 0 12, .constNat 21 sIdxEff, .natOp 15 .eq 20 21]) (.constBool 15 false),
    .ifTrue 15 (seqList [
      .mkTuple 20 [17, 5, 19], .mkTag 20 1 20,
      .getField 21 0 14, .setField 21 21 2 11, .setField 21 21 3 20,
      .setField 0 0 14 21, .mkTuple 22 [0, 11], .mkTag 0 1 22])
      (seqList [
        .randBytes 20 32, .randBytes 21 32,
        .call 22 (cryptoBaseId + idPrimKemEncaps) [11, 21],
        .getTag 13 22, .natOp 15 .eq 13 14,
        .ifTrue 15 (seqList [
          .getPay 22 22, .getField 21 22 0, .getField 23 22 1,
          .call 22 idFinishInitiate [0, 17, 5, 19, 20, 21, 23], .mkTag 0 0 22])
          (seqList [.getField 20 0 12, .natOp 20 .add 20 14, .setField 0 0 12 20,
            mkContNone 0 0 22 23])])]

private def hInitPostKoskStmt (sIdxEff : Nat) : FStmt :=
  seqList [
    .call 20 idFindHonestPrin [18, 6], .getTag 13 20, .natOp 15 .eq 13 14,
    .ifTrue 15 (seqList [.getPay 20 20, .getField 20 20 2]) (.mov 20 6),
    .call 15 (cryptoBaseId + idCheckBundleSigs) [20, 8, 9, 11, 12],
    .ifTrue 15 (hInitPostSigsStmt sIdxEff) (mkContNone 0 0 22 23)]

private def hInitPostFindPStmt (sIdxEff : Nat) : FStmt :=
  seqList [
    .getPay 19 19, .getField 20 0 2, .getField 21 0 3, .getField 22 0 10,
    .call 15 idKoskBundleOk [18, 20, 21, 22, 5],
    .ifTrue 15 (hInitPostKoskStmt sIdxEff) (mkContNone 0 0 22 23)]

private def hInitPostFindSStmt (sIdxEff : Nat) : FStmt :=
  seqList [
    .getField 18 0 1, .call 19 idFindPrinById [18, 3], .getTag 13 19, .natOp 15 .eq 13 14,
    .ifTrue 15 (hInitPostFindPStmt sIdxEff) (mkContNone 0 0 22 23)]

private def hInitPostSigsComp {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (sIdxEff : Nat) (vs : ShcrVMState S) (canPause : Bool)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uIdx : Nat) (uEntry : PrincipalEntry) :
    OracleComp (unifSpec + W) (ShcrContOut S) :=
  if canPause && (vs.hst.sendCount == sIdxEff) then
    pure (.inr (sid, bundle, (uIdx, uEntry)))
  else do
    let ekASk ← sampleBytes (W := W) 32
    let kemCoins ← sampleBytes (W := W) 32
    match ← emitPrim (.kemEncaps bundle.pqspkB kemCoins) with
    | none => pure (.inl (.noneResp, { vs.hst with sendCount := vs.hst.sendCount + 1 }))
    | some (ss, kemCt) =>
      Sum.inl <$> finishInitiateSpec emitPrim vs sid bundle uEntry ekASk ss kemCt

private def hInitPostKoskComp {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (sIdxEff : Nat) (vs : ShcrVMState S) (canPause : Bool)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uIdx : Nat) (uEntry : PrincipalEntry) :
    OracleComp (unifSpec + W) (ShcrContOut S) := do
  let peer? ← findHonestPrinSpec emitPrim vs.hst.base.principals bundle.ikB
  let sigPk := match peer? with | some (_, pe) => pe.ikAPk | none => bundle.ikB
  let sigOk ← checkBundleSigsSpec emitPrim sigPk bundle.spkB bundle.spkSig
    bundle.pqspkB bundle.pqspkSig
  if !sigOk then pure (.inl (.noneResp, vs.hst))
  else hInitPostSigsComp emitPrim sIdxEff vs canPause sid bundle uIdx uEntry

private theorem decide_eq_beq (a b : Nat) : decide (a = b) = (a == b) := by
  cases h : (a == b)
  · exact decide_eq_false (Nat.ne_of_beq_eq_false h)
  · exact decide_eq_true (Nat.eq_of_beq_eq_true h)

private theorem mkReg {env : FEnv} {m m' : RegMap} (hA : EnvAgrees env m) (r : FVar) {v : FVal}
    (hr : rmGet m r = some v) (hA' : EnvAgrees env m') : EnvAgrees env ((r, v) :: m') :=
  EnvAgrees.cons (hA.get r hr) hA'

private structure HInitCtx (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH : Nat) (S : Setup) where
  mOn : Nat
  mOff : Nat
  vs : ShcrVMState S
  bundle : PreKeyBundleInput

private inductive HInitPost {S : Setup}
    (ctx : HInitCtx emitPrim cS cB cH S)
    (qK qC sM sC bM bC hM hB hC : Nat)
    (res : ShcrContOut S) (e' : FEnv) (c : FCost) : Prop where
  | mk (t' : AvlTree)
      (h0 : e' 0 = shcrContToFVal (shcrContApply ctx.vs t' res))
      (hSt : ShcrVMStructInv S (ctx.mOn + 1) ctx.mOff
        (match shcrContApply ctx.vs t' res with | .inl (v, _) => v | .inr (v, _) => v))
      (hPF : ctx.vs.paused? = none → PausedFresh
        (match shcrContApply ctx.vs t' res with | .inl (v, _) => v | .inr (v, _) => v))
      (hq : c.q ≤ qK * ctx.mOn + qC)
      (hInv : ∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S ctx.mOn ctx.mOff maxB ctx.vs →
        bundleBytesLe maxB ctx.bundle →
        ShcrVMInv S (ctx.mOn + 1) ctx.mOff maxB
          (match shcrContApply ctx.vs t' res with | .inl (v, _) => v | .inr (v, _) => v) ∧
        c.steps ≤ (qK * ctx.mOn + qC) * primUnitStep cS maxB + 200 * (ctx.vs.roTree.height + 1) + sM * ctx.mOn + sC ∧
        c.bulk ≤ (qK * ctx.mOn + qC) * primUnitBulk cB maxB + (4 * (ctx.vs.roTree.height + 1) + bM * ctx.mOn + bC) * maxB + 120 ∧
        c.heap ≤ (qK * ctx.mOn + qC) * primUnitHeap cH maxB + 140 * (ctx.vs.roTree.height + 1) + hM * ctx.mOn + hB * maxB + hC)

private theorem HInitPost.toPublic {S : Setup}
    {ctx : HInitCtx emitPrim cS cB cH S}
    {qK qC sM sC bM bC hM hB hC : Nat}
    {res : ShcrContOut S} {e' : FEnv} {c : FCost}
    (h : HInitPost ctx qK qC sM sC bM bC hM hB hC res e' c) :
    ∃ t' : AvlTree,
      let out := shcrContApply ctx.vs t' res
      let vs' := match out with | .inl (v, _) => v | .inr (v, _) => v
      e' 0 = shcrContToFVal out ∧
      ShcrVMStructInv S (ctx.mOn + 1) ctx.mOff vs' ∧
      (ctx.vs.paused? = none → PausedFresh vs') ∧
      c.q ≤ qK * ctx.mOn + qC ∧
      (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S ctx.mOn ctx.mOff maxB ctx.vs →
        bundleBytesLe maxB ctx.bundle →
        ShcrVMInv S (ctx.mOn + 1) ctx.mOff maxB vs' ∧
        c.steps ≤ (qK * ctx.mOn + qC) * primUnitStep cS maxB + 200 * (ctx.vs.roTree.height + 1) + sM * ctx.mOn + sC ∧
        c.bulk ≤ (qK * ctx.mOn + qC) * primUnitBulk cB maxB + (4 * (ctx.vs.roTree.height + 1) + bM * ctx.mOn + bC) * maxB + 120 ∧
        c.heap ≤ (qK * ctx.mOn + qC) * primUnitHeap cH maxB + 140 * (ctx.vs.roTree.height + 1) + hM * ctx.mOn + hB * maxB + hC) :=
  match h with
  | .mk t' h0 hSt hPF hq hc => ⟨t', h0, hSt, hPF, hq, hc⟩

private theorem HInitPost.add_const {S : Setup} {ctx : HInitCtx emitPrim cS cB cH S}
    {qK qC sM sC1 sC2 bM bC hM hB hC1 hC2 dS dH : Nat} {res : ShcrContOut S} {e' : FEnv} {c0 c : FCost}
    (hq0 : c0.q = 0) (hs0 : c0.steps ≤ dS) (hb0 : c0.bulk = 0) (hh0 : c0.heap ≤ dH)
    (hsC : sC1 + dS ≤ sC2) (hhC : hC1 + dH ≤ hC2)
    (h : HInitPost ctx qK qC sM sC1 bM bC hM hB hC1 res e' c) :
    HInitPost ctx qK qC sM sC2 bM bC hM hB hC2 res e' (c0 + c) := by
  rcases h with ⟨t', h0, hSt, hPF, hq, hc⟩
  refine ⟨t', h0, hSt, hPF, by simpa only [fcost_add_q, hq0, Nat.zero_add] using hq, fun hSh hInv hBun => ?_⟩
  obtain ⟨hInv', hs, hb, hh⟩ := hc hSh hInv hBun
  refine ⟨hInv', ?_, by simpa only [fcost_add_bulk, hb0, Nat.zero_add] using hb, ?_⟩
  · rw [fcost_add_steps]; refine Nat.le_trans (Nat.add_le_add hs0 hs) ?_
    rw [Nat.add_comm dS, Nat.add_assoc]; exact Nat.add_le_add_left hsC _
  · rw [fcost_add_heap]; refine Nat.le_trans (Nat.add_le_add hh0 hh) ?_
    rw [Nat.add_comm dH, Nat.add_assoc]; exact Nat.add_le_add_left hhC _

private theorem eval_mkContNone_at {S : Setup} {p : FProg} {fuel : Nat}
    (ctx : HInitCtx emitPrim cS cB cH S) (hSt : ShcrVMStructInv S ctx.mOn ctx.mOff ctx.vs)
    {qK qC sM bM bC hM hB : Nat}
    {env : FEnv} {m : RegMap} (hA : EnvAgrees env m)
    (h0 : rmGet m 0 = some (shcrVMStateToFVal ctx.vs) := by rfl) :
    EvalOk oracleSem p fuel (mkContNone 0 0 22 23) env (pure (.inl (.noneResp, ctx.vs.hst)))
      (HInitPost ctx qK qC sM 10 bM bC hM hB 15) := by
  refine evalOk_block_regs (EnvAgrees.cons (hA.get 0 h0) .nil) rfl rfl ?_; intro _ hA'
  exact ⟨ctx.vs.roTree, hA'.get 0 rfl, hSt.mono (Nat.le_succ _) (Nat.le_refl _),
    (fun hNone q hq => by dsimp only [shcrContApply, PausedFresh] at hq; rw [hNone] at hq; cases hq),
    Nat.zero_le _, fun _ hInv _ =>
    ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
     Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _),
     Nat.zero_le _,
     Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _)⟩⟩

private theorem HInitPost.add_lin {S : Setup} {ctx : HInitCtx emitPrim cS cB cH S}
    {qK qC sM1 sM2 sC1 sC2 bM bC hM1 hM2 hB hC1 hC2 dSM dSC dHM dHC : Nat}
    {res : ShcrContOut S} {e' : FEnv} {c0 c : FCost}
    (hq0 : c0.q = 0) (hb0 : c0.bulk = 0)
    (hs0 : c0.steps ≤ dSM * ctx.mOn + dSC) (hh0 : c0.heap ≤ dHM * ctx.mOn + dHC)
    (hsM : sM1 + dSM ≤ sM2) (hsC : sC1 + dSC ≤ sC2)
    (hhM : hM1 + dHM ≤ hM2) (hhC : hC1 + dHC ≤ hC2)
    (h : HInitPost ctx qK qC sM1 sC1 bM bC hM1 hB hC1 res e' c) :
    HInitPost ctx qK qC sM2 sC2 bM bC hM2 hB hC2 res e' (c0 + c) := by
  rcases h with ⟨t', h0, hSt, hPF, hq, hc⟩
  refine ⟨t', h0, hSt, hPF, by simpa only [fcost_add_q, hq0, Nat.zero_add] using hq, fun {maxB} hSh hInv hBun => ?_⟩
  obtain ⟨hInv', hs, hb, hh⟩ := hc hSh hInv hBun
  refine ⟨hInv', ?_, by simpa only [fcost_add_bulk, hb0, Nat.zero_add] using hb, ?_⟩
  · rw [fcost_add_steps]
    refine Nat.le_trans (Nat.add_le_add hs0 hs) ?_
    have h1 : (dSM * ctx.mOn + dSC) + (((qK * ctx.mOn + qC) * primUnitStep cS maxB + 200 * (ctx.vs.roTree.height + 1)) + sM1 * ctx.mOn + sC1) ≤
        ((qK * ctx.mOn + qC) * primUnitStep cS maxB + 200 * (ctx.vs.roTree.height + 1)) + (sM1 + dSM) * ctx.mOn + (sC1 + dSC) :=
      NExpr.le_of_check [ctx.mOn, (qK * ctx.mOn + qC) * primUnitStep cS maxB + 200 * (ctx.vs.roTree.height + 1), dSM, dSC, sM1, sC1]
        ((nv 2 * nv 0 + nv 3) + (nv 1 + nv 4 * nv 0 + nv 5)) (nv 1 + (nv 4 + nv 2) * nv 0 + (nv 5 + nv 3)) rfl
    exact Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right ctx.mOn hsM) _) hsC)
  · rw [fcost_add_heap]
    refine Nat.le_trans (Nat.add_le_add hh0 hh) ?_
    have h1 : (dHM * ctx.mOn + dHC) + (((qK * ctx.mOn + qC) * primUnitHeap cH maxB + 140 * (ctx.vs.roTree.height + 1)) + hM1 * ctx.mOn + hB * maxB + hC1) ≤
        ((qK * ctx.mOn + qC) * primUnitHeap cH maxB + 140 * (ctx.vs.roTree.height + 1)) + (hM1 + dHM) * ctx.mOn + hB * maxB + (hC1 + dHC) :=
      NExpr.le_of_check [ctx.mOn, (qK * ctx.mOn + qC) * primUnitHeap cH maxB + 140 * (ctx.vs.roTree.height + 1), dHM, dHC, hM1, hC1, hB * maxB]
        ((nv 2 * nv 0 + nv 3) + (nv 1 + nv 4 * nv 0 + nv 6 + nv 5)) (nv 1 + (nv 4 + nv 2) * nv 0 + nv 6 + (nv 5 + nv 3)) rfl
    exact Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right ctx.mOn hhM) _) _) hhC)

private theorem eval_hInitPostSigs (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p)
    (hER : p[idEvalRo]? = some evalRoFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn)
    (hFPa : p[idFindPartner]? = some findPartnerFn)
    (hFI : p[idFinishInitiate]? = some finishInitiateFn)
    {S : Setup} {fuel : Nat} (ctx : HInitCtx emitPrim cS cB cH S)
    (hFuel : ctx.mOn + 2 * Nat.log2 (ctx.mOff + ctx.mOn + 1) + 9 ≤ fuel)
    (sIdxEff : Nat) (hSt : ShcrVMStructInv S ctx.mOn ctx.mOff ctx.vs)
    (canPause : Bool) (sid : SessionId S)
    (hSidKind : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hSidFresh : ∀ s ∈ ctx.vs.hst.base.sessions, s.sid ≠ sid)
    (uIdx : Nat) (uEntry : PrincipalEntry)
    (hUIn : (uIdx, uEntry) ∈ ctx.vs.hst.base.principals) (env : FEnv)
    (hA : EnvAgrees env [(0, shcrVMStateToFVal ctx.vs), (2, .bool canPause),
      (5, preKeyBundleToFVal ctx.bundle), (11, .bytes ctx.bundle.pqspkB), (14, .nat 1),
      (17, sessionIdToFVal sid), (19, prinEntryToFVal uIdx uEntry)]) :
    EvalOk oracleSem p fuel (hInitPostSigsStmt sIdxEff) env
      (hInitPostSigsComp emitPrim sIdxEff ctx.vs canPause sid ctx.bundle uIdx uEntry)
      (HInitPost ctx 10 6 120 710 8 25 120 25 710) := by
  have hAfter1 : ∀ (e1 : FEnv) (c1 : FCost), c1.q = 0 → c1.steps ≤ 8 → c1.bulk = 0 → c1.heap ≤ 8 →
      EnvAgrees e1 [(0, shcrVMStateToFVal ctx.vs), (5, preKeyBundleToFVal ctx.bundle),
        (11, .bytes ctx.bundle.pqspkB), (14, .nat 1),
        (15, .bool (canPause && (ctx.vs.hst.sendCount == sIdxEff))),
        (17, sessionIdToFVal sid), (19, prinEntryToFVal uIdx uEntry)] →
      EvalOk oracleSem p fuel
        (.ifTrue 15 (seqList [
          .mkTuple 20 [17, 5, 19], .mkTag 20 1 20,
          .getField 21 0 14, .setField 21 21 2 11, .setField 21 21 3 20,
          .setField 0 0 14 21, .mkTuple 22 [0, 11], .mkTag 0 1 22])
          (seqList [
            .randBytes 20 32, .randBytes 21 32,
            .call 22 (cryptoBaseId + idPrimKemEncaps) [11, 21],
            .getTag 13 22, .natOp 15 .eq 13 14,
            .ifTrue 15 (seqList [
              .getPay 22 22, .getField 21 22 0, .getField 23 22 1,
              .call 22 idFinishInitiate [0, 17, 5, 19, 20, 21, 23], .mkTag 0 0 22])
              (seqList [.getField 20 0 12, .natOp 20 .add 20 14, .setField 0 0 12 20,
                mkContNone 0 0 22 23])]))
        e1 (hInitPostSigsComp emitPrim sIdxEff ctx.vs canPause sid ctx.bundle uIdx uEntry)
        (fun res e' c => HInitPost ctx 10 6 120 710 8 25 120 25 710 res e' (c1 + c)) := by
    intro e1 c1 hq1 hs1 hb1 hh1 hA1
    refine EvalOk.conseq (post := HInitPost ctx 10 6 120 702 8 25 120 25 702) ?_ rfl
      (fun _ _ _ h => h.add_const hq1 hs1 hb1 hh1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
    dsimp only [hInitPostSigsComp]
    cases hP : (canPause && (ctx.vs.hst.sendCount == sIdxEff)) with
    | true =>
      simp only [ite_true]
      refine evalOk_ifTrue_true_regs hA1 rfl hP ?_
      let pNew : SessionId S × PreKeyBundleInput × Nat × PrincipalEntry := (sid, ctx.bundle, (uIdx, uEntry))
      let vsP : ShcrVMState S := { ctx.vs with chosenPk := ctx.bundle.pqspkB, paused? := some pNew }
      refine evalOk_block_regs hA1 rfl rfl ?_; intro _ hA2
      have hUStr : uIdx < S.N_id ∧ uEntry.secIKAsign = uEntry.secIKA0 ∧ uEntry.ikSignPk = uEntry.ikAPk :=
        ⟨hSt.prinKeys.2 (uIdx, uEntry) hUIn, hSt.oneKey (uIdx, uEntry) hUIn⟩
      have hStP : ShcrVMStructInv S (ctx.mOn + 1) ctx.mOff vsP :=
        ⟨hSt.roWf, hSt.roSync, Nat.le_trans hSt.roSize (Nat.le_succ _), hSt.roAllDRKey, hSt.oneKey,
         hSt.prinKeys, hSt.spkKeys, hSt.opkKeys, hSt.sessKeys, hSt.respKeys,
         Nat.le_succ_of_le hSt.prinLen, Nat.le_succ_of_le hSt.spkLen, Nat.le_succ_of_le hSt.opkLen,
         Nat.le_succ_of_le hSt.sessLen, Nat.le_succ_of_le hSt.respLen,
         Nat.le_succ_of_le hSt.usedOpkLen, Nat.le_succ_of_le hSt.usedNoLen,
         Nat.le_succ_of_le hSt.seenLen, Nat.le_succ_of_le hSt.advLen,
         Nat.le_succ_of_le hSt.recvLen, Nat.le_succ_of_le hSt.sendLe,
         hSt.usedOpkKeys, hSt.usedNoKeys, hSt.seenKeys,
         fun q hq => by rcases Option.some.inj hq with rfl; exact hUStr⟩
      refine ⟨ctx.vs.roTree, hA2.get 0 rfl, hStP,
        (fun _ q hq => by rcases Option.some.inj hq with rfl; exact ⟨hSidKind, hSidFresh⟩),
        Nat.zero_le _, fun _ hInv hBun => ?_⟩
      have hUBy := hInv.prinBytes (uIdx, uEntry) hUIn
      exact ⟨⟨hInv.maxBGe, hStP.roWf, hStP.roSync, hStP.roSize, hInv.roAllKV, hStP.oneKey,
        hStP.prinKeys, hStP.spkKeys, hStP.opkKeys, hStP.sessKeys, hStP.respKeys,
        hStP.prinLen, hStP.spkLen, hStP.opkLen, hStP.sessLen, hStP.respLen,
        hStP.usedOpkLen, hStP.usedNoLen, hStP.seenLen, hStP.advLen, hStP.recvLen, hStP.sendLe,
        hInv.prinBytes, hInv.spkBytes, hInv.opkBytes, hInv.sessBytes, hInv.respBytes,
        hStP.usedOpkKeys, hStP.usedNoKeys, hStP.seenKeys, hInv.seenBytes, hInv.advBytes, hInv.recvBytes,
        ⟨hInv.metaBytes.1, hInv.metaBytes.2.1, hBun.2.2.2.2.1, hInv.metaBytes.2.2.2.1, hInv.metaBytes.2.2.2.2⟩,
        fun q hq => by rcases Option.some.inj hq with rfl; exact ⟨hBun, hUStr.1, hUBy.1, hUBy.2, hUStr.2.1, hUStr.2.2⟩⟩,
        Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _),
        Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _),
        Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _)⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine evalOk_ifTrue_false_regs hA1 rfl hP ?_
      dsimp only [seqList]
      refine evalOk_seq_randBytes_regs hA1 fun ekASk hEkLen _ hA2 => ?_
      refine evalOk_seq_randBytes_regs hA2 fun kemCoins hCoLen e3 hA3 => ?_
      have hFuel1 : 1 ≤ fuel := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_trans (Nat.le_add_left 9 _) hFuel)
      refine ShcrEvalBase.EvalOk.seq_step (eval_call_kemEncaps hO hC hInst (fuel := fuel) hFuel1 22 11 21 e3
        ctx.bundle.pqspkB kemCoins (hA3.get 11 rfl) (hA3.get 21 rfl)) ?_
      intro kemRes e4 c4 ⟨he4, hSup, hq4, hc4⟩
      subst he4
      have hA4 := hA3.update 22 (primAnsToFVal (.kemEncaps ctx.bundle.pqspkB kemCoins) kemRes)
      cases kemRes with
      | none =>
        let vsN : ShcrVMState S := { ctx.vs with hst := { ctx.vs.hst with sendCount := ctx.vs.hst.sendCount + 1 } }
        refine evalOk_peel_regs (n := 2) hA4 rfl ?_; intro _ hA5
        refine evalOk_ifTrue_false_regs hA5 rfl rfl ?_
        refine evalOk_block_regs hA5 rfl rfl ?_; intro _ hA6
        have hStN : ShcrVMStructInv S (ctx.mOn + 1) ctx.mOff vsN :=
          ⟨hSt.roWf, hSt.roSync, Nat.le_trans hSt.roSize (Nat.le_succ _), hSt.roAllDRKey, hSt.oneKey,
           hSt.prinKeys, hSt.spkKeys, hSt.opkKeys, hSt.sessKeys, hSt.respKeys,
           Nat.le_succ_of_le hSt.prinLen, Nat.le_succ_of_le hSt.spkLen, Nat.le_succ_of_le hSt.opkLen,
           Nat.le_succ_of_le hSt.sessLen, Nat.le_succ_of_le hSt.respLen,
           Nat.le_succ_of_le hSt.usedOpkLen, Nat.le_succ_of_le hSt.usedNoLen,
           Nat.le_succ_of_le hSt.seenLen, Nat.le_succ_of_le hSt.advLen,
           Nat.le_succ_of_le hSt.recvLen, Nat.succ_le_succ hSt.sendLe,
           hSt.usedOpkKeys, hSt.usedNoKeys, hSt.seenKeys, hSt.pausedStruct⟩
        refine ⟨ctx.vs.roTree, hA6.get 0 rfl, hStN,
          (fun hNone q hq => by dsimp only [shcrContApply, PausedFresh] at hq; rw [hNone] at hq; cases hq),
          by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]
             exact Nat.le_trans hq4 (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _)),
          fun {maxB} _ hInv hBun => ?_⟩
        obtain ⟨hs4, hb4, hh4⟩ := hc4 hInv.maxBGe hBun.2.2.2.2.1
          (Nat.le_trans (Nat.le_of_eq hCoLen) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hInv.maxBGe))
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add, Nat.add_zero]
        exact ⟨⟨hInv.maxBGe, hStN.roWf, hStN.roSync, hStN.roSize, hInv.roAllKV, hStN.oneKey,
          hStN.prinKeys, hStN.spkKeys, hStN.opkKeys, hStN.sessKeys, hStN.respKeys,
          hStN.prinLen, hStN.spkLen, hStN.opkLen, hStN.sessLen, hStN.respLen,
          hStN.usedOpkLen, hStN.usedNoLen, hStN.seenLen, hStN.advLen, hStN.recvLen, hStN.sendLe,
          hInv.prinBytes, hInv.spkBytes, hInv.opkBytes, hInv.sessBytes, hInv.respBytes,
          hStN.usedOpkKeys, hStN.usedNoKeys, hStN.seenKeys, hInv.seenBytes, hInv.advBytes,
          hInv.recvBytes, hInv.metaBytes, hInv.pausedOk⟩,
          nle_trans [ctx.mOn, primUnitStep cS maxB, ctx.vs.roTree.height]
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs4 (show _ ≤ 20 from Nat.le_of_ble_eq_true rfl)) 33) 33) 1)
            (e1 := 1 + (33 + (33 + (nv 1 + 20))))
            (e2 := (10 * nv 0 + 6) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 702),
          nle_trans [ctx.mOn, primUnitBulk cB maxB, ctx.vs.roTree.height, maxB]
            (Nat.add_le_add hb4 (show _ ≤ 40 from Nat.le_of_ble_eq_true rfl))
            (e1 := nv 1 + 40)
            (e2 := (10 * nv 0 + 6) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120),
          nle_trans [ctx.mOn, primUnitHeap cH maxB, ctx.vs.roTree.height, maxB]
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hh4 (show _ ≤ 40 from Nat.le_of_ble_eq_true rfl)) 34) 34)
            (e1 := 34 + (34 + (nv 1 + 40)))
            (e2 := (10 * nv 0 + 6) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 702)⟩
      | some pair =>
        rcases pair with ⟨ss, kemCt⟩
        refine evalOk_peel_regs (n := 2) hA4 rfl ?_; intro _ hA5
        refine evalOk_ifTrue_true_regs hA5 rfl rfl ?_
        refine evalOk_peel_regs (n := 3) hA5 rfl ?_; intro e6 hA6
        rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
        refine (ShcrEvalBase.EvalOk.seq_step (comp2 := fun res => pure (Sum.inl res))
          (post1 := fun res e7 c7 => ∃ t' : AvlTree,
            let vs' : ShcrVMState S := { ctx.vs with hst := res.2, roTree := t' }
            e7 22 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
            ShcrVMStructInv S (ctx.mOn + 1) ctx.mOff vs' ∧ c7.q ≤ 10 * ctx.mOn + 5 ∧
            (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S ctx.mOn ctx.mOff maxB ctx.vs →
              bundleBytesLe maxB ctx.bundle →
              ShcrVMInv S (ctx.mOn + 1) ctx.mOff maxB vs' ∧
              c7.steps ≤ (10 * ctx.mOn + 5) * primUnitStep cS maxB + 200 * (ctx.vs.roTree.height + 1) + 120 * ctx.mOn + 609 ∧
              c7.bulk ≤ (10 * ctx.mOn + 5) * primUnitBulk cB maxB + (4 * (ctx.vs.roTree.height + 1) + 8 * ctx.mOn + 25) * maxB + 120 ∧
              c7.heap ≤ (10 * ctx.mOn + 5) * primUnitHeap cH maxB + 140 * (ctx.vs.roTree.height + 1) + 120 * ctx.mOn + 25 * maxB + 600))
          (evalOk_call_regs hFI rfl hA6 rfl
            ((eval_finishInitiateFn hO hC hAvl hInst hER hFP hSP hFPa hf'
              ctx.vs hSt sid hSidKind hSidFresh ctx.bundle uIdx uEntry ekASk ss kemCt).conseq rfl
              fun res e0 c0 ⟨t', h0', hSt', hq0, hc0⟩ =>
                ⟨t', by simp [Function.update, h0'], hSt', by simpa only [fcost_add_q, Nat.zero_add] using hq0,
                 fun {maxB} hSh hInv hBun => by
                  have hUBy := hInv.prinBytes (uIdx, uEntry) hUIn
                  have hKEB := shortAns_kemEncaps_len (hSh (.kemEncaps ctx.bundle.pqspkB kemCoins) (some (ss, kemCt)) hSup)
                  have hMaxB := hInv.maxBGe
                  obtain ⟨hInv', hs0, hb0, hh0⟩ := hc0 hSh hInv hBun hUBy.1 hUBy.2
                    (Nat.le_trans (Nat.le_of_eq hEkLen) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hMaxB))
                    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add hKEB.1 (Nat.le_refl _)) (Nat.le_refl _))
                      (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hMaxB))
                    (Nat.le_trans hKEB.2 (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hMaxB))
                  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
                  exact ⟨hInv',
                    nle_trans [ctx.mOn, primUnitStep cS maxB, ctx.vs.roTree.height] (Nat.add_le_add_left hs0 9)
                      (e1 := 9 + ((10 * nv 0 + 5) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 600))
                      (e2 := (10 * nv 0 + 5) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 609),
                    hb0, hh0⟩⟩)) ?_).conseq (map_eq_pure_bind _ _).symm (fun _ _ _ h => h)
        intro res e7 c7 ⟨t', h22, hSt', hq7, hc7⟩
        refine evalOk_block_regs (EnvAgrees.cons h22 .nil) rfl rfl ?_; intro _ hA8
        refine ⟨t', hA8.get 0 rfl, hSt',
          (fun hNone q hq => by dsimp only [shcrContApply, PausedFresh] at hq; rw [hNone] at hq; cases hq),
          by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]
             exact nadd_le [ctx.mOn] hq4 hq7 (ea := 1) (eb := 10 * nv 0 + 5) (rhs := 10 * nv 0 + 6),
          fun {maxB} hSh hInv hBun => ?_⟩
        obtain ⟨hs4, hb4, hh4⟩ := hc4 hInv.maxBGe hBun.2.2.2.2.1
          (Nat.le_trans (Nat.le_of_eq hCoLen) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hInv.maxBGe))
        obtain ⟨hInv', hs7, hb7, hh7⟩ := hc7 hSh hInv hBun
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add, Nat.add_zero]
        exact ⟨hInv',
          nle_trans [ctx.mOn, primUnitStep cS maxB, ctx.vs.roTree.height]
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs4
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hs7 1) 3) 1) 2)) 33) 33) 1)
            (e1 := 1 + (33 + (33 + (nv 1 + (2 + (1 + (3 + (((10 * nv 0 + 5) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 609) + 1))))))))
            (e2 := (10 * nv 0 + 6) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 702),
          nadd_le [ctx.mOn, primUnitBulk cB maxB, ctx.vs.roTree.height, maxB] hb4 hb7
            (ea := nv 1) (eb := (10 * nv 0 + 5) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120)
            (rhs := (10 * nv 0 + 6) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120),
          nle_trans [ctx.mOn, primUnitHeap cH maxB, ctx.vs.roTree.height, maxB]
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hh4
              (Nat.add_le_add_left (Nat.add_le_add_right hh7 3) 4)) 34) 34)
            (e1 := 34 + (34 + (nv 1 + (4 + (((10 * nv 0 + 5) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 600) + 3)))))
            (e2 := (10 * nv 0 + 6) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 702)⟩
  dsimp only [hInitPostSigsStmt, seqList]
  cases canPause with
  | false =>
    refine evalOk_peel_regs (n := 1) hA rfl ?_; intro e1 hA1
    exact hAfter1 e1 _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
      (mkReg hA1 0 rfl <| mkReg hA1 5 rfl <| mkReg hA1 11 rfl <| mkReg hA1 14 rfl <|
        mkReg hA1 15 rfl <| mkReg hA1 17 rfl <| mkReg hA1 19 rfl <| .nil)
  | true =>
    refine evalOk_peel_regs (n := 1) hA rfl ?_; intro e1 hA1
    have hA1' := hA1.rebind 15 (.bool (ctx.vs.hst.sendCount == sIdxEff)) (by rw [hA1.get 15 rfl]; exact congrArg FVal.bool (decide_eq_beq _ _))
    exact hAfter1 e1 _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
      (mkReg hA1' 0 rfl <| mkReg hA1' 5 rfl <| mkReg hA1' 11 rfl <| mkReg hA1' 14 rfl <|
        mkReg hA1' 15 rfl <| mkReg hA1' 17 rfl <| mkReg hA1' 19 rfl <| .nil)

private theorem eval_hInitPostKosk (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p)
    (hER : p[idEvalRo]? = some evalRoFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn)
    (hFPa : p[idFindPartner]? = some findPartnerFn)
    (hFI : p[idFinishInitiate]? = some finishInitiateFn)
    {S : Setup} {fuel : Nat} (ctx : HInitCtx emitPrim cS cB cH S)
    (hFuel : ctx.mOn + 2 * Nat.log2 (ctx.mOff + ctx.mOn + 1) + 9 ≤ fuel)
    (sIdxEff : Nat) (hSt : ShcrVMStructInv S ctx.mOn ctx.mOff ctx.vs)
    (canPause : Bool) (sid : SessionId S)
    (hSidKind : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hSidFresh : ∀ s ∈ ctx.vs.hst.base.sessions, s.sid ≠ sid)
    (uIdx : Nat) (uEntry : PrincipalEntry)
    (hUIn : (uIdx, uEntry) ∈ ctx.vs.hst.base.principals) (env : FEnv)
    (hA : EnvAgrees env [(0, shcrVMStateToFVal ctx.vs), (2, .bool canPause),
      (5, preKeyBundleToFVal ctx.bundle), (6, .bytes ctx.bundle.ikB),
      (8, .bytes ctx.bundle.spkB), (9, .bytes ctx.bundle.spkSig),
      (11, .bytes ctx.bundle.pqspkB), (12, .bytes ctx.bundle.pqspkSig), (14, .nat 1),
      (17, sessionIdToFVal sid), (18, .list (ctx.vs.hst.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
      (19, prinEntryToFVal uIdx uEntry)]) :
    EvalOk oracleSem p fuel (hInitPostKoskStmt sIdxEff) env
      (hInitPostKoskComp emitPrim sIdxEff ctx.vs canPause sid ctx.bundle uIdx uEntry)
      (HInitPost ctx 12 8 140 760 9 27 140 27 750) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
  have hFuelFP : ctx.vs.hst.base.principals.length + 2 ≤ f' :=
    Nat.le_trans (Nat.add_le_add hSt.prinLen (Nat.le_of_ble_eq_true rfl))
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 8) hf')
  have hFuelSig : 1 ≤ f' := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_trans (Nat.le_add_left 8 _) hf')
  dsimp only [hInitPostKoskStmt, hInitPostKoskComp, seqList]
  refine evalOk_seq_call_regs (args := [18, 6])
    (comp2 := fun peer? =>
      let sigPk := match peer? with | some (_, pe) => pe.ikAPk | none => ctx.bundle.ikB
      do let sigOk ← checkBundleSigsSpec emitPrim sigPk ctx.bundle.spkB ctx.bundle.spkSig ctx.bundle.pqspkB ctx.bundle.pqspkSig
         if !sigOk then pure (.inl (.noneResp, ctx.vs.hst))
         else hInitPostSigsComp emitPrim sIdxEff ctx.vs canPause sid ctx.bundle uIdx uEntry)
    (retOf := fun p? => optToFVal (fun x => prinEntryToFVal x.1 x.2) p?)
    hFP rfl hA rfl (eval_findHonestPrinFn hO hC hInst ctx.vs.hst.base.principals ctx.bundle.ikB hFuelFP)
    (fun _ _ _ h => h.1) ?_
  intro peer? _ cFP ⟨_, hPMem, hqFP, hcFP⟩ _ hA1
  let sigPk := match peer? with | some (_, pe) => pe.ikAPk | none => ctx.bundle.ikB
  refine EvalOk.conseq (post := HInitPost ctx 10 8 120 740 8 27 120 27 734) ?_ rfl fun res e' c2 ⟨t', h0', hSt', hPF', hq2, hc2⟩ => ?_
  · have hAfterPeer : ∀ (e2 : FEnv) (cP : FCost), cP.q = 0 → cP.steps ≤ 8 → cP.bulk = 0 → cP.heap ≤ 8 →
        EnvAgrees e2 [(0, shcrVMStateToFVal ctx.vs), (2, .bool canPause),
          (5, preKeyBundleToFVal ctx.bundle), (8, .bytes ctx.bundle.spkB), (9, .bytes ctx.bundle.spkSig),
          (11, .bytes ctx.bundle.pqspkB), (12, .bytes ctx.bundle.pqspkSig), (14, .nat 1),
          (17, sessionIdToFVal sid), (19, prinEntryToFVal uIdx uEntry), (20, .bytes sigPk)] →
        EvalOk oracleSem p (f' + 1)
          (.seq (.call 15 (cryptoBaseId + idCheckBundleSigs) [20, 8, 9, 11, 12])
            (.ifTrue 15 (hInitPostSigsStmt sIdxEff) (mkContNone 0 0 22 23))) e2
          (do let sigOk ← checkBundleSigsSpec emitPrim sigPk ctx.bundle.spkB ctx.bundle.spkSig ctx.bundle.pqspkB ctx.bundle.pqspkSig
              if !sigOk then pure (.inl (.noneResp, ctx.vs.hst))
              else hInitPostSigsComp emitPrim sIdxEff ctx.vs canPause sid ctx.bundle uIdx uEntry)
          (fun res e' c => HInitPost ctx 10 8 120 740 8 27 120 27 734 res e' (cP + c)) := by
      intro e2 cP hqP hsP hbP hhP hA2
      refine EvalOk.conseq (post := HInitPost ctx 10 8 120 732 8 27 120 27 726) ?_ rfl
        (fun _ _ _ h => h.add_const hqP hsP hbP hhP (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
      refine evalOk_seq_call_regs (args := [20, 8, 9, 11, 12])
        (comp2 := fun sigOk => if !sigOk then pure (.inl (.noneResp, ctx.vs.hst))
          else hInitPostSigsComp emitPrim sIdxEff ctx.vs canPause sid ctx.bundle uIdx uEntry)
        (retOf := FVal.bool) (crypto_get_checkBundleSigs hInst) rfl hA2 rfl
        (eval_checkBundleSigs_ok hO hC hInst hFuelSig sigPk ctx.bundle.spkB ctx.bundle.spkSig
          ctx.bundle.pqspkB ctx.bundle.pqspkSig) (fun _ _ _ h => h.1) ?_
      intro sigOk _ cSig ⟨_, hqSig, hcSig⟩ e3 hA3
      refine EvalOk.conseq (post := HInitPost ctx 10 6 120 715 8 25 120 25 715) ?_ rfl fun res e' c3 ⟨t', h0', hSt', hPF', hq3, hc3⟩ => ?_
      · cases sigOk with
        | false =>
          refine evalOk_ifTrue_false_regs hA3 rfl rfl ?_
          exact (eval_mkContNone_at ctx hSt hA3).conseq rfl
            fun _ _ _ h => h.add_const rfl (Nat.le_refl 1) rfl (Nat.le_refl 0) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        | true =>
          refine evalOk_ifTrue_true_regs hA3 rfl rfl ?_
          exact (eval_hInitPostSigs hO hC hAvl hInst hER hFP hSP hFPa hFI ctx hFuel sIdxEff hSt
            canPause sid hSidKind hSidFresh uIdx uEntry hUIn e3
            (mkReg hA3 0 rfl <| mkReg hA3 2 rfl <| mkReg hA3 5 rfl <| mkReg hA3 11 rfl <|
              mkReg hA3 14 rfl <| mkReg hA3 17 rfl <| mkReg hA3 19 rfl <| .nil)).conseq rfl
            fun _ _ _ h => h.add_const rfl (Nat.le_refl 1) rfl (Nat.le_refl 0) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      · refine ⟨t', h0', hSt', hPF',
          by simp only [fcost_add_q, Nat.zero_add]; exact nadd_le [ctx.mOn] hqSig hq3 (ea := 2) (eb := 10 * nv 0 + 6) (rhs := 10 * nv 0 + 8),
          fun {maxB} hSh hInv hBun => ?_⟩
        have hSigLen : sigPk.length ≤ maxB := by
          cases hPe : peer? with
          | none => simpa [sigPk, hPe] using hBun.1
          | some pr => simpa [sigPk, hPe] using (hInv.prinBytes pr (hPMem pr hPe)).2
        obtain ⟨hsSig, hbSig, hhSig⟩ := hcSig hInv.maxBGe hSigLen hBun.2.1 hBun.2.2.1 hBun.2.2.2.2.1 hBun.2.2.2.2.2
        obtain ⟨hInv', hs3, hb3, hh3⟩ := hc3 hSh hInv hBun
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
        exact ⟨hInv',
          nle_trans [ctx.mOn, primUnitStep cS maxB, ctx.vs.roTree.height]
            (Nat.add_le_add (Nat.add_le_add_left hsSig 7) hs3)
            (e1 := (7 + 2 * nv 1) + ((10 * nv 0 + 6) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 715))
            (e2 := (10 * nv 0 + 8) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 732),
          nadd_le [ctx.mOn, primUnitBulk cB maxB, ctx.vs.roTree.height, maxB] hbSig hb3
            (ea := 2 * nv 1 + 2 * nv 3) (eb := (10 * nv 0 + 6) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120)
            (rhs := (10 * nv 0 + 8) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 27) * nv 3 + 120),
          nadd_le [ctx.mOn, primUnitHeap cH maxB, ctx.vs.roTree.height, maxB] hhSig hh3
            (ea := 2 * nv 1 + 2 * nv 3) (eb := (10 * nv 0 + 6) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 715)
            (rhs := (10 * nv 0 + 8) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 27 * nv 3 + 726)⟩
    rcases peer? with _ | ⟨k, pe⟩ <;> (
      refine evalOk_peel_regs (n := 3) hA1 rfl ?_; intro e2 hA2
      exact hAfterPeer e2 _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
        (mkReg hA2 0 rfl <| mkReg hA2 2 rfl <| mkReg hA2 5 rfl <| mkReg hA2 8 rfl <| mkReg hA2 9 rfl <|
          mkReg hA2 11 rfl <| mkReg hA2 12 rfl <| mkReg hA2 14 rfl <| mkReg hA2 17 rfl <|
          mkReg hA2 19 rfl <| mkReg hA2 20 rfl <| .nil))
  · refine ⟨t', h0', hSt', hPF',
      by simp only [fcost_add_q, Nat.zero_add]
         exact nadd_le [ctx.mOn] (Nat.le_trans hqFP (Nat.mul_le_mul_left 2 hSt.prinLen)) hq2
           (ea := 2 * nv 0) (eb := 10 * nv 0 + 8) (rhs := 12 * nv 0 + 8),
      fun {maxB} hSh hInv hBun => ?_⟩
    obtain ⟨hsFP, hbFP, hhFP⟩ := hcFP hSh hInv.maxBGe hBun.1 (fun x hx => (hInv.prinBytes x hx).2)
    obtain ⟨hInv', hs2, hb2, hh2⟩ := hc2 hSh hInv hBun
    have hsFP' : cFP.steps ≤ ctx.mOn * (2 * primUnitStep cS maxB + 20) + 12 :=
      Nat.le_trans hsFP (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prinLen) 12)
    have hbFP' : cFP.bulk ≤ ctx.mOn * (2 * primUnitBulk cB maxB + maxB) :=
      Nat.le_trans hbFP (Nat.mul_le_mul_right _ hSt.prinLen)
    have hhFP' : cFP.heap ≤ ctx.mOn * (2 * primUnitHeap cH maxB + 20) + 12 :=
      Nat.le_trans hhFP (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prinLen) 12)
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
    exact ⟨hInv',
      nle_trans [ctx.mOn, primUnitStep cS maxB, ctx.vs.roTree.height]
        (Nat.add_le_add (Nat.add_le_add_left hsFP' 4) hs2)
        (e1 := (4 + (nv 0 * (2 * nv 1 + 20) + 12)) + ((10 * nv 0 + 8) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 740))
        (e2 := (12 * nv 0 + 8) * nv 1 + 200 * (nv 2 + 1) + 140 * nv 0 + 760),
      nadd_le [ctx.mOn, primUnitBulk cB maxB, ctx.vs.roTree.height, maxB] hbFP' hb2
        (ea := nv 0 * (2 * nv 1 + nv 3)) (eb := (10 * nv 0 + 8) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 27) * nv 3 + 120)
        (rhs := (12 * nv 0 + 8) * nv 1 + (4 * (nv 2 + 1) + 9 * nv 0 + 27) * nv 3 + 120),
      nadd_le [ctx.mOn, primUnitHeap cH maxB, ctx.vs.roTree.height, maxB] hhFP' hh2
        (ea := nv 0 * (2 * nv 1 + 20) + 12) (eb := (10 * nv 0 + 8) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 27 * nv 3 + 734)
        (rhs := (12 * nv 0 + 8) * nv 1 + 140 * (nv 2 + 1) + 140 * nv 0 + 27 * nv 3 + 750)⟩

theorem eval_handleInitiateFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p)
    (hSid : p[idSidEq]? = some sidEqFn) (hFPB : p[idFindPrinById]? = some findPrinByIdFn)
    (hHas : p[idHasBytes]? = some hasBytesFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hGS : p[idIsGameSpk]? = some isGameSpkFn) (hGO : p[idIsGameOpk]? = some isGameOpkFn)
    (hAR : p[idIsAdvReg]? = some isAdvRegFn) (hKB : p[idKoskBundleOk]? = some koskBundleOkFn)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn)
    (hFPa : p[idFindPartner]? = some findPartnerFn)
    (hFS : p[idFindSessBySid]? = some findSessBySidFn)
    (hER : p[idEvalRo]? = some evalRoFn) (hFI : p[idFinishInitiate]? = some finishInitiateFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 9 ≤ fuel)
    (sIdxEff : Nat) (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (isOpk canPause : Bool) (sid : SessionId S) (u : Fin S.N_id) (iVal : Nat)
    (hSidKind : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hSidVal : sessionIdToFVal sid = .tagged (if isOpk then 0 else 1) (.tuple [.nat u.val, .nat iVal]))
    (bundle : PreKeyBundleInput) :
    EvalOk oracleSem p fuel (handleInitiateFn sIdxEff).body
      (mkCalleeEnv [shcrVMStateToFVal vs, .bool isOpk, .bool canPause,
        .nat u.val, .nat iVal, preKeyBundleToFVal bundle])
      (handleInitiateSpec emitPrim sIdxEff vs isOpk canPause sid u bundle)
      (fun res e' c =>
        ∃ t' : AvlTree,
          let out := shcrContApply vs t' res
          let vs' := match out with | .inl (v, _) => v | .inr (v, _) => v
          e' 0 = shcrContToFVal out ∧
          ShcrVMStructInv S (mOn + 1) mOff vs' ∧
          (vs.paused? = none → PausedFresh vs') ∧
          c.q ≤ 18 * mOn + 11 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
            bundleBytesLe maxB bundle →
            ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
            c.steps ≤ (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 300 * mOn + 1100 ∧
            c.bulk ≤ (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 120 ∧
            c.heap ≤ (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 300 * mOn + 30 * maxB + 1100)) := by
  let ctx : HInitCtx emitPrim cS cB cH S := ⟨mOn, mOff, vs, bundle⟩
  refine EvalOk.conseq (post := HInitPost ctx 18 11 300 1100 15 30 300 30 1100) ?_ rfl
    (fun _ _ _ h => h.toPublic)
  let flag : Bool := if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome
  have hAfterFlag : ∀ (e1 : FEnv) (c1 : FCost), c1.q = 0 → c1.steps ≤ 22 → c1.bulk = 0 → c1.heap ≤ 24 →
      EnvAgrees e1 [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .bool canPause),
        (3, .nat u.val), (4, .nat iVal), (5, preKeyBundleToFVal bundle), (6, .bytes bundle.ikB),
        (8, .bytes bundle.spkB), (9, .bytes bundle.spkSig), (11, .bytes bundle.pqspkB),
        (12, .bytes bundle.pqspkSig), (14, .nat 1), (16, .bool flag)] →
      EvalOk oracleSem p fuel
        (.ifTrue 16 (seqList [
          .mkTuple 17 [3, 4], .ifTrue 1 (.mkTag 17 0 17) (.mkTag 17 1 17),
          .getField 18 0 4, .call 18 idFindSessBySid [18, 17], .getTag 13 18, .natOp 15 .eq 13 14,
          .ifTrue 15 (mkContNone 0 0 22 23) (hInitPostFindSStmt sIdxEff)])
          (mkContNone 0 0 22 23))
        e1 (handleInitiateSpec emitPrim sIdxEff vs isOpk canPause sid u bundle)
        (fun res e' c => HInitPost ctx 18 11 300 1100 15 30 300 30 1100 res e' (c1 + c)) := by
    intro e1 c1 hq1 hs1 hb1 hh1 hA1
    refine EvalOk.conseq (post := HInitPost ctx 18 11 300 1078 15 30 300 30 1076) ?_ rfl
      (fun _ _ _ h => h.add_const hq1 hs1 hb1 hh1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
    dsimp only [handleInitiateSpec]
    cases hFl : flag with
    | false =>
      change EvalOk oracleSem p fuel _ e1 (if flag then _ else pure (Sum.inl (KeyIndResponse.noneResp, vs.hst))) _
      simp only [hFl, Bool.false_eq_true, ite_false]
      refine evalOk_ifTrue_false_regs hA1 rfl hFl ?_
      exact (eval_mkContNone_at ctx hSt hA1).conseq rfl
        fun _ _ _ h => h.add_const rfl (Nat.le_refl 1) rfl (Nat.le_refl 0) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    | true =>
      change EvalOk oracleSem p fuel _ e1 (if flag then _ else _) _
      simp only [hFl, ite_true]
      refine evalOk_ifTrue_true_regs hA1 rfl hFl ?_
      have hAfterSid : ∀ (e2 : FEnv) (c2 : FCost), c2.q = 0 → c2.steps ≤ 8 → c2.bulk = 0 → c2.heap ≤ 10 →
          EnvAgrees e2 [(0, shcrVMStateToFVal vs), (2, .bool canPause), (3, .nat u.val),
            (5, preKeyBundleToFVal bundle), (6, .bytes bundle.ikB), (8, .bytes bundle.spkB),
            (9, .bytes bundle.spkSig), (11, .bytes bundle.pqspkB), (12, .bytes bundle.pqspkSig),
            (14, .nat 1), (17, sessionIdToFVal sid), (18, .list (vs.hst.base.sessions.map initSessToFVal))] →
          EvalOk oracleSem p fuel
            (.seq (.call 18 idFindSessBySid [18, 17]) (seqList [
              .getTag 13 18, .natOp 15 .eq 13 14,
              .ifTrue 15 (mkContNone 0 0 22 23) (hInitPostFindSStmt sIdxEff)]))
            e2 (if (vs.hst.base.sessions.find? fun s => s.sid == sid).isSome then pure (.inl (.noneResp, vs.hst))
              else match vs.hst.base.principals.find? fun p => p.1 == u.val with
              | none => pure (.inl (.noneResp, vs.hst))
              | some (uIdx, uEntry) => do
                let koskOk ← koskBundleOkSpec emitPrim vs.hst.base.principals
                  vs.hst.base.spkBundles vs.hst.base.opkEntries vs.hst.base.advKeys bundle
                if !koskOk then pure (.inl (.noneResp, vs.hst))
                else hInitPostKoskComp emitPrim sIdxEff vs canPause sid bundle uIdx uEntry)
            (fun res e' c => HInitPost ctx 18 11 300 1078 15 30 300 30 1076 res e' ({ steps := 1 } + (c2 + c))) := by
        intro e2 c2 hq2 hs2 hb2 hh2 hA2
        refine EvalOk.conseq (post := HInitPost ctx 18 11 300 1069 15 30 300 30 1066) ?_ rfl
          (fun _ _ _ h => (h.add_const (sC2 := 1077) (hC2 := 1076) hq2 hs2 hb2 hh2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).add_const
            rfl (Nat.le_refl 1) rfl (Nat.le_refl 0) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
        rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
        have hFuelFS : vs.hst.base.sessions.length + 1 ≤ f' :=
          Nat.le_trans (Nat.add_le_add hSt.sessLen (Nat.le_of_ble_eq_true rfl))
            (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 8) hf')
        obtain ⟨eS0, cS0, hFS0, hFS0v, hsS0, hbS0, hqS0, hhS0⟩ :=
          eval_findInitSessFn (oracleSem := oracleSem) hSid vs.hst.base.sessions sid (fuel := f') hFuelFS
        refine evalOk_seq_call_pure_regs (args := [18, 17]) hFS rfl hA2 rfl hFS0 hFS0v ?_; intro _ hA3
        refine EvalOk.conseq (post := HInitPost ctx 18 11 260 1053 15 30 268 30 1052) ?_ rfl
          (fun _ _ _ h => h.add_lin (by simp only [fcost_add_q, hqS0]) (by simp only [fcost_add_bulk, hbS0])
            (by simp only [fcost_add_steps, List.length_cons, List.length_nil]
                exact nle_trans [mOn] (Nat.add_le_add_left (Nat.le_trans hsS0 (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hSt.sessLen) 10)) 4)
                  (e1 := 4 + (40 * nv 0 + 10)) (e2 := 40 * nv 0 + 16))
            (by simp only [fcost_add_heap, Nat.zero_add]
                exact Nat.le_trans hhS0 (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hSt.sessLen) 12))
            (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
        cases hFindS : (vs.hst.base.sessions.find? fun s => s.sid == sid) with
        | some s =>
          have hA3' := hA3.rebind 18 (optToFVal initSessToFVal (some s)) (by rw [hA3.get 18 rfl, hFindS])
          refine evalOk_peel_regs (n := 2) hA3' rfl ?_; intro _ hA4
          refine evalOk_ifTrue_true_regs hA4 rfl rfl ?_
          exact (eval_mkContNone_at ctx hSt hA4).conseq rfl
            fun _ _ _ h => (h.add_const (sC2 := 11) (hC2 := 15) rfl (Nat.le_refl 1) rfl (Nat.le_refl 0) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).add_const
              (dS := 4) (dH := 6) rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        | none =>
          have hSidFresh : ∀ s ∈ vs.hst.base.sessions, s.sid ≠ sid := fun s hs hEq => by
            have := List.find?_eq_none.mp hFindS s hs; simp [hEq] at this
          have hA3' := hA3.rebind 18 (optToFVal (initSessToFVal (S := S)) none) (by rw [hA3.get 18 rfl, hFindS])
          refine evalOk_peel_regs (n := 2) hA3' rfl ?_; intro _ hA4
          refine evalOk_ifTrue_false_regs hA4 rfl rfl ?_
          dsimp only [hInitPostFindSStmt, seqList]
          refine evalOk_peel_regs (n := 1) hA4 rfl ?_; intro _ hA5
          have hFuelFPB : vs.hst.base.principals.length ≤ f' :=
            Nat.le_trans hSt.prinLen (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hf'))
          obtain ⟨eP0, cP0, hFP0, hFP0v, hsP0, hbP0, hqP0, hhP0⟩ :=
            eval_findPrinByIdFn (oracleSem := oracleSem) vs.hst.base.principals u.val (fuel := f') hFuelFPB
          refine evalOk_seq_call_pure_regs (args := [18, 3]) hFPB rfl hA5 rfl hFP0 hFP0v ?_; intro _ hA6
          refine EvalOk.conseq (post := HInitPost ctx 18 11 250 1030 15 30 256 30 1030) ?_ rfl
            (fun _ _ _ h => ((h.add_lin (sM2 := 260) (sC2 := 1046) (hM2 := 268) (hC2 := 1044)
              (by simp only [fcost_add_q, hqP0]) (by simp only [fcost_add_bulk, hbP0])
              (by simp only [fcost_add_steps, List.length_cons, List.length_nil]
                  exact nle_trans [mOn] (Nat.add_le_add_left (Nat.le_trans hsP0 (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10)) 4)
                    (e1 := 4 + (10 * nv 0 + 10)) (e2 := 10 * nv 0 + 16))
              (by simp only [fcost_add_heap, Nat.zero_add]
                  exact Nat.le_trans hhP0 (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12))
              (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).add_const
              (sC2 := 1048) (hC2 := 1046) (dS := 2) (dH := 2) rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).add_const
              (sC2 := 1049) (hC2 := 1046) rfl (Nat.le_refl 1) rfl (Nat.le_refl 0) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) |> fun h' =>
              h'.add_const (dS := 4) (dH := 6) rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
          cases hFindP : (vs.hst.base.principals.find? fun p => p.1 == u.val) with
          | none =>
            have hA6' := hA6.rebind 19 (optToFVal (fun x : Nat × PrincipalEntry => prinEntryToFVal x.1 x.2) none) (by rw [hA6.get 19 rfl, hFindP])
            refine evalOk_peel_regs (n := 2) hA6' rfl ?_; intro _ hA7
            refine evalOk_ifTrue_false_regs hA7 rfl rfl ?_
            exact (eval_mkContNone_at ctx hSt hA7).conseq rfl
              fun _ _ _ h => (h.add_const (sC2 := 11) (hC2 := 15) rfl (Nat.le_refl 1) rfl (Nat.le_refl 0) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).add_const
                (dS := 4) (dH := 6) rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
          | some pair =>
            rcases pair with ⟨uIdx, uEntry⟩
            have hUIn : (uIdx, uEntry) ∈ vs.hst.base.principals := List.mem_of_find?_eq_some hFindP
            have hA6' := hA6.rebind 19 (optToFVal (fun x => prinEntryToFVal x.1 x.2) (some (uIdx, uEntry))) (by rw [hA6.get 19 rfl, hFindP])
            refine evalOk_peel_regs (n := 2) hA6' rfl ?_; intro _ hA7
            refine evalOk_ifTrue_true_regs hA7 rfl rfl ?_
            dsimp only [hInitPostFindPStmt, seqList]
            refine evalOk_peel_regs (n := 4) hA7 rfl ?_; intro _ hA8
            have hFuelK : max (max vs.hst.base.principals.length
                (max vs.hst.base.spkBundles.length vs.hst.base.opkEntries.length))
                vs.hst.base.advKeys.length + 3 ≤ f' := by
              have hMax : max (max vs.hst.base.principals.length
                  (max vs.hst.base.spkBundles.length vs.hst.base.opkEntries.length))
                  vs.hst.base.advKeys.length ≤ mOn :=
                Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hSt.prinLen, Nat.max_le.mpr ⟨hSt.spkLen, hSt.opkLen⟩⟩, hSt.advLen⟩
              exact Nat.le_trans (Nat.add_le_add hMax (Nat.le_of_ble_eq_true rfl))
                (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 8) hf')
            have hSum : vs.hst.base.principals.length + vs.hst.base.spkBundles.length + vs.hst.base.opkEntries.length ≤ 3 * mOn :=
              nle_trans [mOn] (Nat.add_le_add (Nat.add_le_add hSt.prinLen hSt.spkLen) hSt.opkLen)
                (e1 := nv 0 + nv 0 + nv 0) (e2 := 3 * nv 0)
            refine evalOk_seq_call_regs (args := [18, 20, 21, 22, 5])
              (comp2 := fun koskOk => if !koskOk then pure (.inl (.noneResp, vs.hst))
                else hInitPostKoskComp emitPrim sIdxEff vs canPause sid bundle uIdx uEntry)
              (retOf := FVal.bool) hKB rfl hA8 rfl
              (eval_koskBundleOkFn hO hC hInst hHas hFP hGS hGO hAR
                vs.hst.base.principals vs.hst.base.spkBundles vs.hst.base.opkEntries
                vs.hst.base.advKeys bundle (fuel := f') hFuelK)
              (fun _ _ _ h => h.1) ?_
            intro koskOk _ cK ⟨_, hqK, hcK⟩ e9 hA9
            refine EvalOk.conseq (post := HInitPost ctx 12 8 140 765 9 27 140 27 755) ?_ rfl fun res e' c9 ⟨t', h0', hSt', hPF', hq9, hc9⟩ => ?_
            · cases koskOk with
              | false =>
                refine evalOk_ifTrue_false_regs hA9 rfl rfl ?_
                exact (eval_mkContNone_at ctx hSt hA9).conseq rfl
                  fun _ _ _ h => h.add_const rfl (Nat.le_refl 1) rfl (Nat.le_refl 0) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
              | true =>
                refine evalOk_ifTrue_true_regs hA9 rfl rfl ?_
                exact (eval_hInitPostKosk hO hC hAvl hInst hER hFP hSP hFPa hFI ctx hFuel sIdxEff hSt
                  canPause sid hSidKind hSidFresh uIdx uEntry hUIn e9
                  (mkReg hA9 0 rfl <| mkReg hA9 2 rfl <| mkReg hA9 5 rfl <| mkReg hA9 6 rfl <|
                    mkReg hA9 8 rfl <| mkReg hA9 9 rfl <| mkReg hA9 11 rfl <| mkReg hA9 12 rfl <|
                    mkReg hA9 14 rfl <| mkReg hA9 17 rfl <| mkReg hA9 18 rfl <| mkReg hA9 19 rfl <| .nil)).conseq rfl
                  fun _ _ _ h => h.add_const rfl (Nat.le_refl 1) rfl (Nat.le_refl 0) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
            · refine ⟨t', h0', hSt', hPF',
                by simp only [fcost_add_q, Nat.zero_add]
                   exact nadd_le [mOn] (Nat.le_trans hqK (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hSum) 3)) hq9
                     (ea := 2 * (3 * nv 0) + 3) (eb := 12 * nv 0 + 8) (rhs := 18 * nv 0 + 11),
                fun {maxB} hSh hInv hBun => ?_⟩
              obtain ⟨hsK, hbK, hhK⟩ := hcK hSh hInv.maxBGe hBun
                (fun x hx => (hInv.prinBytes x hx).2) (fun x hx => (hInv.spkBytes x hx).2.1) (fun x hx => (hInv.opkBytes x hx).2)
              obtain ⟨hInv', hs9, hb9, hh9⟩ := hc9 hSh hInv hBun
              have hsK' : cK.steps ≤ 3 * mOn * (2 * primUnitStep cS maxB + 20) + 3 * primUnitStep cS maxB + 30 * mOn + 160 :=
                Nat.le_trans hsK (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSum) _) (Nat.mul_le_mul_left 30 hSt.advLen)) 160)
              have hbK' : cK.bulk ≤ 3 * mOn * (2 * primUnitBulk cB maxB + maxB) + 3 * primUnitBulk cB maxB + 3 * mOn * maxB :=
                Nat.le_trans hbK (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSum) _) (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 3 hSt.advLen)))
              have hhK' : cK.heap ≤ 3 * mOn * (2 * primUnitHeap cH maxB + 20) + 3 * primUnitHeap cH maxB + 36 * mOn + 160 :=
                Nat.le_trans hhK (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSum) _) (Nat.mul_le_mul_left 36 hSt.advLen)) 160)
              simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
              exact ⟨hInv',
                nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height]
                  (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hsK' 7) hs9) 4) 1) 2)
                  (e1 := 2 + (1 + (4 + ((7 + (3 * nv 0 * (2 * nv 1 + 20) + 3 * nv 1 + 30 * nv 0 + 160)) + ((12 * nv 0 + 8) * nv 1 + 200 * (nv 2 + 1) + 140 * nv 0 + 765)))))
                  (e2 := (18 * nv 0 + 11) * nv 1 + 200 * (nv 2 + 1) + 250 * nv 0 + 1030),
                nadd_le [mOn, primUnitBulk cB maxB, vs.roTree.height, maxB] hbK' hb9
                  (ea := 3 * nv 0 * (2 * nv 1 + nv 3) + 3 * nv 1 + 3 * nv 0 * nv 3)
                  (eb := (12 * nv 0 + 8) * nv 1 + (4 * (nv 2 + 1) + 9 * nv 0 + 27) * nv 3 + 120)
                  (rhs := (18 * nv 0 + 11) * nv 1 + (4 * (nv 2 + 1) + 15 * nv 0 + 30) * nv 3 + 120),
                nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height, maxB]
                  (Nat.add_le_add_left (Nat.add_le_add hhK' hh9) 4)
                  (e1 := 4 + ((3 * nv 0 * (2 * nv 1 + 20) + 3 * nv 1 + 36 * nv 0 + 160) + ((12 * nv 0 + 8) * nv 1 + 140 * (nv 2 + 1) + 140 * nv 0 + 27 * nv 3 + 755)))
                  (e2 := (18 * nv 0 + 11) * nv 1 + 140 * (nv 2 + 1) + 256 * nv 0 + 30 * nv 3 + 1030)⟩
      cases isOpk <;> (
        refine evalOk_peel_regs (n := 3) hA1 rfl ?_; intro e2 hA2
        have hA2' := hA2.rebind 17 (sessionIdToFVal sid) (by rw [hA2.get 17 rfl, hSidVal]; rfl)
        exact hAfterSid e2 _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
          (mkReg hA2' 0 rfl <| mkReg hA2' 2 rfl <| mkReg hA2' 3 rfl <| mkReg hA2' 5 rfl <|
            mkReg hA2' 6 rfl <| mkReg hA2' 8 rfl <| mkReg hA2' 9 rfl <| mkReg hA2' 11 rfl <|
            mkReg hA2' 12 rfl <| mkReg hA2' 14 rfl <| mkReg hA2' 17 rfl <| mkReg hA2' 18 rfl <| .nil))
  cases bundle with
  | mk ikB spkId spkB spkSig opkB? pqspkId pqspkB pqspkSig =>
    cases isOpk <;> cases opkB? <;> (
      refine evalOk_peel_regs (n := 16) (s := (handleInitiateFn sIdxEff).body) (envAgrees_mkCalleeEnv _) rfl ?_; intro e1 hA1
      exact hAfterFlag e1 _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
        (mkReg hA1 0 rfl <| mkReg hA1 1 rfl <| mkReg hA1 2 rfl <| mkReg hA1 3 rfl <| mkReg hA1 4 rfl <|
          mkReg hA1 5 rfl <| mkReg hA1 6 rfl <| mkReg hA1 8 rfl <| mkReg hA1 9 rfl <| mkReg hA1 11 rfl <|
          mkReg hA1 12 rfl <| mkReg hA1 14 rfl <| mkReg hA1 16 rfl <| .nil))

end EvalHandleInit

/-! ## 3. `simulateQ (primBaseImpl P)` Coupling (Stage 1 & Stage 2) -/

private theorem effSIdx_beq_eq {sIdx sendCount mOn : Nat} {b : QueryBudget}
    (hSend : sendCount ≤ mOn) (hM : mOn ≤ b.q_total) :
    (sendCount == effSIdx sIdx b) = (sendCount == sIdx) := by
  dsimp only [effSIdx]
  by_cases h : sIdx ≤ b.q_total + 1
  · rw [Nat.min_eq_left h]
  · have hLt : b.q_total + 1 < sIdx := Nat.lt_of_not_le h
    have h1 : sendCount < b.q_total + 1 := Nat.lt_succ_of_le (Nat.le_trans hSend hM)
    rw [Nat.min_eq_right (Nat.le_of_lt hLt),
        beq_false_of_ne (Nat.ne_of_lt h1),
        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_trans h1 hLt))]

private theorem simulateQ_checkBundleSigs_eq {S : Setup} (P : Primitives)
    (ps : List (Nat × PrincipalEntry)) (bundle : PreKeyBundleInput)
    (hLen : ps.length ≤ S.N_dh)
    (hOne : ∀ p ∈ ps, p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk) :
    simulateQ (primBaseImpl P) (do
      let peer? ← findHonestPrinSpec primQueryOp ps bundle.ikB
      let sigPk := match peer? with | some (_, pe) => pe.ikAPk | none => bundle.ikB
      checkBundleSigsSpec primQueryOp sigPk bundle.spkB bundle.spkSig bundle.pqspkB bundle.pqspkSig) =
    simulateQ (primBaseImpl P) (checkBundleSigsPrim S ps bundle) := by
  have hPeer : simulateQ (primBaseImpl P) (findHonestPrincipalPrim S ps bundle.ikB) =
      pure (ps.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) := by
    rw [← simulateQ_findHonestPrincipalPrim P S ps bundle.ikB hLen, simulateQ_findHonestPrinSpec]
  simp only [checkBundleSigsPrim, resolveSigPkPrim, simulateQ_bind, simulateQ_pure,
    simulateQ_findHonestPrinSpec, simulateQ_checkBundleSigsSpec, simulateQ_primQ_sigVerify,
    hPeer, pure_bind]
  cases hF : ps.find? (fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) with
  | none => rfl
  | some pr => simp only [(hOne pr (List.mem_of_find?_eq_some hF)).2, simulateQ_pure, pure_bind]

private theorem list_find?_isSome_eq_any {α : Type} (p : α → Bool) (xs : List α) :
    (xs.find? p).isSome = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.find?_cons, List.any_cons]; cases p x <;> simp [ih]

private theorem evalDistEq_runInitiate_postSigs {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (do
        let ekASk ← sampleBytes (W := primSpec) 32
        let kemCoins ← sampleBytes (W := primSpec) 32
        match ← primQueryOp (.kemEncaps bundle.pqspkB kemCoins) with
        | none => pure ((Sum.inl (KeyIndResponse.noneResp, { vs.hst with sendCount := vs.hst.sendCount + 1 })) : ShcrContOut S)
        | some (ss, kemCt) => Sum.inl <$> finishInitiateSpec primQueryOp vs sid bundle uEntry ekASk ss kemCt))
      (Sum.map (Prod.map id stripProvHst) id <$> simulateQ (primBaseImpl P) (Sum.inl <$> (do
        let ekASk ← embedUnif sampleScalar32
        let kemCoins ← embedUnif sampleCoins32
        match ← primQ (.kemEncaps bundle.pqspkB kemCoins) with
        | none => pure ((KeyIndResponse.noneResp, { hst with sendCount := hst.sendCount + 1 }) : KeyIndResponse × KeyIndShCrState S)
        | some (ss, kemCt) =>
          let out ← finishKeyIndBasePrim S sid bundle uEntry ekASk ss kemCt hst.base
          pure (applyShCrFinish sid bundle.pqspkB ss kemCt hst out)))) := by
  simp only [simulateQ_bind, simulateQ_map, simulateQ_primBaseImpl_embedUnif, map_bind]
  refine EvalDistEq.bind (evalDistEq_simulateQ_sampleBytes_32 P) (fun ekASk => ?_)
  refine EvalDistEq.bind (evalDistEq_simulateQ_sampleBytes_32 P) (fun kemCoins => ?_)
  simp only [simulateQ_primQueryOp_kemEncaps, simulateQ_primQ_kemEncaps, pure_bind]
  cases P.kemEncaps bundle.pqspkB kemCoins with
  | none => simp only [hEq, Sum.map, stripProvHst]; rfl
  | some pair =>
    rcases pair with ⟨ss, kemCt⟩
    let inl : KeyIndResponse × KeyIndShCrState S → ShcrContOut S := Sum.inl
    have hF := EvalDistEq.map (f := inl)
      (evalDistEq_finishInitiateSpec P vs hSt hst hEq sid bundle uEntry ekASk ss kemCt)
    have hEqL : inl <$> simulateQ (primBaseImpl P) (finishInitiateSpec primQueryOp vs sid bundle uEntry ekASk ss kemCt) =
        simulateQ (primBaseImpl P) (inl <$> finishInitiateSpec primQueryOp vs sid bundle uEntry ekASk ss kemCt) := by
      rw [simulateQ_map]
    have hEqR : inl <$> (Prod.map id stripProvHst <$> simulateQ (primBaseImpl P) (do
        let out ← finishKeyIndBasePrim S sid bundle uEntry ekASk ss kemCt hst.base
        pure (applyShCrFinish sid bundle.pqspkB ss kemCt hst out))) =
        Sum.map (Prod.map id stripProvHst) id <$> (inl <$> simulateQ (primBaseImpl P) (do
          let out ← finishKeyIndBasePrim S sid bundle uEntry ekASk ss kemCt hst.base
          pure (applyShCrFinish sid bundle.pqspkB ss kemCt hst out))) := by
      rw [← LawfulFunctor.comp_map, ← LawfulFunctor.comp_map]; rfl
    rw [hEqL, hEqR] at hF
    simpa only [simulateQ_bind, simulateQ_pure, map_bind, map_pure] using hF

private theorem evalDistEq_handleInitiateSpec_core {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (sIdxEff sIdx : Nat) (canPause isOpk : Bool)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (hClamp : canPause = true → (hst.sendCount == sIdxEff) = (hst.sendCount == sIdx))
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (hOk : (if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome) = true) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleInitiateSpec primQueryOp sIdxEff vs isOpk canPause sid u bundle))
      (Sum.map (Prod.map id stripProvHst) id <$> simulateQ (primBaseImpl P)
        (((if canPause then
            (preCheckKeyIndPrim S sid u bundle hst.base >>= fun x => match x with
            | none => pure none
            | some uEntry =>
              checkBundleSigsPrim S hst.base.principals bundle >>= fun sOk =>
              if !sOk then pure none
              else if hst.sendCount == sIdx then pure (some (sid, bundle, (u.val, uEntry)))
              else pure none)
          else pure none) : OracleComp PrimBaseSpec (Option (SessionId S × PreKeyBundleInput × Nat × PrincipalEntry))) >>=
          fun p? => match p? with
          | some q => pure (.inr q)
          | none => Sum.inl <$> runKeyIndShCrInitiatePrim S sid u bundle hst)) := by
  have hPrinEq : vs.hst.base.principals = hst.base.principals := by rw [hEq]; rfl
  have hSpkEq : vs.hst.base.spkBundles = hst.base.spkBundles := by rw [hEq]; rfl
  have hOpkEq : vs.hst.base.opkEntries = hst.base.opkEntries := by rw [hEq]; rfl
  have hAdvEq : vs.hst.base.advKeys = hst.base.advKeys := by rw [hEq]; rfl
  have hSendEq : vs.hst.sendCount = hst.sendCount := by rw [hEq]; rfl
  have hSessAny : (vs.hst.base.sessions.find? fun s => s.sid == sid).isSome =
      hst.base.sessions.any fun s => s.sid == sid := by
    rw [list_find?_isSome_eq_any, hEq]; simp [stripProvHst, List.any_map]; rfl
  have hPLen : hst.base.principals.length ≤ S.N_dh := by rw [← hPrinEq]; exact hSt.prin_len_le_N_dh
  have hSLen : hst.base.spkBundles.length ≤ S.N_dh := by rw [← hSpkEq]; exact hSt.spk_len_le_N_dh
  have hOLen : hst.base.opkEntries.length ≤ S.N_dh := by rw [← hOpkEq]; exact hSt.opk_len_le_N_dh
  have hOne : ∀ p ∈ hst.base.principals, p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk := by
    rw [← hPrinEq]; exact hSt.oneKey
  have hSig := simulateQ_checkBundleSigs_eq P hst.base.principals bundle hPLen hOne
  have hSigDet : ∃ sigOk : Bool, simulateQ (primBaseImpl P) (checkBundleSigsPrim S hst.base.principals bundle) = pure sigOk := by
    rw [← hSig]; simp only [simulateQ_bind, simulateQ_findHonestPrinSpec, simulateQ_checkBundleSigsSpec, pure_bind]
    exact ⟨_, rfl⟩
  rcases hSigDet with ⟨sigOk, hSigVal⟩
  have hK := simulateQ_koskBundleOkSpec P S hst.base.principals hst.base.spkBundles
    hst.base.opkEntries hst.base.advKeys bundle hPLen hSLen hOLen
  have hKoskDet : ∃ kOk : Bool, simulateQ (primBaseImpl P)
      (koskBundleOkPrim S hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle) = pure kOk := by
    have hAR : ∀ pk : Bytes, simulateQ (primBaseImpl P) (ShcrKoskHelpers.isAdvRegSpec primQueryOp hst.base.advKeys pk) =
        pure (decide (P.pow8 pk ∈ hst.base.advKeys.map Prod.fst)) := fun pk => by
      simp [ShcrKoskHelpers.isAdvRegSpec, ShcrKoskHelpers.simulateQ_primQueryOp_pow8]
    let opkChk : OracleComp PrimBaseSpec Bool := match bundle.opkB? with
      | none => pure true
      | some (_, opkPk) => do
        let opkG ← ShcrKoskHelpers.anyPow8Spec primQueryOp (fun e => e.2.opkPk) hst.base.opkEntries opkPk
        if opkG then pure true else ShcrKoskHelpers.isAdvRegSpec primQueryOp hst.base.advKeys opkPk
    have hOpkDet : ∃ b : Bool, simulateQ (primBaseImpl P) opkChk = pure b := by
      dsimp only [opkChk]
      cases bundle.opkB? with
      | none => exact ⟨true, by simp⟩
      | some op =>
        rcases op with ⟨_, opPk⟩
        simp only [simulateQ_bind, ShcrKoskHelpers.simulateQ_anyPow8Spec, pure_bind]
        cases (hst.base.opkEntries.any fun e => P.pow8 e.2.opkPk == P.pow8 opPk) <;>
          simp only [Bool.false_eq_true, ite_true, ite_false, simulateQ_pure, hAR]
        all_goals exact ⟨_, rfl⟩
    rcases hOpkDet with ⟨bOpk, hOpk⟩
    have hSpkDet : ∃ b : Bool, simulateQ (primBaseImpl P) (do
        let spkG ← ShcrKoskHelpers.anyPow8Spec primQueryOp (fun e => e.2.spkPk) hst.base.spkBundles bundle.spkB
        if spkG then opkChk
        else do
          let spkOk ← ShcrKoskHelpers.isAdvRegSpec primQueryOp hst.base.advKeys bundle.spkB
          if !spkOk then pure false else opkChk) = pure b := by
      simp only [simulateQ_bind, ShcrKoskHelpers.simulateQ_anyPow8Spec, pure_bind]
      cases (hst.base.spkBundles.any fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB) with
      | true => exact ⟨bOpk, by simp only [ite_true, hOpk]⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, simulateQ_bind, hAR, pure_bind]
        cases decide (P.pow8 bundle.spkB ∈ hst.base.advKeys.map Prod.fst) with
        | false => exact ⟨false, by simp⟩
        | true => exact ⟨bOpk, by simp only [Bool.not_true, Bool.false_eq_true, ite_false, hOpk]⟩
    rcases hSpkDet with ⟨bSpk, hSpk⟩
    dsimp only [opkChk] at hSpk
    rw [← hK]
    simp only [koskBundleOkSpec, ShcrKoskHelpers.isGameSpkSpec, ShcrKoskHelpers.isGameOpkSpec,
      simulateQ_bind, simulateQ_findHonestPrinSpec, pure_bind]
    cases (hst.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk).isSome with
    | true => simp only [eq_self, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]; exact ⟨bSpk, hSpk⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, simulateQ_bind, hAR, pure_bind]
      cases decide (P.pow8 bundle.ikB ∈ hst.base.advKeys.map Prod.fst) with
      | false => exact ⟨false, by simp⟩
      | true => simp only [Bool.not_true, Bool.false_eq_true, ite_false]; exact ⟨bSpk, hSpk⟩
  rcases hKoskDet with ⟨kOk, hkVal⟩
  dsimp only [handleInitiateSpec, preCheckKeyIndPrim, runKeyIndShCrInitiatePrim]
  rw [hOk, hSessAny, hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSendEq]
  simp only [ite_true]
  cases hSA : hst.base.sessions.any (fun s => s.sid == sid) with
  | true => cases canPause <;> simp [hEq]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hFP : hst.base.principals.find? (fun p => p.1 == u.val) with
    | none => cases canPause <;> simp [hEq]
    | some pair =>
      rcases pair with ⟨uIdx, uEntry⟩
      have hUIdx : uIdx = u.val := by have := List.find?_some hFP; simpa using this
      subst hUIdx
      simp only [simulateQ_bind, hK, hkVal, pure_bind]
      cases kOk with
      | false => cases canPause <;> simp [hEq, hkVal]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, simulateQ_bind]
        have hLHS : ∀ (f : Bool → OracleComp PrimBaseSpec (ShcrContOut S)),
            (simulateQ (primBaseImpl P) (findHonestPrinSpec primQueryOp hst.base.principals bundle.ikB) >>=
              fun peer? => simulateQ (primBaseImpl P) (checkBundleSigsSpec primQueryOp
                (match peer? with | some (_, pe) => pe.ikAPk | none => bundle.ikB)
                bundle.spkB bundle.spkSig bundle.pqspkB bundle.pqspkSig) >>=
              fun sOk => simulateQ (primBaseImpl P) (f sOk)) = simulateQ (primBaseImpl P) (f sigOk) := by
          intro f
          have h1 : (simulateQ (primBaseImpl P) (findHonestPrinSpec primQueryOp hst.base.principals bundle.ikB) >>=
              fun peer? => simulateQ (primBaseImpl P) (checkBundleSigsSpec primQueryOp
                (match peer? with | some (_, pe) => pe.ikAPk | none => bundle.ikB)
                bundle.spkB bundle.spkSig bundle.pqspkB bundle.pqspkSig) >>=
              fun sOk => simulateQ (primBaseImpl P) (f sOk)) =
              simulateQ (primBaseImpl P) ((findHonestPrinSpec primQueryOp hst.base.principals bundle.ikB >>=
                fun peer? => checkBundleSigsSpec primQueryOp
                  (match peer? with | some (_, pe) => pe.ikAPk | none => bundle.ikB)
                  bundle.spkB bundle.spkSig bundle.pqspkB bundle.pqspkSig) >>= f) := by
            simp only [bind_assoc, simulateQ_bind]
          rw [h1, simulateQ_bind, hSig, hSigVal, pure_bind]
        rw [hLHS]
        cases sigOk with
        | false =>
          have hD : EvalDistEq (sampleScalar32 >>= fun _ => sampleCoins32 >>= fun _ =>
              pure (Sum.map (Prod.map id stripProvHst) id
                (Sum.inl (KeyIndResponse.noneResp, hst) : ShcrContOut S)))
              (pure (Sum.map (Prod.map id stripProvHst) id
                (Sum.inl (KeyIndResponse.noneResp, hst) : ShcrContOut S))) :=
            (EvalDistEq.bind EvalDistEq.rfl fun _ => OracleComp.EvalDistEq.bind_const _ _).trans
              (OracleComp.EvalDistEq.bind_const _ _)
          cases canPause <;>
            (simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
              simulateQ_bind, simulateQ_pure, simulateQ_map, simulateQ_primBaseImpl_embedUnif,
              hkVal, hSigVal, pure_bind, map_bind, map_pure];
             exact (by simp [hEq] : EvalDistEq (pure (Sum.inl (KeyIndResponse.noneResp, vs.hst))) _).trans hD.symm)
        | true =>
          have hTail := evalDistEq_runInitiate_postSigs P vs hSt hst hEq sid bundle uEntry
          rw [hSendEq] at hTail
          simp only [simulateQ_map, simulateQ_bind, map_bind] at hTail
          cases canPause with
          | false =>
            simp only [Bool.not_true, Bool.false_eq_true, Bool.false_and, ite_false,
              simulateQ_bind, simulateQ_pure, simulateQ_map, hkVal, hSigVal, pure_bind, map_bind]
            exact hTail
          | true =>
            rw [hClamp rfl]
            cases hCnt : (hst.sendCount == sIdx) with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, ite_true, ite_false,
                simulateQ_bind, simulateQ_pure, hkVal, hSigVal, pure_bind, map_pure]; rfl
            | false =>
              simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, ite_true, ite_false,
                simulateQ_bind, simulateQ_pure, simulateQ_map, hkVal, hSigVal, pure_bind, map_bind]
              exact hTail

private theorem map_tryPause_eq {S : Setup} {α : Type}
    (sIdx : Nat) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (hst : KeyIndShCrState S)
    (cont : KeyIndResponse → OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool)
    (k : Option (SessionId S × PreKeyBundleInput × Nat × PrincipalEntry) → OracleComp PrimBaseSpec α) :
    ((do
      match ← preCheckKeyIndPrim S sid u bundle hst.base with
      | none => pure none
      | some uEntry => do
        let sigOk ← checkBundleSigsPrim S hst.base.principals bundle
        if !sigOk then pure none
        else if hst.sendCount == sIdx then
          pure (some ({ sid := sid, bundle := bundle, uEntry := uEntry, hst := hst, cont := cont } : PausedShCrData S))
        else pure none) >>= fun p? =>
      match p? with
      | some pd => k (some (pd.sid, pd.bundle, (u.val, pd.uEntry)))
      | none => k none) =
    ((do
      match ← preCheckKeyIndPrim S sid u bundle hst.base with
      | none => pure none
      | some uEntry => do
        let sigOk ← checkBundleSigsPrim S hst.base.principals bundle
        if !sigOk then pure none
        else if hst.sendCount == sIdx then pure (some (sid, bundle, (u.val, uEntry)))
        else pure none) >>= k) := by
  simp only [bind_assoc]; congr 1; funext x
  cases x with
  | none => simp only [pure_bind]
  | some uEntry =>
    simp only [bind_assoc]; congr 1; funext sigOk
    cases sigOk <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, pure_bind]
    cases (hst.sendCount == sIdx) <;> simp only [Bool.false_eq_true, ite_true, ite_false, pure_bind]

theorem evalDistEq_handleInitiateSpec_stage2 {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (embedTarget : Bool) (sIdxEff : Nat)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (gq : KeyIndQuery S)
    (hGq : (isOpk = true → ∃ i, sid = .sendOPK u i ∧ gq = .initiateOPK u i bundle) ∧
           (isOpk = false → ∃ i, sid = .sendNoOPK u i ∧ gq = .initiateNoOPK u i bundle)) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleInitiateSpec primQueryOp sIdxEff vs isOpk false sid u bundle))
      (Sum.map (Prod.map id stripProvHst) id <$> simulateQ (primBaseImpl P)
        (Sum.inl <$> (pqxdhKeyIndShCrPrimImpl embedTarget S gq hst))) := by
  cases isOpk with
  | true =>
    rcases hGq.1 rfl with ⟨i, rfl, rfl⟩
    cases hOpk : bundle.opkB? with
    | none =>
      simp only [handleInitiateSpec, pqxdhKeyIndShCrPrimImpl, hOpk, Option.isSome_none,
        Option.isNone_none, Bool.false_eq_true, ite_true, ite_false]
      change EvalDistEq (simulateQ (primBaseImpl P) (pure (Sum.inl (KeyIndResponse.noneResp, vs.hst))))
        (Sum.map (Prod.map id stripProvHst) id <$> simulateQ (primBaseImpl P) (Sum.inl <$> pure (KeyIndResponse.noneResp, hst)))
      simp [hEq]
    | some _ =>
      simpa only [pqxdhKeyIndShCrPrimImpl, hOpk, Option.isNone_some, Bool.false_eq_true, ite_false,
        pure_bind] using
        evalDistEq_handleInitiateSpec_core P sIdxEff 0 false true vs hSt hst hEq (fun h => by cases h)
          (.sendOPK u i) u bundle (by simp [hOpk])
  | false =>
    rcases hGq.2 rfl with ⟨i, rfl, rfl⟩
    cases hOpk : bundle.opkB? with
    | some _ =>
      simp only [handleInitiateSpec, pqxdhKeyIndShCrPrimImpl, hOpk, Option.isSome_some,
        Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      change EvalDistEq (simulateQ (primBaseImpl P) (pure (Sum.inl (KeyIndResponse.noneResp, vs.hst))))
        (Sum.map (Prod.map id stripProvHst) id <$> simulateQ (primBaseImpl P) (Sum.inl <$> pure (KeyIndResponse.noneResp, hst)))
      simp [hEq]
    | none =>
      simpa only [pqxdhKeyIndShCrPrimImpl, hOpk, Option.isSome_none, Bool.false_eq_true, ite_false,
        pure_bind] using
        evalDistEq_handleInitiateSpec_core P sIdxEff 0 false false vs hSt hst hEq (fun h => by cases h)
          (.sendNoOPK u i) u bundle (by simp [hOpk])

theorem evalDistEq_handleInitiateSpec_stage1 {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (embedTarget : Bool) (sIdx : Nat) (b : QueryBudget) (hM : mOn ≤ b.q_total)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (gq : KeyIndQuery S)
    (hGq : (isOpk = true → ∃ i, sid = .sendOPK u i ∧ gq = .initiateOPK u i bundle) ∧
           (isOpk = false → ∃ i, sid = .sendNoOPK u i ∧ gq = .initiateNoOPK u i bundle))
    (cont : (SignalPqxdh.keyIndSpec S).Range gq → OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleInitiateSpec primQueryOp (effSIdx sIdx b) vs isOpk true sid u bundle))
      (Sum.map (Prod.map id stripProvHst) id <$> simulateQ (primBaseImpl P) (do
        match ← tryPauseKeyIndQueryPrim S sIdx gq cont hst with
        | some pd => pure (.inr (pd.sid, pd.bundle, (u.val, pd.uEntry)))
        | none => Sum.inl <$> (pqxdhKeyIndShCrPrimImpl embedTarget S gq hst))) := by
  have hSendEq : vs.hst.sendCount = hst.sendCount := by rw [hEq]; rfl
  have hClamp : true = true → (hst.sendCount == effSIdx sIdx b) = (hst.sendCount == sIdx) :=
    fun _ => effSIdx_beq_eq (by rw [← hSendEq]; exact hSt.sendLe) hM
  cases isOpk with
  | true =>
    rcases hGq.1 rfl with ⟨i, rfl, rfl⟩
    cases hOpk : bundle.opkB? with
    | none =>
      simp only [handleInitiateSpec, tryPauseKeyIndQueryPrim, pqxdhKeyIndShCrPrimImpl, hOpk,
        Option.isSome_none, Option.isNone_none, Bool.false_eq_true, ite_true, ite_false, pure_bind]
      change EvalDistEq (simulateQ (primBaseImpl P) (pure (Sum.inl (KeyIndResponse.noneResp, vs.hst))))
        (Sum.map (Prod.map id stripProvHst) id <$> simulateQ (primBaseImpl P) (Sum.inl <$> pure (KeyIndResponse.noneResp, hst)))
      simp [hEq]
    | some _ =>
      have hCore := evalDistEq_handleInitiateSpec_core P (effSIdx sIdx b) sIdx true true vs hSt hst hEq hClamp
        (.sendOPK u i) u bundle (by simp [hOpk])
      have hEqR : (tryPauseKeyIndQueryPrim S sIdx (.initiateOPK u i bundle) cont hst >>= fun p? => match p? with
          | some pd => pure (Sum.inr (pd.sid, pd.bundle, (u.val, pd.uEntry)))
          | none => Sum.inl <$> (pqxdhKeyIndShCrPrimImpl embedTarget S (.initiateOPK u i bundle) hst)) =
          ((preCheckKeyIndPrim S (.sendOPK u i) u bundle hst.base >>= fun x => match x with
            | none => pure none | some uEntry => checkBundleSigsPrim S hst.base.principals bundle >>= fun sOk =>
              if !sOk then pure none else if hst.sendCount == sIdx then pure (some (.sendOPK u i, bundle, (u.val, uEntry))) else pure none) >>=
            fun p? => match p? with | some q => pure (.inr q) | none => Sum.inl <$> runKeyIndShCrInitiatePrim S (.sendOPK u i) u bundle hst) := by
        simp only [tryPauseKeyIndQueryPrim, pqxdhKeyIndShCrPrimImpl, hOpk, Option.isNone_some, Bool.false_eq_true, ite_false]
        exact map_tryPause_eq sIdx (.sendOPK u i) u bundle hst cont (fun p? => match p? with
          | some q => pure (.inr q) | none => Sum.inl <$> runKeyIndShCrInitiatePrim S (.sendOPK u i) u bundle hst)
      have hC' := hCore; simp only [ite_true] at hC'; rw [← hEqR] at hC'; exact hC'
  | false =>
    rcases hGq.2 rfl with ⟨i, rfl, rfl⟩
    cases hOpk : bundle.opkB? with
    | some _ =>
      simp only [handleInitiateSpec, tryPauseKeyIndQueryPrim, pqxdhKeyIndShCrPrimImpl, hOpk,
        Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, pure_bind]
      change EvalDistEq (simulateQ (primBaseImpl P) (pure (Sum.inl (KeyIndResponse.noneResp, vs.hst))))
        (Sum.map (Prod.map id stripProvHst) id <$> simulateQ (primBaseImpl P) (Sum.inl <$> pure (KeyIndResponse.noneResp, hst)))
      simp [hEq]
    | none =>
      have hCore := evalDistEq_handleInitiateSpec_core P (effSIdx sIdx b) sIdx true false vs hSt hst hEq hClamp
        (.sendNoOPK u i) u bundle (by simp [hOpk])
      have hEqR : (tryPauseKeyIndQueryPrim S sIdx (.initiateNoOPK u i bundle) cont hst >>= fun p? => match p? with
          | some pd => pure (Sum.inr (pd.sid, pd.bundle, (u.val, pd.uEntry)))
          | none => Sum.inl <$> (pqxdhKeyIndShCrPrimImpl embedTarget S (.initiateNoOPK u i bundle) hst)) =
          ((preCheckKeyIndPrim S (.sendNoOPK u i) u bundle hst.base >>= fun x => match x with
            | none => pure none | some uEntry => checkBundleSigsPrim S hst.base.principals bundle >>= fun sOk =>
              if !sOk then pure none else if hst.sendCount == sIdx then pure (some (.sendNoOPK u i, bundle, (u.val, uEntry))) else pure none) >>=
            fun p? => match p? with | some q => pure (.inr q) | none => Sum.inl <$> runKeyIndShCrInitiatePrim S (.sendNoOPK u i) u bundle hst) := by
        simp only [tryPauseKeyIndQueryPrim, pqxdhKeyIndShCrPrimImpl, hOpk, Option.isSome_none, Bool.false_eq_true, ite_false]
        exact map_tryPause_eq sIdx (.sendNoOPK u i) u bundle hst cont (fun p? => match p? with
          | some q => pure (.inr q) | none => Sum.inl <$> runKeyIndShCrInitiatePrim S (.sendNoOPK u i) u bundle hst)
      have hC' := hCore; simp only [ite_true] at hC'; rw [← hEqR] at hC'; exact hC'

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval
