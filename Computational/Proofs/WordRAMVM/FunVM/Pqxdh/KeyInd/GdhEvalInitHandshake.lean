/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers

/-! # Pure `FunVM` Evaluation of `gdhHandleInitiateFn` (`70`)

Defines `gdhHandleInitiateSpec` and proves `eval_gdhHandleInitiateFn` (`70`).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake

open _root_.SignalPqxdh (Bytes KeyIndResponse PreKeyBundleInput PrimQuery DdhQuery SigQuery
  PrincipalEntry QueryBudget SessionId Setup primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal OracleHandler
  evalPureAtom mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idCheckBundleSigs
  idPrimKemEncaps idPrimX25519Base optToFVal primAnsToFVal primQueryArgs)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId keyIndRespToFVal
  preKeyBundleToFVal sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk bundleBytesLe
  evalPureBlock evalPurePrefix initSessToFVal opkEntryToFVal prinEntryToFVal
  shortAns_kemEncaps_len shortAns_x25519Base_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  checkBundleSigsSpec fcost_add_q findHonestPrinSpec primCap_kemEncaps_le primCap_x25519Base_le
  primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg effIdx gdhFProg
  gdhHandleInitiateFn idGdhFindHonestPrin idGdhFindPrinById idGdhFindSessBySid idGdhInitFinish
  idGdhKoskBundleOk mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv NExpr SigDdhCostBounded env_patch gdhFProg_get_initFinish gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe
  gdhKoskBundleOkSpec len14_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (eval_call_prim)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (len32_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail (gdhInitFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish (evalOk_seq_post
  eval_gdhInitFinishFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers (costLe_none_to
  costLe_zero_any eval_call_checkBundleSigs_gdh eval_call_findHonestPrin_gdh
  eval_call_findInitSess_gdh eval_call_findPrinById_gdh eval_call_koskBundleOk_gdh
  eval_mkGdhNone_ok eval_optIsNone_prefix eval_optIsSome_prefix)

public section

section InitHandshake

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
variable {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
variable {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
variable {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
variable {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
variable {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
variable {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost} {cS cB cH : Nat}

/-- Monadic specification matching `gdhHandleInitiateFn` (`70`). -/
@[expose] def gdhHandleInitiateSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (cfg : GdhCfg) (b : QueryBudget) {S : Setup} (vs : GdhVMState S)
    (hasOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) := do
  let sim := vs.stA.st1.sim
  let base := sim.base
  if (hasOpk == bundle.opkB?.isSome) then
    match base.sessions.find? (fun s => s.sid == sid) with
    | some _ => pure (.noneResp, vs)
    | none =>
      match base.principals.find? (fun p => p.1 == u.val) with
      | none => pure (.noneResp, vs)
      | some (_, pe) =>
        let koskOk ← gdhKoskBundleOkSpec emitPrim base.principals base.spkBundles
          base.opkEntries sim.advKeyPows bundle
        if koskOk then
          let isEmbedEph : Bool :=
            if !cfg.dhFlag then
              if cfg.opkMode then
                (if hasOpk then vs.stA.sendOpkCnt == effIdx cfg.ephIdx b else false)
              else (base.sessions.length == effIdx cfg.ephIdx b)
            else false
          let ekASk0 ← sampleBytes (W := W) 32
          let kemSeed ← sampleBytes (W := W) 32
          let peer? ← findHonestPrinSpec emitPrim base.principals bundle.ikB
          let (isHonest, sigPkB, fresh) := match peer? with
            | some (_, peer) => (true, peer.ikAPk, !peer.corrupted)
            | none => (false, bundle.ikB, false)
          let sigOk ← checkBundleSigsSpec emitPrim sigPkB bundle.spkB bundle.spkSig
            bundle.pqspkB bundle.pqspkSig
          if sigOk then
            match ← emitPrim (.kemEncaps bundle.pqspkB kemSeed) with
            | none => pure (.noneResp, vs)
            | some (ss, kemCt) =>
              let ekAPk0 ← emitPrim (.x25519Base ekASk0)
              let (ekASk, ekAPk) := if isEmbedEph then ([], vs.U) else (ekASk0, ekAPk0)
              gdhInitFinishSpec emitPrim emitDdh vs hasOpk sid pe bundle ekASk ekAPk ss kemCt
                isHonest fresh
          else pure (.noneResp, vs)
        else pure (.noneResp, vs)
  else pure (.noneResp, vs)

private def initAfterKemStmt : FStmt :=
  .ifTrue 15 (seqList [
    .getPay 21 21, .getField 20 21 0, .getField 21 21 1,
    .call 22 (cryptoBaseId + idPrimX25519Base) [19],
    .ifTrue 18 (seqList [.constBytesLit 19 [], .getField 16 0 15, .getField 22 16 0]) .skip,
    .mkTuple 16 [2, 17, 4, 19, 22, 20, 21, 12, 23],
    .call 0 idGdhInitFinish [0, 1, 16]])
    (mkGdhNone 0 0 22 23)

private def initAfterPeerStmt : FStmt :=
  .seq (.call 15 (cryptoBaseId + idCheckBundleSigs) [22, 7, 8, 10, 11])
    (.ifTrue 15 (.seq (.call 21 (cryptoBaseId + idPrimKemEncaps) [10, 20])
      (.seq (.getTag 22 21) (.seq (.natOp 15 .eq 22 13) initAfterKemStmt)))
      (mkGdhNone 0 0 22 23))

private def initAfterEmbStmt : FStmt :=
  .seq (.randBytes 19 32) (.seq (.randBytes 20 32)
    (.seq (.call 21 idGdhFindHonestPrin [16, 5])
      (.seq (.getTag 12 21) (.seq (.natOp 12 .eq 12 13)
        (.seq (.ifTrue 12
          (seqList [.getPay 21 21, .getField 22 21 2, .getField 23 21 3, .boolNot 23 23])
          (seqList [.mov 22 5, .constBool 23 false])) initAfterPeerStmt)))))

private def initPostKoskStmt (dhFlag opkMode : Bool) (ephIdxEff : Nat) : FStmt :=
  .seq (.constBool 18 dhFlag) (.seq (.boolNot 18 18)
    (.seq (.ifTrue 18 (seqList [
      .getField 19 0 14, .constBool 20 opkMode, .constNat 21 ephIdxEff,
      .ifTrue 20
        (.ifTrue 1 (seqList [.getField 22 19 4, .natOp 18 .eq 22 21]) (.constBool 18 false))
        (seqList [.getField 22 19 3, .natOp 18 .eq 22 21])]) .skip) initAfterEmbStmt))

private def isEmbedEphFn (dhFlag opkMode : Bool) (ephIdxEff : Nat) {S : Setup}
    (vs : GdhVMState S) (hasOpk : Bool) : Bool :=
  if !dhFlag then
    if opkMode then (if hasOpk then vs.stA.sendOpkCnt == ephIdxEff else false)
    else (vs.stA.st1.sim.base.sessions.length == ephIdxEff)
  else false

private theorem eval_isEmbedEph_prefix (dhFlag opkMode : Bool) (ephIdxEff : Nat) {S : Setup}
    (vs : GdhVMState S) (hasOpk : Bool) {env : FEnv}
    (h0 : env 0 = gdhVMStateToFVal vs) (h1 : env 1 = .bool hasOpk) :
    ∃ e1 c1, evalPurePrefix 3 (initPostKoskStmt dhFlag opkMode ephIdxEff) env {} =
      some (initAfterEmbStmt, e1, c1) ∧
      e1 18 = .bool (isEmbedEphFn dhFlag opkMode ephIdxEff vs hasOpk) ∧
      (∀ v, v ≠ 18 → v ≠ 19 → v ≠ 20 → v ≠ 21 → v ≠ 22 → e1 v = env v) ∧
      CostLe c1 0 12 0 16 := by
  have hBoolEq : ∀ a b : Nat, FVal.bool (decide (a = b)) = FVal.bool (a == b) := fun a b =>
    congrArg FVal.bool (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, beq_iff_eq]))
  rw [env_patch (env_patch rfl h0) h1]
  cases dhFlag with
  | true =>
    exact ⟨_, { steps := 3, heap := 4 }, rfl, rfl,
      fun v hv18 _ _ _ _ => by simp only [Function.update_apply, hv18, ↓reduceIte],
      by decide, by decide, by decide, by decide⟩
  | false =>
    cases opkMode with
    | false =>
      exact ⟨_, { steps := 9, heap := 10 }, rfl, hBoolEq _ _,
        fun v h18 h19 h20 h21 h22 => by simp only [Function.update_apply, h18, h19, h20, h21, h22, ↓reduceIte],
        by decide, by decide, by decide, by decide⟩
    | true =>
      cases hasOpk with
      | false =>
        exact ⟨_, { steps := 9, heap := 10 }, rfl, rfl,
          fun v h18 h19 h20 h21 _ => by simp only [Function.update_apply, h18, h19, h20, h21, ↓reduceIte],
          by decide, by decide, by decide, by decide⟩
      | true =>
        exact ⟨_, { steps := 10, heap := 10 }, rfl, hBoolEq _ _,
          fun v h18 h19 h20 h21 h22 => by simp only [Function.update_apply, h18, h19, h20, h21, h22, ↓reduceIte],
          by decide, by decide, by decide, by decide⟩

private theorem eval_unpackPeer_prefix (peer? : Option (Nat × PrincipalEntry)) (ikB : Bytes)
    {e4 : FEnv} (h421 : e4 21 = optToFVal (fun e => prinEntryToFVal e.1 e.2) peer?)
    (h413 : e4 13 = .nat 1) (h45 : e4 5 = .bytes ikB) :
    ∃ e5 cUp, evalPurePrefix 3
      (.seq (.getTag 12 21) (.seq (.natOp 12 .eq 12 13) (.seq
        (.ifTrue 12
          (seqList [.getPay 21 21, .getField 22 21 2, .getField 23 21 3, .boolNot 23 23])
          (seqList [.mov 22 5, .constBool 23 false])) initAfterPeerStmt))) e4 {} =
      some (initAfterPeerStmt, e5, cUp) ∧
      e5 12 = .bool peer?.isSome ∧
      e5 22 = .bytes (match peer? with | some (_, peer) => peer.ikAPk | none => ikB) ∧
      e5 23 = .bool (match peer? with | some (_, peer) => !peer.corrupted | none => false) ∧
      (∀ v, v ≠ 12 → v ≠ 21 → v ≠ 22 → v ≠ 23 → e5 v = e4 v) ∧
      CostLe cUp 0 10 0 10 := by
  cases peer? with
  | none =>
    dsimp only
    rw [env_patch (env_patch (env_patch rfl h421) h413) h45]
    exact ⟨_, { steps := 5, heap := 6 }, rfl, rfl, rfl, rfl,
      fun v h12 _ h22 h23 => by simp only [Function.update_apply, h12, h22, h23, ↓reduceIte],
      by decide, by decide, by decide, by decide⟩
  | some p =>
    rcases p with ⟨pid, peer⟩
    dsimp only
    rw [env_patch (env_patch (env_patch rfl h421) h413) h45]
    exact ⟨_, { steps := 7, heap := 6 }, rfl, rfl, rfl, rfl,
      fun v h12 h21 h22 h23 => by simp only [Function.update_apply, h12, h21, h22, h23, ↓reduceIte],
      by decide, by decide, by decide, by decide⟩

private theorem eval_packInitFinish_prefix {S : Setup} (vs : GdhVMState S) (hasOpk : Bool)
    (sid : SessionId S) (u' : Nat) (pe : PrincipalEntry) (bundle : PreKeyBundleInput)
    (isEmb : Bool) (ekASk0 ekAPk0 ss kemCt : Bytes) (isHonest fresh : Bool) {e8 : FEnv}
    (h80 : e8 0 = gdhVMStateToFVal vs) (h81 : e8 1 = .bool hasOpk)
    (h82 : e8 2 = sessionIdToFVal sid) (h84 : e8 4 = preKeyBundleToFVal bundle)
    (h812 : e8 12 = .bool isHonest) (h817 : e8 17 = prinEntryToFVal u' pe)
    (h818 : e8 18 = .bool isEmb) (h819 : e8 19 = .bytes ekASk0)
    (h820 : e8 20 = .bytes ss) (h821 : e8 21 = .bytes kemCt)
    (h822 : e8 22 = .bytes ekAPk0) (h823 : e8 23 = .bool fresh) :
    ∃ e9 cPk, evalPurePrefix 2
      (.seq (.ifTrue 18 (seqList [.constBytesLit 19 [], .getField 16 0 15, .getField 22 16 0]) .skip)
        (.seq (.mkTuple 16 [2, 17, 4, 19, 22, 20, 21, 12, 23])
          (.call 0 idGdhInitFinish [0, 1, 16]))) e8 {} =
      some (.call 0 idGdhInitFinish [0, 1, 16], e9, cPk) ∧
      e9 0 = gdhVMStateToFVal vs ∧ e9 1 = .bool hasOpk ∧
      e9 16 = .tuple [sessionIdToFVal sid, prinEntryToFVal u' pe, preKeyBundleToFVal bundle,
        .bytes (if isEmb then [] else ekASk0), .bytes (if isEmb then vs.U else ekAPk0),
        .bytes ss, .bytes kemCt, .bool isHonest, .bool fresh] ∧
      CostLe cPk 0 18 0 18 := by
  rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch
    (env_patch (env_patch (env_patch (env_patch rfl h80) h81) h82) h84) h812) h817) h818)
    h819) h820) h821) h822) h823]
  cases isEmb
  · exact ⟨_, { steps := 11, heap := 11 }, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨_, { steps := 14, heap := 13 }, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

private theorem postKosk_cost_le {cPre cR1 cR2 cHP cSig cKem cX cFin : FCost}
    {mOn mOff maxB cS cB cH : Nat}
    (hPre : CostLe cPre 0 12 0 16) (hR1 : CostLe cR1 0 33 0 34) (hR2 : CostLe cR2 0 33 0 34)
    (hHP : CostLe cHP (2 * mOn) (mOn * (2 * primUnitStep (cS + 2) maxB + 20) + 26)
      (mOn * (2 * primUnitBulk cB maxB + maxB)) (mOn * (2 * primUnitHeap (cH + 3) maxB + 20) + 22))
    (hSig : CostLe cSig 2 (2 * primUnitStep (cS + 2) maxB + 8)
      (2 * primUnitBulk cB maxB + 2 * maxB) (2 * primUnitHeap (cH + 3) maxB + 2 * maxB))
    (hKem : CostLe cKem 1 (primUnitStep (cS + 2) maxB + 12) (primUnitBulk cB maxB)
      (primUnitHeap (cH + 3) maxB + 6))
    (hX : CostLe cX 1 (primUnitStep (cS + 2) maxB + 24) (primUnitBulk cB maxB)
      (primUnitHeap (cH + 3) maxB + 20))
    (hFin : CostLe cFin (4 * mOff + 13 * mOn + 9)
      ((9 * mOn + 9) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 122 * mOn + 625)
      ((9 * mOn + 9) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 9 * mOn * maxB + maxB + 96)
      ((9 * mOn + 9) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 118 * mOn + 720)) :
    CostLe (cPre + (cR1 + (cR2 + (cHP + (cSig + (cKem + (cX + cFin)))))))
      (4 * mOff + 15 * mOn + 13)
      ((11 * mOn + 13) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 142 * mOn + 820)
      ((11 * mOn + 13) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 10 * mOn * maxB + 3 * maxB + 96)
      ((11 * mOn + 13) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 138 * mOn + 2 * maxB + 900) :=
  (hPre.add (hR1.add (hR2.add (hHP.add (hSig.add (hKem.add (hX.add hFin))))))).poly_mono
    [mOn, mOff, maxB, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := 0 + (0 + (0 + (2 * nv 0 + (2 + (1 + (1 + (4 * nv 1 + 13 * nv 0 + 9))))))))
    (q2 := 4 * nv 1 + 15 * nv 0 + 13)
    (s1 := 12 + (33 + (33 + ((nv 0 * (2 * nv 6 + 20) + 26) + ((2 * nv 6 + 8) + ((nv 6 + 12) +
      ((nv 6 + 24) + ((9 * nv 0 + 9) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 122 * nv 0 + 625))))))))
    (s2 := (11 * nv 0 + 13) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 142 * nv 0 + 820)
    (b1 := 0 + (0 + (0 + (nv 0 * (2 * nv 7 + nv 2) + ((2 * nv 7 + 2 * nv 2) + (nv 7 + (nv 7 +
      ((9 * nv 0 + 9) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 9 * nv 0 * nv 2 + nv 2 + 96))))))))
    (b2 := (11 * nv 0 + 13) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 10 * nv 0 * nv 2 + 3 * nv 2 + 96)
    (h1 := 16 + (34 + (34 + ((nv 0 * (2 * nv 8 + 20) + 22) + ((2 * nv 8 + 2 * nv 2) + ((nv 8 + 6) +
      ((nv 8 + 20) + ((9 * nv 0 + 9) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 118 * nv 0 + 720))))))))
    (h2 := (11 * nv 0 + 13) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 138 * nv 0 + 2 * nv 2 + 900)

private theorem eval_initHandshake_postKosk
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (hasOpk : Bool)
    (sid : SessionId S) (u' : Nat) (pe : PrincipalEntry) (bundle : PreKeyBundleInput)
    (hSidSend : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hNoSid : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) = none)
    (hPeMem : (u', pe) ∈ vs.stA.st1.sim.base.principals)
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hFuel : mOff + mOn + 5 ≤ fuel)
    {env : FEnv}
    (h0 : env 0 = gdhVMStateToFVal vs) (h1 : env 1 = .bool hasOpk)
    (h2 : env 2 = sessionIdToFVal sid) (h4 : env 4 = preKeyBundleToFVal bundle)
    (h5 : env 5 = .bytes bundle.ikB) (h7 : env 7 = .bytes bundle.spkB)
    (h8 : env 8 = .bytes bundle.spkSig) (h10 : env 10 = .bytes bundle.pqspkB)
    (h11 : env 11 = .bytes bundle.pqspkSig) (h13 : env 13 = .nat 1)
    (h16 : env 16 = .list (vs.stA.st1.sim.base.principals.map fun e => prinEntryToFVal e.1 e.2))
    (h17 : env 17 = prinEntryToFVal u' pe) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (initPostKoskStmt cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b)) env
      (do
        let isEmbedEph := isEmbedEphFn cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b) vs hasOpk
        let ekASk0 ← sampleBytes (W := W) 32
        let kemSeed ← sampleBytes (W := W) 32
        let peer? ← findHonestPrinSpec emitPrim vs.stA.st1.sim.base.principals bundle.ikB
        let (isHonest, sigPkB, fresh) := match peer? with
          | some (_, peer) => (true, peer.ikAPk, !peer.corrupted)
          | none => (false, bundle.ikB, false)
        let sigOk ← checkBundleSigsSpec emitPrim sigPkB bundle.spkB bundle.spkSig
          bundle.pqspkB bundle.pqspkSig
        if sigOk then
          match ← emitPrim (.kemEncaps bundle.pqspkB kemSeed) with
          | none => pure (.noneResp, vs)
          | some (ss, kemCt) =>
            let ekAPk0 ← emitPrim (.x25519Base ekASk0)
            let (ekASk, ekAPk) := if isEmbedEph then ([], vs.U) else (ekASk0, ekAPk0)
            gdhInitFinishSpec emitPrim emitDdh vs hasOpk sid pe bundle ekASk ekAPk ss kemCt
              isHonest fresh
        else pure (.noneResp, vs))
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ c.q ≤ 4 * mOff + 15 * mOn + 13 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          bundleBytesLe maxB bundle →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c (4 * mOff + 15 * mOn + 13)
            ((11 * mOn + 13) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 142 * mOn + 820)
            ((11 * mOn + 13) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 10 * mOn * maxB + 3 * maxB + 96)
            ((11 * mOn + 13) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 138 * mOn + 2 * maxB + 900))) := by
  have hFuelEq : fuel = (fuel - 1) + 1 :=
    (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 5) (Nat.le_trans (Nat.le_add_left 5 _) hFuel))).symm
  have hFuelFin : mOff + mOn + 4 ≤ fuel - 1 := by
    have hF := hFuel; rw [hFuelEq] at hF; exact Nat.le_of_succ_le_succ hF
  have hFuelOn3 : vs.stA.st1.sim.base.principals.length + 3 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_right hSt.prinLen 3)
      (Nat.le_trans (Nat.add_le_add (Nat.le_add_left mOn mOff) (by decide : 3 ≤ 5)) hFuel)
  have hFuel2 : 2 ≤ fuel :=
    Nat.le_trans (by decide : 2 ≤ 5) (Nat.le_trans (Nat.le_add_left 5 _) hFuel)
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide) hFuel2
  rcases eval_isEmbedEph_prefix cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b) vs hasOpk h0 h1 with
    ⟨e1, cPre, hPre, h118, h1Pres, hcPre⟩
  refine EvalOk.peel_prefix hPre ?_
  dsimp only [initAfterEmbStmt]
  refine evalOk_seq_post (EvalOk.randBytes (post := fun bs e c =>
    bs.length = 32 ∧ e = Function.update e1 19 (.bytes bs) ∧ c = { steps := 33, heap := 34 })
    (fun bs hbs => ⟨hbs, rfl, rfl⟩)) ?_
  intro ekASk0 e2 cR1 ⟨hEkLen, he2, hcR1⟩
  refine evalOk_seq_post (EvalOk.randBytes (post := fun bs e c =>
    bs.length = 32 ∧ e = Function.update e2 20 (.bytes bs) ∧ c = { steps := 33, heap := 34 })
    (fun bs hbs => ⟨hbs, rfl, rfl⟩)) ?_
  intro kemSeed e3 cR2 ⟨hSeedLen, he3, hcR2⟩
  have h316 : e3 16 = .list (vs.stA.st1.sim.base.principals.map fun e => prinEntryToFVal e.1 e.2) := by
    rw [he3, he2]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    rw [h1Pres 16 (by decide) (by decide) (by decide) (by decide) (by decide), h16]
  have h35 : e3 5 = .bytes bundle.ikB := by
    rw [he3, he2]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    rw [h1Pres 5 (by decide) (by decide) (by decide) (by decide) (by decide), h5]
  refine evalOk_seq_post (eval_call_findHonestPrin_gdh (oracleSem := oracleSem) hO hC cfg S b
    hFuelOn3 h316 h35) ?_
  intro peer? e4 cHP0 ⟨he4, hPeerMem, hqHP0, hCHP0⟩
  have h4Pres : ∀ v, v ≠ 18 → v ≠ 19 → v ≠ 20 → v ≠ 21 → v ≠ 22 → e4 v = env v := by
    intro v h18 h19 h20 h21 h22
    rw [he4, he3, he2]; simp only [Function.update_apply, h21, h20, h19, ↓reduceIte]
    exact h1Pres v h18 h19 h20 h21 h22
  rcases eval_unpackPeer_prefix peer? bundle.ikB (e4 := e4)
    (by simp only [he4, Function.update_apply, ↓reduceIte])
    (by rw [h4Pres 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13])
    (by rw [h4Pres 5 (by decide) (by decide) (by decide) (by decide) (by decide), h5]) with
    ⟨e5, cUp, hUp, h512, h522, h523, h5Pres, hcUp⟩
  refine EvalOk.peel_prefix hUp ?_
  dsimp only [initAfterPeerStmt]
  let isHonest := peer?.isSome
  let sigPkB := match peer? with | some (_, peer) => peer.ikAPk | none => bundle.ikB
  let fresh := match peer? with | some (_, peer) => !peer.corrupted | none => false
  refine EvalOk.conseq (comp := do
      let sigOk ← checkBundleSigsSpec emitPrim sigPkB bundle.spkB bundle.spkSig
        bundle.pqspkB bundle.pqspkSig
      if sigOk then
        match ← emitPrim (.kemEncaps bundle.pqspkB kemSeed) with
        | none => pure (.noneResp, vs)
        | some (ss, kemCt) =>
          let ekAPk0 ← emitPrim (.x25519Base ekASk0)
          let (ekASk, ekAPk) := if isEmbedEphFn cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b) vs hasOpk
            then ([], vs.U) else (ekASk0, ekAPk0)
          gdhInitFinishSpec emitPrim emitDdh vs hasOpk sid pe bundle ekASk ekAPk ss kemCt
            isHonest fresh
      else pure (.noneResp, vs)) ?_ (by cases peer? <;> rfl) (fun _ _ _ h => h)
  have h5Env : ∀ v, v ≠ 12 → v ≠ 18 → v ≠ 19 → v ≠ 20 → v ≠ 21 → v ≠ 22 → v ≠ 23 → e5 v = env v := by
    intro v h12 h18 h19 h20 h21 h22 h23
    rw [h5Pres v h12 h21 h22 h23, h4Pres v h18 h19 h20 h21 h22]
  refine evalOk_seq_post (eval_call_checkBundleSigs_gdh (oracleSem := oracleSem) hO hC cfg S b
    hFuel2 (by cases peer? <;> exact h522)
    (by rw [h5Env 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7])
    (by rw [h5Env 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h8])
    (by rw [h5Env 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
    (by rw [h5Env 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11])) ?_
  intro sigOk e6 cSig ⟨he6, hqSig, hCSig⟩
  have h6Env : ∀ v, v ≠ 12 → v ≠ 15 → v ≠ 18 → v ≠ 19 → v ≠ 20 → v ≠ 21 → v ≠ 22 → v ≠ 23 → e6 v = env v := by
    intro v h12 h15 h18 h19 h20 h21 h22 h23
    rw [he6]; simp only [Function.update_apply, h15, ↓reduceIte]
    exact h5Env v h12 h18 h19 h20 h21 h22 h23
  have h60 : e6 0 = gdhVMStateToFVal vs := by
    rw [h6Env 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0]
  have hR1C : CostLe cR1 0 33 0 34 := by rw [hcR1]; exact ⟨by decide, by decide, by decide, by decide⟩
  have hR2C : CostLe cR2 0 33 0 34 := by rw [hcR2]; exact ⟨by decide, by decide, by decide, by decide⟩
  have hQZero1 : (cPre + (cR1 + (cR2 + (cHP0 + (cUp + cSig))))).q ≤ 2 * mOn + 2 := by
    simp only [fcost_add_q, Nat.zero_add, hcR1, hcR2]
    have := Nat.add_le_add hcPre.1 (Nat.add_le_add (Nat.le_refl 0) (Nat.add_le_add (Nat.le_refl 0)
      (Nat.add_le_add (Nat.le_trans hqHP0 (Nat.mul_le_mul_left 2 hSt.prinLen))
        (Nat.add_le_add hcUp.1 hqSig))))
    simpa only [Nat.zero_add] using this
  have hMkHPC : ∀ {maxB}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
      CostLe (cHP0 + cUp) (2 * mOn) (mOn * (2 * primUnitStep (cS + 2) maxB + 20) + 26)
        (mOn * (2 * primUnitBulk cB maxB + maxB)) (mOn * (2 * primUnitHeap (cH + 3) maxB + 20) + 22) ∧
      CostLe (cSig + { steps := 1 }) 2 (2 * primUnitStep (cS + 2) maxB + 8)
        (2 * primUnitBulk cB maxB + 2 * maxB) (2 * primUnitHeap (cH + 3) maxB + 2 * maxB) := by
    intro maxB hES hInv hBun
    have hSigPk : sigPkB.length ≤ maxB := by
      cases hPEq : peer? with
      | none => simpa only [sigPkB, hPEq] using hBun.1
      | some p => simpa only [sigPkB, hPEq] using (hInv.prinBytes p (hPeerMem p hPEq)).2
    have hHPC0 := hCHP0 hES hInv.maxBGe hBun.1 (fun e he => (hInv.prinBytes e he).2)
    have hSigC0 := hCSig hInv.maxBGe hSigPk hBun.2.1 hBun.2.2.1 hBun.2.2.2.2.1 hBun.2.2.2.2.2
    exact ⟨(hHPC0.add hcUp).mono (by rw [Nat.add_zero]; exact Nat.mul_le_mul_left 2 hSt.prinLen)
        (by rw [Nat.add_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prinLen) 26)
        (by rw [Nat.add_zero]; exact Nat.mul_le_mul_right _ hSt.prinLen)
        (by rw [Nat.add_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prinLen) 22),
      (hSigC0.add CostLe.of_step1).mono (by rw [Nat.add_zero]) (by rw [Nat.add_assoc])
        (by rw [Nat.add_zero]) (by rw [Nat.add_zero])⟩
  cases sigOk with
  | false =>
    refine EvalOk.ifTrue_false (by simp only [he6, Function.update_apply, ↓reduceIte]) ?_
    refine (eval_mkGdhNone_ok (oracleSem := oracleSem) cfg S b vs hSt
      (by decide) (by decide) (by decide) h60).conseq rfl ?_
    intro res eF cN ⟨heF0, hStF, hInvN, hcN⟩
    refine ⟨heF0, hStF, ?_, ?_⟩
    · simp only [fcost_add_q, Nat.zero_add, Nat.add_assoc]
      have h2 := Nat.add_le_add hQZero1 hcN.1
      simp only [fcost_add_q, Nat.add_zero, Nat.add_assoc] at h2
      exact Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right mOn (by decide))
        (by decide : 2 ≤ 13)) (Nat.le_add_left _ _))
    · intro maxB hES hInv hBun
      rcases hInvN hInv with ⟨hInvF, hRespF⟩
      rcases hMkHPC hES hInv hBun with ⟨hHPC, hSigC⟩
      refine ⟨hInvF, hRespF, ?_⟩
      have hComb := postKosk_cost_le (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
        hcPre hR1C hR2C hHPC hSigC
        (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _)
        (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
          (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
      simpa only [FCost.add_zero_left, FCost.add_assoc] using hComb
  | true =>
    refine EvalOk.ifTrue_true (by simp only [he6, Function.update_apply, ↓reduceIte]) ?_
    have h610 : e6 10 = .bytes bundle.pqspkB := by
      rw [h6Env 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10]
    have h620 : e6 20 = .bytes kemSeed := by
      rw [he6]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [h5Pres 20 (by decide) (by decide) (by decide) (by decide), he4, he3]
      simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    refine evalOk_seq_post (eval_call_prim (oracleSem := oracleSem) hO hC cfg S b
      (.kemEncaps bundle.pqspkB kemSeed) hFuel1 rfl
      (by simp only [List.map_cons, List.map_nil, primQueryArgs, h610, h620])) ?_
    intro kemRes e7 cKem0 ⟨he7, hKemSupp, hqKem0, hCKem0⟩
    have hTagKem := eval_optIsSome_prefix bytesPairToFVal kemRes 22 21 15 13 initAfterKemStmt (e := e7)
      (by simp only [he7, Function.update_apply, ↓reduceIte, primAnsToFVal])
      (by rw [he7]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h6Env 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13])
      (by decide)
    refine EvalOk.peel_prefix hTagKem ?_
    dsimp only [initAfterKemStmt]
    cases kemRes with
    | none =>
      refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_none]) ?_
      refine (eval_mkGdhNone_ok (oracleSem := oracleSem) cfg S b vs hSt (by decide) (by decide)
        (by decide) (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, he7, h60])).conseq rfl ?_
      intro res eF cN ⟨heF0, hStF, hInvN, hcN⟩
      refine ⟨heF0, hStF, ?_, ?_⟩
      · simp only [fcost_add_q, Nat.zero_add, Nat.add_assoc]
        have h3 := Nat.add_le_add hQZero1 (Nat.add_le_add hqKem0 hcN.1)
        simp only [fcost_add_q, Nat.add_zero, Nat.add_assoc] at h3
        refine Nat.le_trans h3 (by
          calc 2 * mOn + 2 + 1 = 2 * mOn + 3 := rfl
            _ ≤ 15 * mOn + 13 := Nat.add_le_add (Nat.mul_le_mul_right mOn (by decide)) (by decide)
            _ ≤ 4 * mOff + (15 * mOn + 13) := Nat.le_add_left _ _
            _ = 4 * mOff + 15 * mOn + 13 := by ac_rfl)
      · intro maxB hES hInv hBun
        rcases hInvN hInv with ⟨hInvF, hRespF⟩
        rcases hMkHPC hES hInv hBun with ⟨hHPC, hSigC⟩
        refine ⟨hInvF, hRespF, ?_⟩
        have hKemC0 := hCKem0 hInv.maxBGe (primCap_kemEncaps_le hBun.2.2.2.2.1
          (len32_le_maxB (Nat.le_of_eq hSeedLen) hInv.maxBGe))
        have hKemC : CostLe (cKem0 + ({ steps := 2, heap := 4 } + { steps := 1 })) 1
            (primUnitStep (cS + 2) maxB + 12) (primUnitBulk cB maxB)
            (primUnitHeap (cH + 3) maxB + 6) :=
          (hKemC0.add (⟨by decide, by decide, by decide, by decide⟩ :
            CostLe ({ steps := 2, heap := 4 } + { steps := 1 }) 0 3 0 4)).mono (by rw [Nat.add_zero])
            (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _)
            (by rw [Nat.add_zero]) (Nat.add_le_add_left (by decide) _)
        have hComb := postKosk_cost_le (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
          hcPre hR1C hR2C hHPC hSigC hKemC
          (costLe_zero_any _ _ _ _)
          (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
            (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
        simpa only [FCost.add_zero_left, FCost.add_assoc] using hComb
    | some p =>
      rcases p with ⟨ss, kemCt⟩
      refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_some]) ?_
      have hUnpKem : evalPurePrefix 3 (seqList [
            .getPay 21 21, .getField 20 21 0, .getField 21 21 1,
            .call 22 (cryptoBaseId + idPrimX25519Base) [19],
            .ifTrue 18 (seqList [.constBytesLit 19 [], .getField 16 0 15, .getField 22 16 0]) .skip,
            .mkTuple 16 [2, 17, 4, 19, 22, 20, 21, 12, 23],
            .call 0 idGdhInitFinish [0, 1, 16]])
          (Function.update (Function.update e7 22 (.nat 1)) 15 (.bool true)) {} =
          some (.seq (.call 22 (cryptoBaseId + idPrimX25519Base) [19])
            (.seq (.ifTrue 18 (seqList [.constBytesLit 19 [], .getField 16 0 15, .getField 22 16 0]) .skip)
              (.seq (.mkTuple 16 [2, 17, 4, 19, 22, 20, 21, 12, 23])
                (.call 0 idGdhInitFinish [0, 1, 16]))),
            Function.update (Function.update (Function.update
              (Function.update (Function.update e7 22 (.nat 1)) 15 (.bool true))
              21 (bytesPairToFVal (ss, kemCt))) 20 (.bytes ss)) 21 (.bytes kemCt),
            { steps := 3 }) := by
        have h721 : e7 21 = optToFVal bytesPairToFVal (some (ss, kemCt)) := by
          simp only [he7, Function.update_apply, ↓reduceIte, primAnsToFVal]
        rw [env_patch (e := Function.update (Function.update e7 22 (.nat 1)) 15 (.bool true)) rfl
          (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h721] :
            Function.update (Function.update e7 22 (.nat 1)) 15 (.bool true) 21 =
              optToFVal bytesPairToFVal (some (ss, kemCt)))]
        rfl
      refine EvalOk.peel_prefix (by simpa only [Option.isSome_some, ↓reduceIte] using hUnpKem) ?_
      have h719 : e7 19 = .bytes ekASk0 := by
        rw [he7]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        rw [he6]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        rw [h5Pres 19 (by decide) (by decide) (by decide) (by decide), he4, he3, he2]
        simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      refine evalOk_seq_post (eval_call_prim (oracleSem := oracleSem) hO hC cfg S b
        (.x25519Base ekASk0) hFuel1 rfl
        (by simp only [List.map_cons, List.map_nil, primQueryArgs, Function.update_apply,
              Nat.reduceEqDiff, ↓reduceIte, h719])) ?_
      intro ekAPk0 e8 cX0 ⟨he8, hXSupp, hqX0, hCX0⟩
      let isEmb := isEmbedEphFn cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b) vs hasOpk
      have hEnv1 : ∀ v, v ≠ 12 → v ≠ 15 → v ≠ 18 → v ≠ 19 → v ≠ 20 → v ≠ 21 → v ≠ 22 → v ≠ 23 →
          e8 v = env v := fun v h12 h15 h18 h19 h20 h21 h22 h23 => by
        rw [he8]; simp only [Function.update_apply, h22, h21, h20, h15, ↓reduceIte]
        rw [he7]; simp only [Function.update_apply, h21, ↓reduceIte]
        exact h6Env v h12 h15 h18 h19 h20 h21 h22 h23
      have hAt : ∀ v, v ≤ 11 → e8 v = env v := fun v hv => hEnv1 v
        (fun h => by subst h; exact absurd hv (by decide)) (fun h => by subst h; exact absurd hv (by decide))
        (fun h => by subst h; exact absurd hv (by decide)) (fun h => by subst h; exact absurd hv (by decide))
        (fun h => by subst h; exact absurd hv (by decide)) (fun h => by subst h; exact absurd hv (by decide))
        (fun h => by subst h; exact absurd hv (by decide)) (fun h => by subst h; exact absurd hv (by decide))
      rcases eval_packInitFinish_prefix vs hasOpk sid u' pe bundle isEmb ekASk0 ekAPk0 ss kemCt isHonest fresh
        (e8 := e8) (by rw [hAt 0 (by decide), h0]) (by rw [hAt 1 (by decide), h1])
        (by rw [hAt 2 (by decide), h2]) (by rw [hAt 4 (by decide), h4])
        (by rw [he8]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [he7, he6]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h512, isHonest])
        (by rw [hEnv1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h17])
        (by rw [he8]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [he7, he6]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h5Pres 18 (by decide) (by decide) (by decide) (by decide), he4, he3, he2]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h118, isEmb])
        (by rw [he8]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h719])
        (by simp only [he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
        (by simp only [he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
        (by simp only [he8, Function.update_apply, ↓reduceIte, primAnsToFVal])
        (by rw [he8]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [he7, he6]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; cases peer? <;> exact h523) with
        ⟨e9, cPk, hPack, h90, h91, h916, hcPk⟩
      refine EvalOk.peel_prefix hPack ?_
      let ekASk := if isEmb then ([] : Bytes) else ekASk0
      let ekAPk := if isEmb then vs.U else ekAPk0
      have hPairEq : (if isEmb then ([], vs.U) else (ekASk0, ekAPk0)) = (ekASk, ekAPk) := by
        simp only [ekASk, ekAPk]; split <;> rfl
      rw [hPairEq]; dsimp only
      rw [hFuelEq]
      refine EvalOk.call (gdhFProg_get_initFinish cfg S b) rfl ?_
      have hArgs : [0, 1, 16].map e9 =
          [gdhVMStateToFVal vs, .bool hasOpk,
           .tuple [sessionIdToFVal sid, prinEntryToFVal u' pe, preKeyBundleToFVal bundle,
             .bytes ekASk, .bytes ekAPk, .bytes ss, .bytes kemCt, .bool isHonest, .bool fresh]] := by
        simp only [List.map_cons, List.map_nil, h90, h91, h916, ekASk, ekAPk]
      rw [hArgs]
      refine (eval_gdhInitFinishFn (oracleSem := oracleSem) hO hC cfg S b vs hasOpk sid u' pe
        bundle ekASk ekAPk ss kemCt isHonest fresh hSidSend hNoSid hSt hFuelFin).conseq rfl ?_
      intro res eF cFin0 ⟨heF0, hStF, hqFin0, hInvFin⟩
      refine ⟨by simp only [Function.update_apply, ↓reduceIte, heF0], hStF, ?_, ?_⟩
      · simp only [fcost_add_q, Nat.zero_add, Nat.add_assoc]
        have hSum := Nat.add_le_add hQZero1 (Nat.add_le_add hqKem0
          (Nat.add_le_add hqX0 (Nat.add_le_add hcPk.1 hqFin0)))
        simp only [fcost_add_q, Nat.zero_add, Nat.add_assoc] at hSum
        exact Nat.le_trans hSum (NExpr.le_of_check [mOn, mOff]
          (2 * nv 0 + (2 + (1 + (1 + (4 * nv 1 + (13 * nv 0 + 9))))))
          (4 * nv 1 + (15 * nv 0 + 13)) (by decide))
      · intro maxB hES hInv hBun
        have hEkSLe : ekASk.length ≤ maxB := by
          cases hEmb : isEmb
          · simpa only [ekASk, hEmb, Bool.false_eq_true, ↓reduceIte] using
              len32_le_maxB (Nat.le_of_eq hEkLen) hInv.maxBGe
          · simpa only [ekASk, hEmb, ↓reduceIte, List.length_nil] using Nat.zero_le maxB
        have hEkPLe : ekAPk.length ≤ maxB := by
          cases hEmb : isEmb
          · simpa only [ekAPk, hEmb, Bool.false_eq_true, ↓reduceIte] using
              len14_le_maxB (shortAns_x25519Base_len (hES _ _ hXSupp)) hInv.maxBGe
          · simpa only [ekAPk, hEmb, ↓reduceIte] using hInv.uvBytes.1
        have hKemLen := shortAns_kemEncaps_len (hES _ _ hKemSupp)
        have hPeB := hInv.prinBytes (u', pe) hPeMem
        rcases hInvFin hES hInv hBun hPeB.1 hPeB.2 hEkSLe hEkPLe
          (len14_le_maxB hKemLen.1 hInv.maxBGe) (len14_le_maxB hKemLen.2 hInv.maxBGe) with
          ⟨hInvF, hRespF, hCFin0⟩
        rcases hMkHPC hES hInv hBun with ⟨hHPC, hSigC⟩
        refine ⟨hInvF, hRespF, ?_⟩
        have hKemC0 := hCKem0 hInv.maxBGe (primCap_kemEncaps_le hBun.2.2.2.2.1
          (len32_le_maxB (Nat.le_of_eq hSeedLen) hInv.maxBGe))
        have hKemC : CostLe (cKem0 + ({ steps := 2, heap := 4 } + ({ steps := 1 } + { steps := 3 }))) 1
            (primUnitStep (cS + 2) maxB + 12) (primUnitBulk cB maxB)
            (primUnitHeap (cH + 3) maxB + 6) :=
          (hKemC0.add (⟨by decide, by decide, by decide, by decide⟩ :
            CostLe ({ steps := 2, heap := 4 } + ({ steps := 1 } + { steps := 3 })) 0 6 0 4)).mono
            (by rw [Nat.add_zero]) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _)
            (by rw [Nat.add_zero]) (Nat.add_le_add_left (by decide) _)
        have hXC0 := hCX0 hInv.maxBGe (primCap_x25519Base_le
          (len32_le_maxB (Nat.le_of_eq hEkLen) hInv.maxBGe))
        have hXC : CostLe (cX0 + cPk) 1 (primUnitStep (cS + 2) maxB + 24) (primUnitBulk cB maxB)
            (primUnitHeap (cH + 3) maxB + 20) :=
          (hXC0.add hcPk).mono (by rw [Nat.add_zero])
            (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _)
            (by rw [Nat.add_zero]) (Nat.add_le_add_left (by decide) _)
        have hFinC := (CostLe.add_call (k := 5) hCFin0).mono (Nat.le_refl _)
          (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)
        have hComb := postKosk_cost_le hcPre hR1C hR2C hHPC hSigC hKemC hXC hFinC
        simpa only [FCost.add_assoc, List.length_cons, List.length_nil] using hComb

private theorem initHandshake_cost_combine {cPre cSess cPrin cKosk cPost : FCost}
    {mOn mOff maxB cS cB cH : Nat}
    (hPre : CostLe cPre 0 24 0 20)
    (hSess : CostLe cSess 0 (40 * mOn + 24) 0 (32 * mOn + 20))
    (hPrin : CostLe cPrin 0 (10 * mOn + 28) 0 (12 * mOn + 20))
    (hKosk : CostLe cKosk (6 * mOn + 3)
      ((12 * mOn + 6) * primUnitStep (cS + 2) maxB + 240 * mOn + 312)
      ((12 * mOn + 6) * primUnitBulk cB maxB + 6 * mOn * maxB + 3 * maxB)
      ((12 * mOn + 6) * primUnitHeap (cH + 3) maxB + 240 * mOn + 300))
    (hPost : CostLe cPost (4 * mOff + 15 * mOn + 13)
      ((11 * mOn + 13) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 142 * mOn + 820)
      ((11 * mOn + 13) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 10 * mOn * maxB + 3 * maxB + 96)
      ((11 * mOn + 13) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 138 * mOn + 2 * maxB + 900)) :
    CostLe (cPre + (cSess + (cPrin + (cKosk + cPost))))
      (4 * mOff + 21 * mOn + 16)
      ((23 * mOn + 19) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 440 * mOn + 1400)
      ((23 * mOn + 19) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 16 * mOn * maxB + 6 * maxB + 96)
      ((23 * mOn + 19) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 430 * mOn + 2 * maxB + 1500) :=
  (hPre.add (hSess.add (hPrin.add (hKosk.add hPost)))).poly_mono
    [mOn, mOff, maxB, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := 0 + (0 + (0 + ((6 * nv 0 + 3) + (4 * nv 1 + 15 * nv 0 + 13)))))
    (q2 := 4 * nv 1 + 21 * nv 0 + 16)
    (s1 := 24 + ((40 * nv 0 + 24) + ((10 * nv 0 + 28) + (((12 * nv 0 + 6) * nv 6 + 240 * nv 0 + 312) +
      ((11 * nv 0 + 13) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 142 * nv 0 + 820)))))
    (s2 := (23 * nv 0 + 19) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 440 * nv 0 + 1400)
    (b1 := 0 + (0 + (0 + (((12 * nv 0 + 6) * nv 7 + 6 * nv 0 * nv 2 + 3 * nv 2) +
      ((11 * nv 0 + 13) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 10 * nv 0 * nv 2 + 3 * nv 2 + 96)))))
    (b2 := (23 * nv 0 + 19) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 16 * nv 0 * nv 2 + 6 * nv 2 + 96)
    (h1 := 20 + ((32 * nv 0 + 20) + ((12 * nv 0 + 20) + (((12 * nv 0 + 6) * nv 8 + 240 * nv 0 + 300) +
      ((11 * nv 0 + 13) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 138 * nv 0 + 2 * nv 2 + 900)))))
    (h2 := (23 * nv 0 + 19) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 430 * nv 0 + 2 * nv 2 + 1500)

private def initAfterPrinStmt (dhFlag opkMode : Bool) (ephIdxEff : Nat) : FStmt :=
  .ifTrue 15 (seqList [.getPay 17 17, .getField 18 0 2, .getField 19 0 3, .getField 20 0 10,
    .call 15 idGdhKoskBundleOk [16, 18, 19, 20, 4],
    .ifTrue 15 (initPostKoskStmt dhFlag opkMode ephIdxEff) (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)

private def initAfterSessStmt (dhFlag opkMode : Bool) (ephIdxEff : Nat) : FStmt :=
  .ifTrue 15 (.seq (.getField 16 0 1) (.seq (.call 17 idGdhFindPrinById [16, 3])
    (.seq (.getTag 12 17) (.seq (.natOp 15 .eq 12 13) (initAfterPrinStmt dhFlag opkMode ephIdxEff))))) (mkGdhNone 0 0 22 23)

private def initAfterOpkStmt (dhFlag opkMode : Bool) (ephIdxEff : Nat) : FStmt :=
  .ifTrue 15 (.seq (.getField 16 0 4) (.seq (.call 17 idGdhFindSessBySid [16, 2])
    (.seq (.getTag 12 17) (.seq (.natOp 15 .eq 12 14) (initAfterSessStmt dhFlag opkMode ephIdxEff))))) (mkGdhNone 0 0 22 23)

private theorem eval_initHandshake_pre16 (dhFlag opkMode : Bool) (ephIdxEff : Nat) {S : Setup}
    (vs : GdhVMState S) (hasOpk : Bool) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) :
    ∃ e1 c1, evalPurePrefix 16 (gdhHandleInitiateFn dhFlag opkMode ephIdxEff).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool hasOpk, sessionIdToFVal sid, .nat u.val,
        preKeyBundleToFVal bundle]) {} =
      some (initAfterOpkStmt dhFlag opkMode ephIdxEff, e1, c1) ∧
      e1 0 = gdhVMStateToFVal vs ∧ e1 1 = .bool hasOpk ∧ e1 2 = sessionIdToFVal sid ∧
      e1 3 = .nat u.val ∧ e1 4 = preKeyBundleToFVal bundle ∧ e1 5 = .bytes bundle.ikB ∧
      e1 7 = .bytes bundle.spkB ∧ e1 8 = .bytes bundle.spkSig ∧
      e1 10 = .bytes bundle.pqspkB ∧ e1 11 = .bytes bundle.pqspkSig ∧
      e1 13 = .nat 1 ∧ e1 14 = .nat 0 ∧
      e1 15 = .bool (hasOpk == bundle.opkB?.isSome) ∧ CostLe c1 0 18 0 10 := by
  rcases bundle with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  cases opkB? <;> cases hasOpk <;>
    exact ⟨_, { steps := 17, heap := 8 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- Exact evaluation theorem for `gdhHandleInitiateFn` (`70`). -/
theorem eval_gdhHandleInitiateFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (hasOpk : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (hSidSend : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hFuel : mOff + mOn + 5 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (gdhHandleInitiateFn cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b)).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool hasOpk, sessionIdToFVal sid, .nat u.val,
        preKeyBundleToFVal bundle])
      (gdhHandleInitiateSpec emitPrim emitDdh cfg b vs hasOpk sid u bundle)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ c.q ≤ 4 * mOff + 21 * mOn + 16 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          bundleBytesLe maxB bundle →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c (4 * mOff + 21 * mOn + 16)
            ((23 * mOn + 19) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 440 * mOn + 1400)
            ((23 * mOn + 19) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 16 * mOn * maxB + 6 * maxB + 96)
            ((23 * mOn + 19) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 430 * mOn + 2 * maxB + 1500))) := by
  have hFuelOn4 : mOn + 4 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add (Nat.le_add_left mOn mOff) (by decide : 4 ≤ 5)) hFuel
  have hFuelSess : vs.stA.st1.sim.base.sessions.length + 2 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add hSt.sessLen (by decide : 2 ≤ 4)) hFuelOn4
  have hFuelPrin : vs.stA.st1.sim.base.principals.length + 1 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add hSt.prinLen (by decide : 1 ≤ 4)) hFuelOn4
  rcases eval_initHandshake_pre16 cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b) vs hasOpk sid u bundle with
    ⟨e1, cPre, hPre16, h10, h11, h12, h13, h14, h15, h17, h18, h110, h111, h113, h114, h115, hcPre⟩
  refine EvalOk.peel_prefix hPre16 ?_
  dsimp only [initAfterOpkStmt, gdhHandleInitiateSpec]
  have hZeroPre : CostLe (cPre + { steps := 1 }) 0 24 0 20 :=
    (hcPre.add CostLe.of_step1).mono (by decide) (by decide) (by decide) (by decide)
  have closeNone : ∀ {e0 : FEnv} {cAcc : FCost}, e0 0 = gdhVMStateToFVal vs →
      cAcc.q ≤ 4 * mOff + 21 * mOn + 16 →
      (∀ {maxB}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
        ∀ {cN}, CostLe cN 0 6 0 12 →
        CostLe (cAcc + cN) (4 * mOff + 21 * mOn + 16)
          ((23 * mOn + 19) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 440 * mOn + 1400)
          ((23 * mOn + 19) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 16 * mOn * maxB + 6 * maxB + 96)
          ((23 * mOn + 19) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 430 * mOn + 2 * maxB + 1500)) →
      EvalOk oracleSem (gdhFProg cfg S b) fuel (mkGdhNone 0 0 22 23) e0 (pure (.noneResp, vs))
        (fun res e' cN =>
          e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
          GdhVMStructInv S (mOn + 1) mOff res.2 ∧ (cAcc + cN).q ≤ 4 * mOff + 21 * mOn + 16 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
            GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
            CostLe (cAcc + cN) (4 * mOff + 21 * mOn + 16)
              ((23 * mOn + 19) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 440 * mOn + 1400)
              ((23 * mOn + 19) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 16 * mOn * maxB + 6 * maxB + 96)
              ((23 * mOn + 19) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 430 * mOn + 2 * maxB + 1500))) := by
    intro e0 cAcc he0 hqAcc hCAcc
    refine (eval_mkGdhNone_ok (oracleSem := oracleSem) cfg S b vs hSt (by decide) (by decide)
      (by decide) he0).conseq rfl ?_
    intro res eF cN ⟨heF0, hStF, hInvN, hcN⟩
    refine ⟨heF0, hStF, by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcN.1, Nat.add_zero]; exact hqAcc, ?_⟩
    intro maxB hES hInv hBun
    rcases hInvN hInv with ⟨hInvF, hRespF⟩
    exact ⟨hInvF, hRespF, hCAcc hES hInv hBun hcN⟩
  cases hOpkMatch : (hasOpk == bundle.opkB?.isSome) with
  | false =>
    rw [hOpkMatch] at h115
    refine EvalOk.ifTrue_false h115 ?_
    refine (closeNone (cAcc := cPre + { steps := 1 }) h10
      (by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcPre.1]; exact Nat.zero_le _)
      (fun {_} _ _ _ {_} hcN => by
        simpa only [FCost.add_zero_left, FCost.add_assoc] using
          initHandshake_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
            hZeroPre (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _)
            (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
              (Nat.le_trans (by decide) (Nat.le_add_left _ _))))).conseq rfl ?_
    intro res eF cN h; simpa only [FCost.add_assoc] using h
  | true =>
    rw [hOpkMatch] at h115
    refine EvalOk.ifTrue_true h115 ?_
    have hGetSess : evalPureBlock (.getField 16 0 4) e1 =
        some (Function.update e1 16 (.list (vs.stA.st1.sim.base.sessions.map initSessToFVal)),
          { steps := 1 }) := by rw [env_patch rfl h10]; rfl
    refine EvalOk.seq_pureBlock hGetSess ?_
    rcases eval_call_findInitSess_gdh (oracleSem := oracleSem) cfg S b
      (dst := 17) (vSs := 16) (vSid := 2) (sid := sid)
      (env := Function.update e1 16 (.list (vs.stA.st1.sim.base.sessions.map initSessToFVal)))
      hFuelSess (by simp only [Function.update_apply, ↓reduceIte])
      (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h12]) with ⟨cSess0, hEvSess, hcSess0⟩
    refine evalOk_seq_pureStmt hEvSess ?_
    let sFind := vs.stA.st1.sim.base.sessions.find? (fun s => s.sid == sid)
    let e2 := Function.update (Function.update e1 16
      (.list (vs.stA.st1.sim.base.sessions.map initSessToFVal))) 17 (optToFVal initSessToFVal sFind)
    have hTagSess := eval_optIsNone_prefix initSessToFVal sFind 12 17 15 14
      (initAfterSessStmt cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b)) (e := e2)
      (by simp only [e2, Function.update_apply, ↓reduceIte])
      (by simp only [e2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h114]) (by decide)
    refine EvalOk.peel_prefix hTagSess ?_
    dsimp only [initAfterSessStmt]
    have hSessC : CostLe ({ steps := 1 } + (cSess0 + ({ steps := 2, heap := 4 } + { steps := 1 })))
        0 (40 * mOn + 24) 0 (32 * mOn + 20) := by
      have h1 := hcSess0.mono (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hSt.sessLen) 14)
        (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hSt.sessLen) 12)
      refine (CostLe.of_step1.add (h1.add (⟨by decide, by decide, by decide, by decide⟩ :
        CostLe ({ steps := 2, heap := 4 } + { steps := 1 }) 0 3 0 4))).mono (Nat.le_refl _) ?_ (Nat.le_refl _) ?_
      · rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
      · rw [Nat.zero_add, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
    cases hSEq : sFind with
    | some _ =>
      simp only [hSEq, sFind]
      refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Option.isNone_some]) ?_
      refine (closeNone (cAcc := (cPre + { steps := 1 }) + ({ steps := 1 } + (cSess0 + ({ steps := 2, heap := 4 } + { steps := 1 }))))
        (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, e2, h10])
        (by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcPre.1, Nat.eq_zero_of_le_zero hcSess0.1]; exact Nat.zero_le _)
        (fun {_} _ _ _ {_} hcN => by
          simpa only [FCost.add_zero_left, FCost.add_assoc] using
            initHandshake_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
              hZeroPre hSessC (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _)
              (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                (Nat.le_trans (by decide) (Nat.le_add_left _ _))))).conseq rfl ?_
      intro res eF cN h; simpa only [FCost.add_assoc] using h
    | none =>
      simp only [hSEq, sFind]
      refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Option.isNone_none]) ?_
      let e3 := Function.update (Function.update e2 12 (.nat 0)) 15 (.bool true)
      have hGetPrin : evalPureBlock (.getField 16 0 1) e3 =
          some (Function.update e3 16 (.list (vs.stA.st1.sim.base.principals.map fun e => prinEntryToFVal e.1 e.2)), { steps := 1 }) := by
        have h30 : e3 0 = gdhVMStateToFVal vs := by simp only [e3, e2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h10]
        rw [env_patch rfl h30]; rfl
      refine EvalOk.seq_pureBlock (by simpa only [Option.isSome_none, Option.isNone_none, Bool.false_eq_true, ↓reduceIte] using hGetPrin) ?_
      rcases eval_call_findPrinById_gdh (oracleSem := oracleSem) cfg S b
        (dst := 17) (vPs := 16) (vU := 3) (u := u.val)
        (env := Function.update e3 16 (.list (vs.stA.st1.sim.base.principals.map fun e => prinEntryToFVal e.1 e.2)))
        hFuelPrin (by simp only [Function.update_apply, ↓reduceIte])
        (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, e3, e2, h13]) with ⟨cPrin0, hEvPrin, hcPrin0⟩
      refine evalOk_seq_pureStmt hEvPrin ?_
      let pFind := vs.stA.st1.sim.base.principals.find? (fun p => p.1 == u.val)
      let e4 := Function.update (Function.update e3 16
        (.list (vs.stA.st1.sim.base.principals.map fun e => prinEntryToFVal e.1 e.2)))
        17 (optToFVal (fun e => prinEntryToFVal e.1 e.2) pFind)
      have hTagPrin := eval_optIsSome_prefix (fun e => prinEntryToFVal e.1 e.2) pFind 12 17 15 13
        (initAfterPrinStmt cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b)) (e := e4)
        (by simp only [e4, Function.update_apply, ↓reduceIte])
        (by simp only [e4, e3, e2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h113]) (by decide)
      refine EvalOk.peel_prefix hTagPrin ?_
      dsimp only [initAfterPrinStmt]
      have hPrinBase := hcPrin0.mono (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 14)
        (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)
      cases hPEq : pFind with
      | none =>
        simp only [hPEq, pFind]
        refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_none]) ?_
        have hP2 : CostLe ({ steps := 1 } + (cPrin0 + ({ steps := 2, heap := 4 } + { steps := 1 })))
            0 (10 * mOn + 28) 0 (12 * mOn + 20) := by
          refine (CostLe.of_step1.add (hPrinBase.add (⟨by decide, by decide, by decide, by decide⟩ :
            CostLe ({ steps := 2, heap := 4 } + { steps := 1 }) 0 3 0 4))).mono (Nat.le_refl _) ?_ (Nat.le_refl _) ?_
          · rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
          · rw [Nat.zero_add, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
        refine (closeNone (cAcc := (cPre + { steps := 1 }) + (({ steps := 1 } + (cSess0 + ({ steps := 2, heap := 4 } + { steps := 1 }))) + ({ steps := 1 } + (cPrin0 + ({ steps := 2, heap := 4 } + { steps := 1 })))))
          (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, e4, e3, e2, h10])
          (by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcPre.1, Nat.eq_zero_of_le_zero hcSess0.1, Nat.eq_zero_of_le_zero hcPrin0.1]; exact Nat.zero_le _)
          (fun {_} _ _ _ {_} hcN => by
            simpa only [FCost.add_zero_left, FCost.add_assoc] using
              initHandshake_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
                hZeroPre hSessC hP2 (costLe_zero_any _ _ _ _)
                (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                  (Nat.le_trans (by decide) (Nat.le_add_left _ _))))).conseq rfl ?_
        intro res eF cN h; simpa only [FCost.add_assoc] using h
      | some p =>
        rcases p with ⟨u', pe⟩
        have hPeMem : (u', pe) ∈ vs.stA.st1.sim.base.principals := List.mem_of_find?_eq_some hPEq
        simp only [hPEq, pFind]
        refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_some]) ?_
        have h417 : e4 17 = optToFVal (fun e => prinEntryToFVal e.1 e.2) (some (u', pe)) := by
          simp only [e4, Function.update_apply, ↓reduceIte, hPEq]
        have h40 : e4 0 = gdhVMStateToFVal vs := by
          simp only [e4, e3, e2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h10]
        have hPrepKosk : evalPurePrefix 4 (seqList [
              .getPay 17 17, .getField 18 0 2, .getField 19 0 3, .getField 20 0 10,
              .call 15 idGdhKoskBundleOk [16, 18, 19, 20, 4],
              .ifTrue 15 (initPostKoskStmt cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b)) (mkGdhNone 0 0 22 23)])
            (Function.update (Function.update e4 12 (.nat 1)) 15 (.bool true)) {} =
            some (.seq (.call 15 idGdhKoskBundleOk [16, 18, 19, 20, 4])
              (.ifTrue 15 (initPostKoskStmt cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b)) (mkGdhNone 0 0 22 23)),
              Function.update (Function.update (Function.update (Function.update
                (Function.update (Function.update e4 12 (.nat 1)) 15 (.bool true))
                17 (prinEntryToFVal u' pe))
                18 (.list (vs.stA.st1.sim.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2)))
                19 (.list (vs.stA.st1.sim.base.opkEntries.map fun e => opkEntryToFVal e.1 e.2)))
                20 (.list (vs.stA.st1.sim.advKeyPows.map bytesPairToFVal)), { steps := 4 }) := by
          simp only [seqList, evalPurePrefix, evalPureBlock, evalPureAtom, h417, h40, optToFVal,
            gdhVMStateToFVal, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, HAdd.hAdd, Add.add, FCost.add]
        refine EvalOk.peel_prefix (by simpa only [Option.isSome_some, ↓reduceIte] using hPrepKosk) ?_
        have hPrinC : CostLe ({ steps := 1 } + (cPrin0 + ({ steps := 2, heap := 4 } + ({ steps := 1 } + { steps := 4 }))))
            0 (10 * mOn + 28) 0 (12 * mOn + 20) := by
          refine (CostLe.of_step1.add (hPrinBase.add (⟨by decide, by decide, by decide, by decide⟩ :
            CostLe ({ steps := 2, heap := 4 } + ({ steps := 1 } + { steps := 4 })) 0 7 0 4))).mono (Nat.le_refl _) ?_ (Nat.le_refl _) ?_
          · rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
          · rw [Nat.zero_add, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
        refine evalOk_seq_post (eval_call_koskBundleOk_gdh (oracleSem := oracleSem) hO hC cfg S b
          hSt.prinLen hSt.spkLen hSt.opkLen hSt.advPowsLen hFuelOn4
          (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, e4])
          (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
          (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
          (by simp only [Function.update_apply, ↓reduceIte])
          (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, e4, e3, e2, h14])) ?_
        intro koskOk e5 cKosk ⟨he5, hqKosk, hCKosk⟩
        have h5E1 : ∀ v, v ≤ 11 → e5 v = e1 v := fun v hv => by
          have hNe : ∀ k, 12 ≤ k → v ≠ k := fun k hk h => by subst h; exact absurd (Nat.le_trans hk hv) (by decide)
          simp only [he5, e4, e3, e2, Function.update_apply, hNe 12 (by decide), hNe 15 (by decide),
            hNe 16 (by decide), hNe 17 (by decide), hNe 18 (by decide), hNe 19 (by decide),
            hNe 20 (by decide), ↓reduceIte]
        have hMkKC : ∀ {maxB}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
            CostLe (cKosk + { steps := 1 }) (6 * mOn + 3)
              ((12 * mOn + 6) * primUnitStep (cS + 2) maxB + 240 * mOn + 312)
              ((12 * mOn + 6) * primUnitBulk cB maxB + 6 * mOn * maxB + 3 * maxB)
              ((12 * mOn + 6) * primUnitHeap (cH + 3) maxB + 240 * mOn + 300) := fun hES hInv hBun =>
          ((hCKosk hES hInv.maxBGe hBun (fun e he => (hInv.prinBytes e he).2)
            (fun e he => (hInv.spkBytes e he).2.1) (fun e he => (hInv.opkBytes e he).2)).add
            CostLe.of_step1).mono (by rw [Nat.add_zero])
            (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _)
            (by rw [Nat.add_zero]) (by rw [Nat.add_zero])
        cases koskOk with
        | false =>
          refine EvalOk.ifTrue_false (by simp only [he5, Function.update_apply, ↓reduceIte]) ?_
          refine (closeNone (cAcc := (cPre + { steps := 1 }) + (({ steps := 1 } + (cSess0 + ({ steps := 2, heap := 4 } + { steps := 1 }))) + (({ steps := 1 } + (cPrin0 + ({ steps := 2, heap := 4 } + ({ steps := 1 } + { steps := 4 })))) + (cKosk + { steps := 1 }))))
            (by rw [h5E1 0 (by decide), h10])
            (by
              simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcPre.1, Nat.eq_zero_of_le_zero hcSess0.1,
                Nat.eq_zero_of_le_zero hcPrin0.1, Nat.zero_add, Nat.add_zero]
              exact Nat.le_trans hqKosk (by
                calc 6 * mOn + 3 ≤ 21 * mOn + 16 := Nat.add_le_add (Nat.mul_le_mul_right mOn (by decide)) (by decide)
                  _ ≤ 4 * mOff + (21 * mOn + 16) := Nat.le_add_left _ _
                  _ = 4 * mOff + 21 * mOn + 16 := by ac_rfl))
            (fun {_} hES hInv hBun {_} hcN => by
              simpa only [FCost.add_assoc] using
                initHandshake_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
                  hZeroPre hSessC hPrinC (hMkKC hES hInv hBun)
                  (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                    (Nat.le_trans (by decide) (Nat.le_add_left _ _))))).conseq rfl ?_
          intro res eF cN h; simpa only [FCost.add_assoc] using h
        | true =>
          refine EvalOk.ifTrue_true (by simp only [he5, Function.update_apply, ↓reduceIte]) ?_
          refine (eval_initHandshake_postKosk (oracleSem := oracleSem) hO hC cfg S b vs hasOpk
            sid u' pe bundle hSidSend hSEq hPeMem hSt hFuel
            (by rw [h5E1 0 (by decide), h10]) (by rw [h5E1 1 (by decide), h11])
            (by rw [h5E1 2 (by decide), h12]) (by rw [h5E1 4 (by decide), h14])
            (by rw [h5E1 5 (by decide), h15]) (by rw [h5E1 7 (by decide), h17])
            (by rw [h5E1 8 (by decide), h18]) (by rw [h5E1 10 (by decide), h110])
            (by rw [h5E1 11 (by decide), h111])
            (by simp only [he5, e4, e3, e2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h113])
            (by simp only [he5, e4, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
            (by simp only [he5, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])).conseq rfl ?_
          intro res eF cPost ⟨heF0, hStF, hqPost, hInvPost⟩
          refine ⟨heF0, hStF, ?_, ?_⟩
          · simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcPre.1, Nat.eq_zero_of_le_zero hcSess0.1,
              Nat.eq_zero_of_le_zero hcPrin0.1, Nat.zero_add]
            exact Nat.le_trans (Nat.add_le_add hqKosk hqPost) (NExpr.le_of_check [mOn, mOff]
              (6 * nv 0 + 3 + (4 * nv 1 + 15 * nv 0 + 13)) (4 * nv 1 + 21 * nv 0 + 16) (by decide))
          · intro maxB hES hInv hBun
            rcases hInvPost hES hInv hBun with ⟨hInvF, hRespF, hCPost⟩
            exact ⟨hInvF, hRespF, by
              simpa only [FCost.add_assoc] using
                initHandshake_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
                  hZeroPre hSessC hPrinC (hMkKC hES hInv hBun) hCPost⟩

end InitHandshake

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake
