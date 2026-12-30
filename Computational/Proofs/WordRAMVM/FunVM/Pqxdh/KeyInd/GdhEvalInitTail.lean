/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers

/-! # Pure `FunVM` Shared Handshake Call Wrappers & `gdhInitFinishFn` Tail

Provides shared `computePos` / `lookupSpkSk` call wrappers (reused by both `Initiate` and `Accept`)
and the tail evaluation theorem `eval_initFinishTail` for `gdhInitFinishFn` (`69`).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail

open _root_.SignalPqxdh (Bytes DRKey HandshakeHdr KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndResponse PreKeyBundleInput PrimQuery DdhQuery SigQuery PrincipalEntry
  QueryBudget SessionId Setup SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FStmt FVal FVar OracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal drKeyToFVal
  idSampleDRKey96 optToFVal sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId handshakeHdrToFVal
  keyIndRespToFVal preKeyBundleToFVal sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk bundleBytesLe
  evalPureBlock evalPurePrefix initSessToFVal prinEntryToFVal respSessToFVal spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  fcost_add_q primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (PartnerFields
  findPartnerSpec hasPartnerFields_init hasPartnerFields_resp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg idComputePos
  idGdhFindPartner idLookupSpkSk)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv SigDdhCostBounded fgEntryBytesLe fgPoSBytesLe fgPoSToFVal
  gdhFProg_get_computePos gdhFProg_get_findPartner gdhFProg_get_lookupSpkSk gdhVMStateToFVal
  env_patch evalOk_seq_call evalOk_seq_k nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted (eval_findPartner_gdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe
  eval_lookupSpkSkFn fcost_call_q lookupSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (computePosSpec
  eval_computePosFn fgFindMatchSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (len32_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (eval_call_sampleDRKey96_gdh)

public section

section InitTail

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
variable {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
variable {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
variable {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
variable {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
variable {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
variable {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost} {cS cB cH : Nat}

theorem nodup_cons_sid {S : Setup} {xs : List (KeyIndInitiatorEntry S)}
    {s : KeyIndInitiatorEntry S} (hNone : xs.find? (fun e => e.sid == s.sid) = none)
    (hNodup : (xs.map fun e => e.sid).Nodup) : ((s :: xs).map fun e => e.sid).Nodup := by
  rw [List.map_cons, List.nodup_cons]
  refine ⟨?_, hNodup⟩
  intro hMem
  rcases List.mem_map.mp hMem with ⟨e, he, hEq⟩
  exact List.find?_eq_none.mp hNone e he (by simp [hEq])

/-- Pure helper constructing the updated `GdhVMState` after `fgPatch` misses inside a handshake. -/
@[expose] def pushInitFgEntry {S : Setup} (vs : GdhVMState S) (e : FgPatchEntry) : GdhVMState S :=
  let sim := vs.stA.st1.sim
  { vs with
    stA := { vs.stA with st1 := { vs.stA.st1 with sim := { sim with fgL := e :: sim.fgL } } }
    fgSessL := e :: vs.fgSessL }

/-- Pure helper applying an optional `FgPatchEntry` insertion into `fgL` and `fgSessL`. -/
@[expose] def applyOptFgEntry {S : Setup} (vs : GdhVMState S) :
    Option FgPatchEntry → GdhVMState S
  | none => vs
  | some e => pushInitFgEntry vs e

/-- Pure helper constructing the final `GdhVMState` after prepending an initiator session. -/
@[expose] def pushInitSessState {S : Setup} (vs : GdhVMState S) (hasOpk : Bool)
    (sess : KeyIndInitiatorEntry S) : GdhVMState S :=
  let sim := vs.stA.st1.sim
  let base := sim.base
  { vs with
    stA := { vs.stA with
      st1 := { vs.stA.st1 with sim := { sim with base := { base with sessions := sess :: base.sessions } } }
      sendOpkCnt := if hasOpk then vs.stA.sendOpkCnt + 1 else vs.stA.sendOpkCnt } }

/-- Monadic specification matching `gdhInitFinishFn` (`69`). -/
@[expose] def gdhInitFinishSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    {S : Setup} (vs : GdhVMState S) (hasOpk : Bool) (sid : SessionId S)
    (pe : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ekAPk ss kemCt : Bytes) (isHonest fresh : Bool) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) := do
  let sim := vs.stA.st1.sim
  let base := sim.base
  let spkSk ← lookupSpkSkSpec emitPrim base.spkBundles sim.advKeyPows bundle.spkB
  let pos1 ← computePosSpec emitPrim pe.secIKA0 spkSk pe.ikAPk bundle.spkB
  let pos2 ← computePosSpec emitPrim ekASk [] ekAPk bundle.ikB
  let pos3 ← computePosSpec emitPrim ekASk [] ekAPk bundle.spkB
  let pos4? : Option FgPoS ← match bundle.opkB? with
    | some (_, opkPk) => do
        let p4 ← computePosSpec emitPrim ekASk [] ekAPk opkPk
        pure (some p4)
    | none => pure none
  let (dk, vs1) ← match ← fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss sim.fgL with
    | some dk => pure (dk, vs)
    | none => do
        let dk ← sampleDRKey96VM (W := W)
        pure (dk, pushInitFgEntry vs { pos1, pos2, pos3, pos4?, ss, dk })
  let hdr : HandshakeHdr := {
    ikAPk := pe.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt
  }
  let sess0 : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
    spkHonest := false, opkHonest := false, pqspkHonest := false,
    ekASk := ekASk, fresh := fresh, drKeyReal := dk, drKeyRand := dk,
    hdr := hdr, tested := false, revealed := false
  }
  let drKeyRand ← match ← findPartnerSpec emitPrim PartnerFields.ofResp base.respSessions
      (PartnerFields.ofInit sess0) with
    | some r => pure r.drKeyRand
    | none => sampleDRKey96VM (W := W)
  let vs2 := pushInitSessState vs1 hasOpk { sess0 with drKeyRand := drKeyRand }
  if isHonest then pure (.hdrResp hdr, vs2) else pure (.initUnfreshResp dk hdr, vs2)

theorem eval_call_computePos_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vSk1 vSk2 vPk1 vPk2 : FVar} {sk1 sk2 pk1 pk2 : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : 2 ≤ fuel) (h1 : env vSk1 = .bytes sk1) (h2 : env vSk2 = .bytes sk2)
    (h3 : env vPk1 = .bytes pk1) (h4 : env vPk2 = .bytes pk2) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst idComputePos [vSk1, vSk2, vPk1, vPk2]) env
      (computePosSpec emitPrim sk1 sk2 pk1 pk2)
      (fun pos e' c =>
        e' = Function.update env dst (fgPoSToFVal pos) ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          pk1.length ≤ maxB → pk2.length ≤ maxB → fgPoSBytesLe maxB pos) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          sk1.length ≤ maxB → sk2.length ≤ maxB → pk1.length ≤ maxB → pk2.length ≤ maxB →
          CostLe c 2 (2 * primUnitStep (cS + 2) maxB + 32)
            (2 * primUnitBulk cB maxB) (2 * primUnitHeap (cH + 3) maxB + 32))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 2) hFuel)
  have hf0 : 1 ≤ f0 := Nat.le_of_succ_le_succ hFuel
  refine EvalOk.call (gdhFProg_get_computePos cfg S b) rfl ?_
  have hArgs : [vSk1, vSk2, vPk1, vPk2].map env = [.bytes sk1, .bytes sk2, .bytes pk1, .bytes pk2] := by
    simp [h1, h2, h3, h4]
  rw [hArgs]
  refine (eval_computePosFn hO hC cfg S b sk1 sk2 pk1 pk2 hf0).conseq rfl ?_
  intro pos e' c ⟨h0, hq, hBytes, hCost⟩
  refine ⟨by rw [h0], by rw [fcost_call_q]; exact hq, hBytes, fun hSh hM hs1 hs2 hp1 hp2 => ?_⟩
  refine (CostLe.add_call (hCost hSh hM hs1 hs2 hp1 hp2)).mono (Nat.le_refl _) ?_
    (Nat.le_refl _) (Nat.le_refl _)
  rw [show [vSk1, vSk2, vPk1, vPk2].length + 2 = 6 from rfl, Nat.add_assoc]
  exact Nat.add_le_add_left (by decide) _

theorem eval_call_lookupSpkSk_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vSpk vAdv vPk : FVar} {spks : List ((Nat × Nat) × SpkBundleEntry)}
    {advPows : List (Bytes × Bytes)} {spkPk : Bytes} {env : FEnv} {mOn fuel : Nat}
    (hSpkLe : spks.length ≤ mOn) (hAdvLe : advPows.length ≤ mOn)
    (hFuel : mOn + 3 ≤ fuel)
    (h1 : env vSpk = .list (spks.map fun e => spkEntryToFVal e.1 e.2))
    (h2 : env vAdv = .list (advPows.map bytesPairToFVal))
    (h3 : env vPk = .bytes spkPk) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst idLookupSpkSk [vSpk, vAdv, vPk]) env
      (lookupSpkSkSpec emitPrim spks advPows spkPk)
      (fun sk e' c =>
        e' = Function.update env dst (.bytes sk) ∧
        (sk = [] ∨ (∃ e ∈ spks, e.2.spkSk = sk) ∨ (∃ p ∈ advPows, p.1 = sk)) ∧
        c.q ≤ mOn + 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → spkPk.length ≤ maxB →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          CostLe c (mOn + 1)
            ((mOn + 1) * primUnitStep (cS + 2) maxB + 27 * mOn + 62)
            ((mOn + 1) * primUnitBulk cB maxB + 2 * mOn * maxB + maxB)
            ((mOn + 1) * primUnitHeap (cH + 3) maxB + 23 * mOn + 48))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 3)
    (Nat.le_trans (Nat.le_add_left 3 mOn) hFuel))
  have hf0 : max spks.length advPows.length + 2 ≤ f0 :=
    Nat.le_of_add_le_add_right (Nat.le_trans (Nat.add_le_add_right
      (Nat.max_le.mpr ⟨hSpkLe, hAdvLe⟩) 3) hFuel)
  refine EvalOk.call (gdhFProg_get_lookupSpkSk cfg S b) rfl ?_
  have hArgs : [vSpk, vAdv, vPk].map env =
      [.list (spks.map fun e => spkEntryToFVal e.1 e.2),
       .list (advPows.map bytesPairToFVal), .bytes spkPk] := by simp [h1, h2, h3]
  rw [hArgs]
  refine (eval_lookupSpkSkFn hO hC cfg S b spks advPows spkPk hf0).conseq rfl ?_
  intro sk e' c ⟨h0, hMem, hq, hCost⟩
  refine ⟨by rw [h0], hMem, by rw [fcost_call_q]; exact Nat.le_trans hq (Nat.succ_le_succ hSpkLe),
    fun {maxB} hSh hM hPk hSpks => ?_⟩
  have h1 := CostLe.add_call (k := 5) (hCost hSh hM hPk hSpks)
  have h1' := h1.mono (Nat.succ_le_succ hSpkLe)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hSpkLe))
      (Nat.mul_le_mul_left 11 hAdvLe)) 40) 5)
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hSpkLe)) (Nat.mul_le_mul_right maxB hAdvLe))
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hSpkLe))
      (Nat.mul_le_mul_left 11 hAdvLe)) 36)
  exact h1'.poly_mono [mOn, maxB, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := nv 0 + 1) (q2 := nv 0 + 1)
    (s1 := (nv 0 + 1) * (nv 2 + 16) + 11 * nv 0 + 40 + 5) (s2 := (nv 0 + 1) * nv 2 + 27 * nv 0 + 62)
    (b1 := (nv 0 + 1) * (nv 3 + nv 1) + nv 0 * nv 1) (b2 := (nv 0 + 1) * nv 3 + 2 * nv 0 * nv 1 + nv 1)
    (h1 := (nv 0 + 1) * (nv 4 + 12) + 11 * nv 0 + 36) (h2 := (nv 0 + 1) * nv 4 + 23 * nv 0 + 48)

@[expose] def initFinishTailStmt : FStmt := seqList [
  .getTag 9 15, .natOp 9 .eq 9 18,
  .ifTrue 9 (seqList [.getPay 19 15, .getField 20 19 0, .mkTag 20 1 20, .getField 21 19 1, .mkTag 21 1 21])
    (seqList [.constUnit 20, .mkTag 20 0 20, .mov 21 20]),
  .getField 19 2 6, .mkTuple 22 [16, 19], .mkTuple 22 [20, 22], .mkTuple 22 [13, 22],
  .mkTuple 22 [7, 22], .mkTuple 22 [10, 22], .getField 23 2 8, .constBool 12 false,
  .mkTuple 20 [3, 11, 14, 21, 17, 10, 7, 19, 23, 6, 6, 12, 12],
  .getField 12 0 5, .call 19 idGdhFindPartner [12, 20], .getTag 9 19, .natOp 9 .eq 9 18,
  .ifTrue 9 (seqList [.getPay 19 19, .getField 19 19 10]) (.call 19 (cryptoBaseId + idSampleDRKey96) []),
  .setField 20 20 10 19, .getField 12 0 4, .mkCons 12 20 12, .setField 0 0 4 12,
  .getField 12 0 14, .getField 19 12 3, .natOp 19 .add 19 18, .setField 12 12 3 19,
  .ifTrue 1 (seqList [.getField 19 12 4, .natOp 19 .add 19 18, .setField 12 12 4 19]) .skip,
  .setField 0 0 14 12, .getField 23 2 7,
  .ifTrue 23 (seqList [.mkTag 21 5 22, .mkTuple 0 [0, 21]])
    (seqList [.mkTuple 21 [6, 22], .mkTag 21 6 21, .mkTuple 0 [0, 21]])]

private def initTailAfterBuild : FStmt := seqList [
  .call 19 idGdhFindPartner [12, 20], .getTag 9 19, .natOp 9 .eq 9 18,
  .ifTrue 9 (seqList [.getPay 19 19, .getField 19 19 10]) (.call 19 (cryptoBaseId + idSampleDRKey96) []),
  .setField 20 20 10 19, .getField 12 0 4, .mkCons 12 20 12, .setField 0 0 4 12,
  .getField 12 0 14, .getField 19 12 3, .natOp 19 .add 19 18, .setField 12 12 3 19,
  .ifTrue 1 (seqList [.getField 19 12 4, .natOp 19 .add 19 18, .setField 12 12 4 19]) .skip,
  .setField 0 0 14 12, .getField 23 2 7,
  .ifTrue 23 (seqList [.mkTag 21 5 22, .mkTuple 0 [0, 21]])
    (seqList [.mkTuple 21 [6, 22], .mkTag 21 6 21, .mkTuple 0 [0, 21]])]

private def initTailUpdateStmt : FStmt := seqList [
  .setField 20 20 10 19, .getField 12 0 4, .mkCons 12 20 12, .setField 0 0 4 12,
  .getField 12 0 14, .getField 19 12 3, .natOp 19 .add 19 18, .setField 12 12 3 19,
  .ifTrue 1 (seqList [.getField 19 12 4, .natOp 19 .add 19 18, .setField 12 12 4 19]) .skip,
  .setField 0 0 14 12, .getField 23 2 7,
  .ifTrue 23 (seqList [.mkTag 21 5 22, .mkTuple 0 [0, 21]])
    (seqList [.mkTuple 21 [6, 22], .mkTag 21 6 21, .mkTuple 0 [0, 21]])]

private theorem eval_initTail_pre {S : Setup} (vs1 : GdhVMState S) (hasOpk : Bool) (sid : SessionId S)
    (u : Nat) (pe : PrincipalEntry) (bundle : PreKeyBundleInput) (ekASk ekAPk ss kemCt : Bytes)
    (isHonest fresh : Bool) (dk : DRKey) {env : FEnv}
    (h0 : env 0 = gdhVMStateToFVal vs1) (h1 : env 1 = .bool hasOpk)
    (h2 : env 2 = .tuple [sessionIdToFVal sid, prinEntryToFVal u pe, preKeyBundleToFVal bundle,
      .bytes ekASk, .bytes ekAPk, .bytes ss, .bytes kemCt, .bool isHonest, .bool fresh])
    (h3 : env 3 = sessionIdToFVal sid) (h6 : env 6 = drKeyToFVal dk)
    (h7 : env 7 = .bytes ekAPk) (h10 : env 10 = .bytes pe.ikAPk)
    (h11 : env 11 = .bytes bundle.ikB) (h13 : env 13 = .nat bundle.spkId.toNat)
    (h14 : env 14 = .bytes bundle.spkB)
    (h15 : env 15 = optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB?)
    (h16 : env 16 = .nat bundle.pqspkId.toNat) (h17 : env 17 = .bytes bundle.pqspkB)
    (h18 : env 18 = .nat 1) :
    let hdr : HandshakeHdr := {
      ikAPk := pe.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt
    }
    let sess0 : KeyIndInitiatorEntry S := {
      sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
      spkHonest := false, opkHonest := false, pqspkHonest := false,
      ekASk := ekASk, fresh := fresh, drKeyReal := dk, drKeyRand := dk,
      hdr := hdr, tested := false, revealed := false
    }
    ∃ e3 cPre, evalPurePrefix 13 initFinishTailStmt env {} = some (initTailAfterBuild, e3, cPre) ∧
      e3 0 = gdhVMStateToFVal vs1 ∧ e3 1 = .bool hasOpk ∧ e3 2 = env 2 ∧ e3 6 = drKeyToFVal dk ∧
      e3 12 = .list (vs1.stA.st1.sim.base.respSessions.map respSessToFVal) ∧ e3 18 = .nat 1 ∧
      e3 20 = initSessToFVal sess0 ∧ e3 22 = handshakeHdrToFVal hdr ∧ CostLe cPre 0 41 0 47 := by
  rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch
    (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl h0) h1) h2) h3) h6) h7) h10) h11)
    h13) h14) h15) h16) h17) h18]
  rcases bundle with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  cases opkB? with
  | none =>
    exact ⟨_, { steps := 39, heap := 45 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  | some p =>
    exact ⟨_, { steps := 41, heap := 47 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

private theorem eval_initTail_update_ok (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {fuel : Nat} (vs1 : GdhVMState S) (hasOpk : Bool) (sid : SessionId S)
    (u : Nat) (pe : PrincipalEntry) (bundle : PreKeyBundleInput) (ekASk ekAPk ss kemCt : Bytes)
    (isHonest fresh : Bool) (dk dkR : DRKey)
    (hdr : HandshakeHdr) (sess0 : KeyIndInitiatorEntry S)
    (hSess0 : sess0 = {
      sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
      spkHonest := false, opkHonest := false, pqspkHonest := false,
      ekASk := ekASk, fresh := fresh, drKeyReal := dk, drKeyRand := dk,
      hdr := hdr, tested := false, revealed := false })
    {e6 : FEnv}
    (h60 : e6 0 = gdhVMStateToFVal vs1) (h61 : e6 1 = .bool hasOpk)
    (h62 : e6 2 = .tuple [sessionIdToFVal sid, prinEntryToFVal u pe, preKeyBundleToFVal bundle,
      .bytes ekASk, .bytes ekAPk, .bytes ss, .bytes kemCt, .bool isHonest, .bool fresh])
    (h66 : e6 6 = drKeyToFVal dk) (h618 : e6 18 = .nat 1) (h619 : e6 19 = drKeyToFVal dkR)
    (h620 : e6 20 = initSessToFVal sess0) (h622 : e6 22 = handshakeHdrToFVal hdr) :
    let sess := { sess0 with drKeyRand := dkR }
    let vs2 := pushInitSessState vs1 hasOpk sess
    let resp : KeyIndResponse := if isHonest then .hdrResp hdr else .initUnfreshResp dk hdr
    EvalOk oracleSem (gdhFProg cfg S b) fuel initTailUpdateStmt e6 (pure (resp, vs2))
      (fun out e' cU =>
        out = (resp, vs2) ∧ e' 0 = .tuple [gdhVMStateToFVal out.2, keyIndRespToFVal out.1] ∧
        CostLe cU 0 24 64 90) := by
  subst hSess0
  rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl
    h60) h61) h62) h66) h618) h619) h620) h622]
  refine EvalOk.peel_prefix (n := 8) (cPre := { steps := 8, bulk := 36, heap := 47 }) rfl ?_
  cases hasOpk
  · refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, bulk := 16, heap := 18 }) rfl ?_
    cases isHonest
    · refine EvalOk.of_evalPureBlock (c := { steps := 8, heap := 11 }) rfl
        ⟨rfl, by dsimp only [pushInitSessState, gdhVMStateToFVal, keyIndRespToFVal, List.length_cons]; rfl,
         by decide, by decide, by decide, by decide⟩
    · refine EvalOk.of_evalPureBlock (c := { steps := 5, heap := 7 }) rfl
        ⟨rfl, by dsimp only [pushInitSessState, gdhVMStateToFVal, keyIndRespToFVal, List.length_cons]; rfl,
         by decide, by decide, by decide, by decide⟩
  · refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 6, bulk := 23, heap := 29 }) rfl ?_
    cases isHonest
    · refine EvalOk.of_evalPureBlock (c := { steps := 8, heap := 11 }) rfl
        ⟨rfl, by dsimp only [pushInitSessState, gdhVMStateToFVal, keyIndRespToFVal, List.length_cons]; rfl,
         by decide, by decide, by decide, by decide⟩
    · refine EvalOk.of_evalPureBlock (c := { steps := 5, heap := 7 }) rfl
        ⟨rfl, by dsimp only [pushInitSessState, gdhVMStateToFVal, keyIndRespToFVal, List.length_cons]; rfl,
         by decide, by decide, by decide, by decide⟩

theorem eval_initFinishTail
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (e? : Option FgPatchEntry)
    (hasOpk : Bool) (sid : SessionId S) (u : Nat)
    (pe : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ekAPk ss kemCt : Bytes) (isHonest fresh : Bool) (dk : DRKey)
    (hSidSend : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hNoSid : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) = none)
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hE32 : ∀ e, e? = some e →
      e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32)
    (hFuel : mOn + 4 ≤ fuel)
    {env : FEnv}
    (h0 : env 0 = gdhVMStateToFVal (applyOptFgEntry vs e?))
    (h1 : env 1 = .bool hasOpk)
    (h2 : env 2 = .tuple [sessionIdToFVal sid, prinEntryToFVal u pe, preKeyBundleToFVal bundle,
      .bytes ekASk, .bytes ekAPk, .bytes ss, .bytes kemCt, .bool isHonest, .bool fresh])
    (h3 : env 3 = sessionIdToFVal sid) (h6 : env 6 = drKeyToFVal dk)
    (h7 : env 7 = .bytes ekAPk) (h10 : env 10 = .bytes pe.ikAPk)
    (h11 : env 11 = .bytes bundle.ikB) (h13 : env 13 = .nat bundle.spkId.toNat)
    (h14 : env 14 = .bytes bundle.spkB)
    (h15 : env 15 = optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB?)
    (h16 : env 16 = .nat bundle.pqspkId.toNat) (h17 : env 17 = .bytes bundle.pqspkB)
    (h18 : env 18 = .nat 1) :
    let vs1 : GdhVMState S := applyOptFgEntry vs e?
    let hdr : HandshakeHdr := {
      ikAPk := pe.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt
    }
    let sess0 : KeyIndInitiatorEntry S := {
      sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
      spkHonest := false, opkHonest := false, pqspkHonest := false,
      ekASk := ekASk, fresh := fresh, drKeyReal := dk, drKeyRand := dk,
      hdr := hdr, tested := false, revealed := false
    }
    EvalOk oracleSem (gdhFProg cfg S b) fuel initFinishTailStmt env
      (do
        let drKeyRand ← match ← findPartnerSpec emitPrim PartnerFields.ofResp
            vs.stA.st1.sim.base.respSessions (PartnerFields.ofInit sess0) with
          | some r => pure r.drKeyRand
          | none => sampleDRKey96VM (W := W)
        let vs2 := pushInitSessState vs1 hasOpk { sess0 with drKeyRand := drKeyRand }
        if isHonest then pure (.hdrResp hdr, vs2) else pure (.initUnfreshResp dk hdr, vs2))
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧
        c.q ≤ 8 * mOn ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          (∀ e, e? = some e → fgEntryBytesLe maxB e) →
          bundleBytesLe maxB bundle → pe.ikAPk.length ≤ maxB → ekAPk.length ≤ maxB →
          kemCt.length ≤ maxB → dk.rootKey.length ≤ maxB → dk.chainKey.length ≤ maxB →
          dk.pqrKey.length ≤ maxB →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c (8 * mOn)
            (8 * mOn * primUnitStep (cS + 2) maxB + 95 * mOn + 240)
            (8 * mOn * primUnitBulk cB maxB + 7 * mOn * maxB + 64)
            (8 * mOn * primUnitHeap (cH + 3) maxB + 95 * mOn + 320))) := by
  intro vs1 hdr sess0
  have hBaseEq : vs1.stA.st1.sim.base = vs.stA.st1.sim.base := by cases e? <;> rfl
  have hRespLe : vs.stA.st1.sim.base.respSessions.length ≤ mOn :=
    Nat.le_trans (Nat.le_add_left _ _) hSt.sessSumLen
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 mOn) hFuel)
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' hFuel1
  have hfResp : vs.stA.st1.sim.base.respSessions.length + 3 ≤ f0 :=
    Nat.le_of_add_le_add_right (Nat.le_trans (Nat.add_le_add_right hRespLe 4) hFuel)
  rcases eval_initTail_pre vs1 hasOpk sid u pe bundle ekASk ekAPk ss kemCt isHonest fresh dk
    h0 h1 h2 h3 h6 h7 h10 h11 h13 h14 h15 h16 h17 h18 with
    ⟨e3, cPre, hPre, h30, h31, h32, h36, h312, h318, h320, h322, hcPre⟩
  refine EvalOk.peel_prefix hPre ?_
  rw [hBaseEq] at h312
  refine evalOk_seq_call (gdhFProg_get_findPartner cfg S b) rfl
    (by simp only [List.map_cons, List.map_nil, h312, h320]; rfl)
    (eval_findPartner_gdh hO hC cfg S b respSessToFVal PartnerFields.ofResp
      hasPartnerFields_resp vs.stA.st1.sim.base.respSessions (hasPartnerFields_init sess0) hfResp)
    fun res eFP cFP ⟨hFP0, hMem, hqFP, hcFP⟩ => ?_
  rw [hFP0]
  have hqFP' : cFP.q ≤ 8 * mOn := Nat.le_trans hqFP (Nat.mul_le_mul_left 8 hRespLe)
  have hFinish : ∀ (dkR : DRKey) (e6 : FEnv) (c6 : FCost),
      e6 0 = gdhVMStateToFVal vs1 → e6 1 = .bool hasOpk → e6 2 = env 2 → e6 6 = drKeyToFVal dk →
      e6 18 = .nat 1 → e6 19 = drKeyToFVal dkR → e6 20 = initSessToFVal sess0 →
      e6 22 = handshakeHdrToFVal hdr →
      (∀ {maxB : Nat}, GdhVMInv S mOn mOff maxB vs →
        dkR.rootKey.length ≤ maxB ∧ dkR.chainKey.length ≤ maxB ∧ dkR.pqrKey.length ≤ maxB) →
      CostLe c6 0 110 0 116 →
      EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1) initTailUpdateStmt e6
        (if isHonest then pure (.hdrResp hdr, pushInitSessState vs1 hasOpk { sess0 with drKeyRand := dkR })
         else pure (.initUnfreshResp dk hdr, pushInitSessState vs1 hasOpk { sess0 with drKeyRand := dkR }))
        (fun out e' cU =>
          e' 0 = .tuple [gdhVMStateToFVal out.2, keyIndRespToFVal out.1] ∧
          GdhVMStructInv S (mOn + 1) mOff out.2 ∧
          (cPre + (({ steps := [12, 20].length + 2 } + cFP) + (c6 + cU))).q ≤ 8 * mOn ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
            (∀ e, e? = some e → fgEntryBytesLe maxB e) →
            bundleBytesLe maxB bundle → pe.ikAPk.length ≤ maxB → ekAPk.length ≤ maxB →
            kemCt.length ≤ maxB → dk.rootKey.length ≤ maxB → dk.chainKey.length ≤ maxB →
            dk.pqrKey.length ≤ maxB →
            GdhVMInv S (mOn + 1) mOff maxB out.2 ∧ respBytesLe maxB out.1 ∧
            CostLe (cPre + (({ steps := [12, 20].length + 2 } + cFP) + (c6 + cU))) (8 * mOn)
              (8 * mOn * primUnitStep (cS + 2) maxB + 95 * mOn + 240)
              (8 * mOn * primUnitBulk cB maxB + 7 * mOn * maxB + 64)
              (8 * mOn * primUnitHeap (cH + 3) maxB + 95 * mOn + 320))) := by
    intro dkR e6 c6 h60 h61 h62 h66 h618 h619 h620 h622 hDkR hc6
    let sess := { sess0 with drKeyRand := dkR }
    have hSessSum' : (sess :: vs.stA.st1.sim.base.sessions).length +
        vs.stA.st1.sim.base.respSessions.length ≤ mOn + 1 := by
      rw [List.length_cons, Nat.add_right_comm]; exact Nat.succ_le_succ hSt.sessSumLen
    have hSendOpk' : (if hasOpk then vs.stA.sendOpkCnt + 1 else vs.stA.sendOpkCnt) ≤
        (sess :: vs.stA.st1.sim.base.sessions).length := by
      rw [List.length_cons]; cases hasOpk
      · exact Nat.le_trans hSt.sendOpkLe (Nat.le_succ _)
      · exact Nat.succ_le_succ hSt.sendOpkLe
    have hSessKeys' : ((sess :: vs.stA.st1.sim.base.sessions).map fun x => x.sid).Nodup ∧
        ∀ s ∈ sess :: vs.stA.st1.sim.base.sessions,
          match s.sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False :=
      ⟨nodup_cons_sid hNoSid hSt.sessKeys.1, fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hIn
        · exact hSidSend
        · exact hSt.sessKeys.2 s hIn⟩
    have hSt2 : GdhVMStructInv S (mOn + 1) mOff (pushInitSessState vs1 hasOpk sess) := by
      cases e? with
      | none =>
        have hFgS : vs.fgSessL.length ≤ (sess :: vs.stA.st1.sim.base.sessions).length + vs.stA.st1.sim.base.respSessions.length := by
          rw [List.length_cons, Nat.add_right_comm]; exact Nat.le_trans hSt.fgSessLen (Nat.le_succ _)
        exact { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
          sessKeys := hSessKeys', sessSumLen := hSessSum', fgSessLen := hFgS, sendOpkLe := hSendOpk' }
      | some e0 =>
        have hFgS : (e0 :: vs.fgSessL).length ≤ (sess :: vs.stA.st1.sim.base.sessions).length + vs.stA.st1.sim.base.respSessions.length := by
          rw [List.length_cons, List.length_cons, Nat.add_right_comm]; exact Nat.succ_le_succ hSt.fgSessLen
        have hFgL : (e0 :: vs.stA.st1.sim.fgL).length ≤ mOff + (e0 :: vs.fgSessL).length := by
          rw [List.length_cons, List.length_cons, ← Nat.add_assoc]; exact Nat.succ_le_succ hSt.fgLLen
        exact { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
          sessKeys := hSessKeys', sessSumLen := hSessSum', fgSessLen := hFgS, fgLLen := hFgL,
          sendOpkLe := hSendOpk',
          fgLDkLen := fun e he => by rcases List.mem_cons.mp he with rfl | hIn; exact hE32 e rfl; exact hSt.fgLDkLen e hIn,
          fgSessDkLen := fun e he => by rcases List.mem_cons.mp he with rfl | hIn; exact hE32 e rfl; exact hSt.fgSessDkLen e hIn }
    refine (eval_initTail_update_ok (oracleSem := oracleSem) cfg S b vs1 hasOpk sid u pe bundle
      ekASk ekAPk ss kemCt isHonest fresh dk dkR hdr sess0 rfl h60 h61 (h62.trans h2) h66 h618 h619 h620 h622).conseq
      (by cases isHonest <;> rfl) fun out e' cU ⟨hOut, h0', hcU⟩ => ?_
    subst hOut
    refine ⟨h0', hSt2,
      by simp only [fcost_add_q, hcPre.q_eq_zero, hc6.q_eq_zero, hcU.q_eq_zero, Nat.zero_add, Nat.add_zero]; exact hqFP', ?_⟩
    intro maxB hSh hInv hEB hBnd hIk hEk hCt hDk1 hDk2 hDk3
    rcases hDkR hInv with ⟨hR1, hR2, hR3⟩
    have hOpkB : ∀ pk, bundle.opkB?.map Prod.snd = some pk → pk.length ≤ maxB := fun pk hpk => by
      cases hOp : bundle.opkB? with
      | none => simp [hOp] at hpk
      | some p => simp only [hOp, Option.map_some, Option.some.injEq] at hpk; subst hpk; exact hBnd.2.2.2.1 p hOp
    have hSessBytes' : ∀ s ∈ sess :: vs.stA.st1.sim.base.sessions,
        s.peerIkPk.length ≤ maxB ∧ s.peerSpkPk.length ≤ maxB ∧
        (∀ pk, s.peerOpkPk? = some pk → pk.length ≤ maxB) ∧ s.peerPqspkPk.length ≤ maxB ∧
        s.hdr.ikAPk.length ≤ maxB ∧ s.hdr.ekAPk.length ≤ maxB ∧ s.hdr.kemCt.length ≤ maxB ∧
        s.drKeyReal.rootKey.length ≤ maxB ∧ s.drKeyReal.chainKey.length ≤ maxB ∧ s.drKeyReal.pqrKey.length ≤ maxB ∧
        s.drKeyRand.rootKey.length ≤ maxB ∧ s.drKeyRand.chainKey.length ≤ maxB ∧ s.drKeyRand.pqrKey.length ≤ maxB :=
      fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hIn
        · exact ⟨hBnd.1, hBnd.2.1, hOpkB, hBnd.2.2.2.2.1, hIk, hEk, hCt, hDk1, hDk2, hDk3, hR1, hR2, hR3⟩
        · exact hInv.sessBytes s hIn
    have hInv2 : GdhVMInv S (mOn + 1) mOff maxB (pushInitSessState vs1 hasOpk sess) := by
      cases e? with
      | none =>
        exact { hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
          sessKeys := hSessKeys', sessSumLen := hSessSum', fgSessLen := hSt2.fgSessLen,
          sendOpkLe := hSendOpk', sessBytes := hSessBytes' }
      | some e0 =>
        exact { hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
          sessKeys := hSessKeys', sessSumLen := hSessSum', fgSessLen := hSt2.fgSessLen,
          fgLLen := hSt2.fgLLen, sendOpkLe := hSendOpk', sessBytes := hSessBytes',
          fgLBytes := fun e he => by rcases List.mem_cons.mp he with rfl | hIn; exact hEB e rfl; exact hInv.fgLBytes e hIn,
          fgSessBytes := fun e he => by rcases List.mem_cons.mp he with rfl | hIn; exact hEB e rfl; exact hInv.fgSessBytes e hIn }
    have hRespB : respBytesLe maxB (if isHonest then .hdrResp hdr else .initUnfreshResp dk hdr) := by
      cases isHonest
      · exact ⟨hDk1, hDk2, hDk3, hIk, hEk, hCt⟩
      · exact ⟨hIk, hEk, hCt⟩
    have hPf0 : (PartnerFields.ofInit sess0).bytesLe maxB :=
      ⟨hBnd.1, hBnd.2.1, hOpkB, hBnd.2.2.2.2.1, hIk, hEk, hCt⟩
    rcases hcFP hSh hInv.maxBGe hPf0 (fun r hr => GdhEvalBase.PartnerFields.ofResp_bytesLe_gdh hInv hr) with
      ⟨hS, hBk, hH⟩
    have hcFP' : CostLe cFP (8 * mOn)
        (8 * mOn * primUnitStep (cS + 2) maxB + 95 * mOn + 12)
        (8 * mOn * primUnitBulk cB maxB + 7 * mOn * maxB)
        (8 * mOn * primUnitHeap (cH + 3) maxB + 95 * mOn + 12) :=
      ⟨hqFP',
       Nat.le_trans hS (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_right _ hRespLe)
         (by rw [Nat.mul_add]; exact Nat.le_of_eq (by ac_rfl))) 12),
       Nat.le_trans hBk (Nat.le_trans (Nat.mul_le_mul_right _ hRespLe)
         (by rw [Nat.mul_add]; exact Nat.le_of_eq (by ac_rfl))),
       Nat.le_trans hH (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_right _ hRespLe)
         (by rw [Nat.mul_add]; exact Nat.le_of_eq (by ac_rfl))) 12)⟩
    exact ⟨hInv2, hRespB,
      (hcPre.add (((CostLe.of_stepk ([12, 20].length + 2)).add hcFP').add (hc6.add hcU))).poly_mono
        [mOn, maxB, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
        (q1 := 0 + (0 + 8 * nv 0 + (0 + 0))) (q2 := 8 * nv 0)
        (s1 := 41 + (4 + (8 * nv 0 * nv 2 + 95 * nv 0 + 12) + (110 + 24)))
        (s2 := 8 * nv 0 * nv 2 + 95 * nv 0 + 240)
        (b1 := 0 + (0 + (8 * nv 0 * nv 3 + 7 * nv 0 * nv 1) + (0 + 64)))
        (b2 := 8 * nv 0 * nv 3 + 7 * nv 0 * nv 1 + 64)
        (h1 := 47 + (0 + (8 * nv 0 * nv 4 + 95 * nv 0 + 12) + (116 + 90)))
        (h2 := 8 * nv 0 * nv 4 + 95 * nv 0 + 320)⟩
  let e5 := Function.update e3 19 (optToFVal respSessToFVal res)
  change EvalOk _ _ _ _ e5 _ _
  rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl
    (by dsimp only [e5]; rw [Function.update_of_ne (by decide), h30] : e5 0 = gdhVMStateToFVal vs1))
    (by dsimp only [e5]; rw [Function.update_of_ne (by decide), h31] : e5 1 = .bool hasOpk))
    (by dsimp only [e5]; rw [Function.update_of_ne (by decide), h32] : e5 2 = env 2))
    (by dsimp only [e5]; rw [Function.update_of_ne (by decide), h36] : e5 6 = drKeyToFVal dk))
    (by dsimp only [e5]; rw [Function.update_of_ne (by decide), h318] : e5 18 = .nat 1))
    (by dsimp only [e5]; rw [Function.update_of_ne (by decide), h320] : e5 20 = initSessToFVal sess0))
    (by dsimp only [e5]; rw [Function.update_of_ne (by decide), h322] : e5 22 = handshakeHdrToFVal hdr))
    (Function.update_self 19 (optToFVal respSessToFVal res) e3)]
  cases res with
  | some r =>
    simp only [pure_bind]
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 5, heap := 4 }) rfl ?_
    exact hFinish r.drKeyRand _ { steps := 5, heap := 4 } rfl rfl rfl rfl rfl rfl rfl rfl
      (fun hInv => let hRb := hInv.respBytes r (hMem r rfl)
        ⟨hRb.2.2.2.2.2.2.2.2.2.2.1, hRb.2.2.2.2.2.2.2.2.2.2.2.1, hRb.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      ⟨by decide, by decide, by decide, by decide⟩
  | none =>
    refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) rfl ?_
    refine evalOk_seq_k
      (post1 := fun dkR e6 cSmp =>
        e6 0 = gdhVMStateToFVal vs1 ∧ e6 1 = .bool hasOpk ∧ e6 2 = env 2 ∧ e6 6 = drKeyToFVal dk ∧
        e6 18 = .nat 1 ∧ e6 19 = drKeyToFVal dkR ∧ e6 20 = initSessToFVal sess0 ∧
        e6 22 = handshakeHdrToFVal hdr ∧
        dkR.rootKey.length = 32 ∧ dkR.chainKey.length = 32 ∧ dkR.pqrKey.length = 32 ∧
        CostLe cSmp 0 108 0 110)
      (EvalOk.ifTrue_false rfl
        ((eval_call_sampleDRKey96_gdh (oracleSem := oracleSem) cfg S b (dst := 19)
          (fuel := f0 + 1) (Nat.succ_le_succ (Nat.zero_le f0))).conseq rfl
          fun dkR e6 cS ⟨he6, h1', h2', h3', hcS⟩ =>
            ⟨by rw [he6]; rfl, by rw [he6]; rfl, by rw [he6]; rfl, by rw [he6]; rfl,
             by rw [he6]; rfl, by rw [he6]; rfl, by rw [he6]; rfl, by rw [he6]; rfl,
             h1', h2', h3',
             (CostLe.of_step1.add hcS).mono (by decide) (by decide) (by decide) (by decide)⟩))
      fun dkR e6 cSmp ⟨h60, h61, h62, h66, h618, h619, h620, h622, h1', h2', h3', hcS⟩ => ?_
    refine (hFinish dkR e6 ({ steps := 2, heap := 4 } + cSmp)
      h60 h61 h62 h66 h618 h619 h620 h622
      (fun hInv => ⟨len32_le_maxB (Nat.le_of_eq h1') hInv.maxBGe,
        len32_le_maxB (Nat.le_of_eq h2') hInv.maxBGe,
        len32_le_maxB (Nat.le_of_eq h3') hInv.maxBGe⟩)
      (((CostLe.of_sh 2 4).add hcS).mono (by decide) (by decide) (by decide) (by decide))).conseq rfl
      fun out e' cU h => by
        simpa only [FCost.add_assoc] using h

end InitTail

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail
