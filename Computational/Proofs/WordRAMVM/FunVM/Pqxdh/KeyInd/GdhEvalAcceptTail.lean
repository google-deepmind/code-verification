/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers

/-! # Responder Finish Spec, Invariants, and Post-Patch Tail (`71` `gdhAcceptFinishFn`)

Defines `GdhRespUsedInv`, `pushAcceptRespState`, `gdhAcceptFinishSpec`, `acceptFinishTailStmt`,
and proves `eval_acceptFinishTail` (OPK consumption, `usedRecv*` + `seenKyberBaseKeys` update,
`findPartnerFn` over initiator sessions, optional `sampleDRKey96`, responder session insertion,
and response construction).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail

open _root_.SignalPqxdh (Bytes DRKey HandshakeHdr KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndResponse OpkEntry PrimQuery DdhQuery SigQuery PrincipalEntry QueryBudget SessionId Setup
  SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal OracleHandler
  evalFStmt evalPureAtom)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal idSampleDRKey96 optToFVal
  sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId keyIndRespToFVal
  sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  evalPurePrefix hdrBytesLe initSessToFVal opkEntryToFVal respSessToFVal seenKyberToFVal
  spkEntryToFVal tripleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (PartnerFields
  findPartnerSpec hasPartnerFields_init hasPartnerFields_resp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_q
  primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg idGdhFindPartner
  idGdhMapConsumeOpk)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv SigDdhCostBounded env_patch fgEntryBytesLe gdhFProg_get_findPartner
  gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted (eval_findPartner_gdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (computePosSpec
  fgFindMatchSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (len32_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (evalOk_seq_pureStmt
  eval_call_sampleDRKey96_gdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail (applyOptFgEntry
  pushInitFgEntry)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish (evalOk_seq_post)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers
  (eval_call_mapConsumeOpk_gdh)

public section

section AcceptTail

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
variable {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
variable {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
variable {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
variable {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
variable {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
variable {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost} {cS cB cH : Nat}

/-- Side invariant: every responder session's `(k, j, o/l)` is recorded in `usedRecvOPK` /
`usedRecvNoOPK`, ensuring `respSessions` ID uniqueness whenever `!hasTriple` holds. -/
@[expose] def GdhRespUsedInv {S : Setup} (vs : GdhVMState S) : Prop :=
  ∀ r ∈ vs.stA.st1.sim.base.respSessions,
    (∀ k j o, r.sid = .recvOPK k j o → (k.val, j.val, o.val) ∈ vs.stA.st1.sim.base.usedRecvOPK) ∧
    (∀ k j l, r.sid = .recvNoOPK k j l → (k.val, j.val, l.val) ∈ vs.stA.st1.sim.base.usedRecvNoOPK)

/-- Pure OPK consumption list map matching `gdhMapConsumeOpkFn`. -/
@[expose] def consumeOpksList (opks : List ((Nat × Nat × Nat) × OpkEntry)) (k j o : Nat) :
    List ((Nat × Nat × Nat) × OpkEntry) :=
  opks.map fun e => if e.1 == (k, j, o) then (e.1, { e.2 with consumed := true }) else e

/-- Pure helper constructing the final `GdhVMState` after recording an accepted responder session. -/
@[expose] def pushAcceptRespState {S : Setup} (vs : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr)
    (rEntry : KeyIndRespEntry S) : GdhVMState S :=
  let sim := vs.stA.st1.sim
  let base := sim.base
  let base' := { base with
    opkEntries := if isOpk then consumeOpksList base.opkEntries k.val j.val thirdVal else base.opkEntries
    usedRecvOPK := if isOpk then (k.val, j.val, thirdVal) :: base.usedRecvOPK else base.usedRecvOPK
    usedRecvNoOPK := if isOpk then base.usedRecvNoOPK else (k.val, j.val, thirdVal) :: base.usedRecvNoOPK
    seenKyberBaseKeys := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: base.seenKyberBaseKeys
    respSessions := rEntry :: base.respSessions }
  { vs with stA := { vs.stA with st1 := { vs.stA.st1 with sim := { sim with base := base' } } } }

/-- Monadic specification matching `gdhAcceptFinishFn opkMode` (`71`). -/
@[expose] def gdhAcceptFinishSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (opkMode : Bool) {S : Setup} (vs : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (ss dh4Check : Bytes) (senderHonest : Bool) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) := do
  let pos1 ← computePosSpec emitPrim [] bEntry.spkSk hdr.ikAPk bEntry.spkPk
  let pos2 ← computePosSpec emitPrim [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk
  let pos3 ← computePosSpec emitPrim [] bEntry.spkSk hdr.ekAPk bEntry.spkPk
  let pos4? : Option FgPoS ←
    if isOpk then
      if opkMode then
        let oe := oEntry?.getD ⟨[], [], false⟩
        let p4 ← computePosSpec emitPrim [] oe.opkSk hdr.ekAPk oe.opkPk
        pure (some p4)
      else
        let c4 ← emitPrim (.isCanonical dh4Check)
        pure (some (.secret dh4Check c4))
    else pure none
  let hit? ← fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL
  let (dk, e?) ← match hit? with
    | some dk => pure (dk, (none : Option FgPatchEntry))
    | none =>
      let dk ← sampleDRKey96VM (W := W)
      pure (dk, some (⟨pos1, pos2, pos3, pos4?, ss, dk⟩ : FgPatchEntry))
  let vs1 := applyOptFgEntry vs e?
  let opkPk? : Option Bytes := if isOpk then oEntry?.map OpkEntry.opkPk else none
  let rInit : KeyIndRespEntry S :=
    { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := opkPk?,
      pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonest,
      drKeyReal := dk, drKeyRand := dk, tested := false, revealed := false }
  let partner? ← findPartnerSpec emitPrim PartnerFields.ofInit vs1.stA.st1.sim.base.sessions
    (PartnerFields.ofResp rInit)
  let dkRand ← match partner? with
    | some s => pure s.drKeyRand
    | none => sampleDRKey96VM (W := W)
  let rEntry : KeyIndRespEntry S := { rInit with drKeyRand := dkRand }
  let vs' := pushAcceptRespState vs1 isOpk k j thirdVal hdr rEntry
  let resp : KeyIndResponse := if senderHonest then .acceptFreshResp else .drKeyResp dk
  pure (resp, vs')

/-- Exact tail of `gdhAcceptFinishFn` (`GdhProg.lean:550-563`) after `fgFindMatch` + optional
`fgL`/`fgSessL` update. -/
@[expose] def acceptFinishTailStmt : FStmt :=
  seqList [
    .ifTrue 1 (seqList [
      .getField 12 0 3, .call 12 idGdhMapConsumeOpk [12, 3, 4, 5], .setField 0 0 3 12,
      .mkTuple 12 [3, 4, 5], .getField 18 0 6, .mkCons 18 12 18, .setField 0 0 6 18,
      .mkTuple 18 [4, 5], .mkTuple 18 [3, 18], .mkTag 18 2 18, .getField 20 8 4, .mkTag 20 1 20])
      (seqList [.mkTuple 12 [3, 4, 5], .getField 18 0 7, .mkCons 18 12 18, .setField 0 0 7 18,
        .mkTuple 18 [4, 5], .mkTuple 18 [3, 18], .mkTag 18 3 18, .constUnit 20, .mkTag 20 0 20]),
    .mkTuple 12 [3, 15, 14, 13], .getField 21 0 8, .mkCons 21 12 21, .setField 0 0 8 21,
    .getField 21 7 5, .getField 23 2 9, .constBool 12 false,
    .mkTuple 18 [18, 22, 19, 20, 21, 11, 13, 16, 23, 17, 17, 12, 12],
    .getField 12 0 4, .call 19 idGdhFindPartner [12, 18], .getTag 9 19, .natOp 9 .eq 9 6,
    .ifTrue 9 (seqList [.getPay 19 19, .getField 19 19 10]) (.call 19 (cryptoBaseId + idSampleDRKey96) []),
    .setField 18 18 10 19, .getField 12 0 5, .mkCons 12 18 12, .setField 0 0 5 12,
    .ifTrue 23 (seqList [.constUnit 20, .mkTag 20 7 20, .mkTuple 0 [0, 20]])
      (seqList [.mkTag 20 8 17, .mkTuple 0 [0, 20]]) ]

private theorem consumeOpksList_keys_eq (opks : List ((Nat × Nat × Nat) × OpkEntry)) (k j o : Nat) :
    (consumeOpksList opks k j o).map Prod.fst = opks.map Prod.fst := by
  induction opks with
  | nil => rfl
  | cons a tl ih =>
    simp only [consumeOpksList, List.map_cons] at ih ⊢
    by_cases h : (a.1 == (k, j, o)) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true, ih]

private theorem consumeOpksList_len (opks : List ((Nat × Nat × Nat) × OpkEntry)) (k j o : Nat) :
    (consumeOpksList opks k j o).length = opks.length :=
  List.length_map _

private theorem consumeOpksList_mem {opks : List ((Nat × Nat × Nat) × OpkEntry)} {k j o : Nat}
    {p : (Nat × Nat × Nat) × OpkEntry} (hp : p ∈ consumeOpksList opks k j o) :
    ∃ e ∈ opks, p.1 = e.1 ∧ p.2.opkSk = e.2.opkSk ∧ p.2.opkPk = e.2.opkPk := by
  rw [consumeOpksList, List.mem_map] at hp
  rcases hp with ⟨e, he, rfl⟩
  cases h : (e.1 == (k, j, o))
  · exact ⟨e, he, by simp only [Bool.false_eq_true, ↓reduceIte],
      by simp only [Bool.false_eq_true, ↓reduceIte],
      by simp only [Bool.false_eq_true, ↓reduceIte]⟩
  · exact ⟨e, he, by simp only [↓reduceIte], by simp only [↓reduceIte], by simp only [↓reduceIte]⟩

private theorem gdhRespUsedInv_applyOptFgEntry {S : Setup} {vs : GdhVMState S}
    (hRU : GdhRespUsedInv vs) (e? : Option FgPatchEntry) :
    GdhRespUsedInv (applyOptFgEntry vs e?) := by
  cases e? <;> exact hRU

private theorem gdhRespUsedInv_pushAccept {S : Setup} {vs : GdhVMState S}
    (hRU : GdhRespUsedInv vs) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (hdr : HandshakeHdr) (rEntry : KeyIndRespEntry S)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ rEntry.sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ rEntry.sid = .recvNoOPK k j l)) :
    GdhRespUsedInv (pushAcceptRespState vs isOpk k j thirdVal hdr rEntry) := by
  intro r hr
  simp only [pushAcceptRespState, List.mem_cons] at hr ⊢
  rcases hr with rfl | hr
  · cases isOpk with
    | true =>
      rcases hSidInfo.1 rfl with ⟨o, rfl, hEq⟩
      refine ⟨fun k' j' o' h => ?_, fun k' j' l' h => (by rw [hEq] at h; cases h)⟩
      rw [hEq] at h; cases h
      simp only [↓reduceIte, List.mem_cons, true_or]
    | false =>
      rcases hSidInfo.2 rfl with ⟨l, rfl, hEq⟩
      refine ⟨fun k' j' o' h => (by rw [hEq] at h; cases h), fun k' j' l' h => ?_⟩
      rw [hEq] at h; cases h
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or]
  · rcases hRU r hr with ⟨h1, h2⟩
    cases isOpk with
    | true =>
      exact ⟨fun k' j' o' h => by simp only [↓reduceIte, List.mem_cons]; exact Or.inr (h1 k' j' o' h),
        fun k' j' l' h => by simp only [↓reduceIte]; exact h2 k' j' l' h⟩
    | false =>
      exact ⟨fun k' j' o' h => by simp only [Bool.false_eq_true, ↓reduceIte]; exact h1 k' j' o' h,
        fun k' j' l' h => by simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]; exact Or.inr (h2 k' j' l' h)⟩

private theorem structInv_pushAccept {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (hSt : GdhVMStructInv S mOn mOff vs) (e? : Option FgPatchEntry)
    (hE32 : ∀ e, e? = some e → e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr)
    (rEntry : KeyIndRespEntry S)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ rEntry.sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ rEntry.sid = .recvNoOPK k j l))
    (hNoSid : ∀ r ∈ vs.stA.st1.sim.base.respSessions, r.sid ≠ rEntry.sid) :
    GdhVMStructInv S (mOn + 1) mOff (pushAcceptRespState (applyOptFgEntry vs e?) isOpk k j thirdVal hdr rEntry) := by
  have hOpkK : ((if isOpk then consumeOpksList vs.stA.st1.sim.base.opkEntries k.val j.val thirdVal
      else vs.stA.st1.sim.base.opkEntries).map Prod.fst).Nodup ∧
      ∀ p ∈ (if isOpk then consumeOpksList vs.stA.st1.sim.base.opkEntries k.val j.val thirdVal
      else vs.stA.st1.sim.base.opkEntries), p.1.1 < S.N_id ∧ p.1.2.1 < S.N_recv ∧ p.1.2.2 < S.N_opk := by
    cases isOpk with
    | false => exact hSt.opkKeys
    | true =>
      refine ⟨by simp only [↓reduceIte, consumeOpksList_keys_eq]; exact hSt.opkKeys.1, fun p hp => ?_⟩
      simp only [↓reduceIte] at hp
      rcases consumeOpksList_mem hp with ⟨e, he, h1, _, _⟩
      rw [h1]; exact hSt.opkKeys.2 e he
  have hOpkL : (if isOpk then consumeOpksList vs.stA.st1.sim.base.opkEntries k.val j.val thirdVal
      else vs.stA.st1.sim.base.opkEntries).length ≤ mOn + 1 := by
    cases isOpk
    · exact Nat.le_trans hSt.opkLen (Nat.le_succ _)
    · simpa only [↓reduceIte, consumeOpksList_len] using Nat.le_trans hSt.opkLen (Nat.le_succ _)
  have hRespK : ((rEntry :: vs.stA.st1.sim.base.respSessions).map fun x => x.sid).Nodup ∧
      ∀ r ∈ rEntry :: vs.stA.st1.sim.base.respSessions,
        match r.sid with | .recvOPK _ _ _ | .recvNoOPK _ _ _ => True | _ => False := by
    refine ⟨List.nodup_cons.mpr ⟨fun hMem => ?_, hSt.respKeys.1⟩, fun r hr => ?_⟩
    · rw [List.mem_map] at hMem
      rcases hMem with ⟨r, hr, hEq⟩
      exact hNoSid r hr hEq
    · rcases List.mem_cons.mp hr with rfl | hr
      · cases isOpk with
        | true => rcases hSidInfo.1 rfl with ⟨o, _, hEq⟩; rw [hEq]; trivial
        | false => rcases hSidInfo.2 rfl with ⟨l, _, hEq⟩; rw [hEq]; trivial
      · exact hSt.respKeys.2 r hr
  have hSum : vs.stA.st1.sim.base.sessions.length + (rEntry :: vs.stA.st1.sim.base.respSessions).length ≤ mOn + 1 := by
    simp only [List.length_cons, ← Nat.add_assoc]; exact Nat.add_le_add_right hSt.sessSumLen 1
  have hFgSess : (applyOptFgEntry vs e?).fgSessL.length ≤
      vs.stA.st1.sim.base.sessions.length + (rEntry :: vs.stA.st1.sim.base.respSessions).length := by
    cases e? with
    | none => exact Nat.le_trans hSt.fgSessLen (Nat.add_le_add_left (Nat.le_succ _) _)
    | some e =>
      simp only [applyOptFgEntry, pushInitFgEntry, List.length_cons, ← Nat.add_assoc]
      exact Nat.add_le_add_right hSt.fgSessLen 1
  have hFgL : (applyOptFgEntry vs e?).stA.st1.sim.fgL.length ≤ mOff + (applyOptFgEntry vs e?).fgSessL.length := by
    cases e? with
    | none => exact hSt.fgLLen
    | some e =>
      simp only [applyOptFgEntry, pushInitFgEntry, List.length_cons, ← Nat.add_assoc]
      exact Nat.add_le_add_right hSt.fgLLen 1
  have hUOpkL : (if isOpk then (k.val, j.val, thirdVal) :: vs.stA.st1.sim.base.usedRecvOPK
      else vs.stA.st1.sim.base.usedRecvOPK).length ≤ mOn + 1 := by
    cases isOpk
    · exact Nat.le_trans hSt.usedOpkLen (Nat.le_succ _)
    · simpa only [↓reduceIte, List.length_cons] using Nat.add_le_add_right hSt.usedOpkLen 1
  have hUNoL : (if isOpk then vs.stA.st1.sim.base.usedRecvNoOPK
      else (k.val, j.val, thirdVal) :: vs.stA.st1.sim.base.usedRecvNoOPK).length ≤ mOn + 1 := by
    cases isOpk
    · simpa only [Bool.false_eq_true, ↓reduceIte, List.length_cons] using Nat.add_le_add_right hSt.usedNoLen 1
    · exact Nat.le_trans hSt.usedNoLen (Nat.le_succ _)
  have hUOpkK : ∀ t ∈ (if isOpk then (k.val, j.val, thirdVal) :: vs.stA.st1.sim.base.usedRecvOPK
      else vs.stA.st1.sim.base.usedRecvOPK), t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_opk := by
    intro t ht
    cases isOpk with
    | false => exact hSt.usedOpkKeys t ht
    | true =>
      simp only [↓reduceIte, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rcases hSidInfo.1 rfl with ⟨o, rfl, _⟩; exact ⟨k.isLt, j.isLt, o.isLt⟩
      · exact hSt.usedOpkKeys t ht
  have hUNoK : ∀ t ∈ (if isOpk then vs.stA.st1.sim.base.usedRecvNoOPK
      else (k.val, j.val, thirdVal) :: vs.stA.st1.sim.base.usedRecvNoOPK),
      t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_no_opk := by
    intro t ht
    cases isOpk with
    | true => exact hSt.usedNoKeys t ht
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rcases hSidInfo.2 rfl with ⟨l, rfl, _⟩; exact ⟨k.isLt, j.isLt, l.isLt⟩
      · exact hSt.usedNoKeys t ht
  have hSeenK : ∀ t ∈ (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: vs.stA.st1.sim.base.seenKyberBaseKeys,
      t.1 < S.N_id := fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht; exact k.isLt; exact hSt.seenKeys t ht
  have hFgLDk : ∀ e ∈ (applyOptFgEntry vs e?).stA.st1.sim.fgL,
      e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32 := by
    cases e? with
    | none => exact hSt.fgLDkLen
    | some e0 =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hE32 e rfl
      · exact hSt.fgLDkLen e he
  have hFgSessDk : ∀ e ∈ (applyOptFgEntry vs e?).fgSessL,
      e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32 := by
    cases e? with
    | none => exact hSt.fgSessDkLen
    | some e0 =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hE32 e rfl
      · exact hSt.fgSessDkLen e he
  cases e? with
  | none =>
    exact { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
      opkKeys := hOpkK, respKeys := hRespK, opkLen := hOpkL, sessSumLen := hSum,
      usedOpkLen := hUOpkL, usedNoLen := hUNoL,
      seenLen := by dsimp only [pushAcceptRespState, applyOptFgEntry]; rw [List.length_cons]; exact Nat.add_le_add_right hSt.seenLen 1,
      fgSessLen := hFgSess, fgLLen := hFgL, usedOpkKeys := hUOpkK, usedNoKeys := hUNoK,
      seenKeys := hSeenK, fgLDkLen := hFgLDk, fgSessDkLen := hFgSessDk }
  | some e0 =>
    exact { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
      opkKeys := hOpkK, respKeys := hRespK, opkLen := hOpkL, sessSumLen := hSum,
      usedOpkLen := hUOpkL, usedNoLen := hUNoL,
      seenLen := by dsimp only [pushAcceptRespState, applyOptFgEntry, pushInitFgEntry]; rw [List.length_cons]; exact Nat.add_le_add_right hSt.seenLen 1,
      fgSessLen := hFgSess, fgLLen := hFgL, usedOpkKeys := hUOpkK, usedNoKeys := hUNoK,
      seenKeys := hSeenK, fgLDkLen := hFgLDk, fgSessDkLen := hFgSessDk }

private theorem vmInv_pushAccept {S : Setup} {mOn mOff maxB : Nat} {vs : GdhVMState S}
    (hInv : GdhVMInv S mOn mOff maxB vs) (e? : Option FgPatchEntry)
    (hEB : ∀ e, e? = some e → fgEntryBytesLe maxB e)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr)
    (rEntry : KeyIndRespEntry S)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ rEntry.sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ rEntry.sid = .recvNoOPK k j l))
    (hNoSid : ∀ r ∈ vs.stA.st1.sim.base.respSessions, r.sid ≠ rEntry.sid)
    (hRB : rEntry.respIkPk.length ≤ maxB ∧ rEntry.spkPk.length ≤ maxB ∧
      (∀ pk, rEntry.opkPk? = some pk → pk.length ≤ maxB) ∧ rEntry.pqspkPk.length ≤ maxB ∧
      rEntry.hdr.ikAPk.length ≤ maxB ∧ rEntry.hdr.ekAPk.length ≤ maxB ∧ rEntry.hdr.kemCt.length ≤ maxB ∧
      rEntry.drKeyReal.rootKey.length ≤ maxB ∧ rEntry.drKeyReal.chainKey.length ≤ maxB ∧ rEntry.drKeyReal.pqrKey.length ≤ maxB ∧
      rEntry.drKeyRand.rootKey.length ≤ maxB ∧ rEntry.drKeyRand.chainKey.length ≤ maxB ∧ rEntry.drKeyRand.pqrKey.length ≤ maxB)
    (hEkB : hdr.ekAPk.length ≤ maxB) :
    GdhVMInv S (mOn + 1) mOff maxB (pushAcceptRespState (applyOptFgEntry vs e?) isOpk k j thirdVal hdr rEntry) := by
  have hSt' := structInv_pushAccept hInv.toStruct e?
    (fun e he => ⟨(hEB e he).2.2.2.2.2.1, (hEB e he).2.2.2.2.2.2.1, (hEB e he).2.2.2.2.2.2.2⟩)
    isOpk k j thirdVal hdr rEntry hSidInfo hNoSid
  have hOpkB : ∀ p ∈ (if isOpk then consumeOpksList vs.stA.st1.sim.base.opkEntries k.val j.val thirdVal
      else vs.stA.st1.sim.base.opkEntries), p.2.opkSk.length ≤ maxB ∧ p.2.opkPk.length ≤ maxB := by
    intro p hp
    cases isOpk with
    | false => exact hInv.opkBytes p hp
    | true =>
      simp only [↓reduceIte] at hp
      rcases consumeOpksList_mem hp with ⟨e, he, _, hSk, hPk⟩
      rw [hSk, hPk]; exact hInv.opkBytes e he
  have hRespB : ∀ r ∈ rEntry :: vs.stA.st1.sim.base.respSessions,
      r.respIkPk.length ≤ maxB ∧ r.spkPk.length ≤ maxB ∧
      (∀ pk, r.opkPk? = some pk → pk.length ≤ maxB) ∧ r.pqspkPk.length ≤ maxB ∧
      r.hdr.ikAPk.length ≤ maxB ∧ r.hdr.ekAPk.length ≤ maxB ∧ r.hdr.kemCt.length ≤ maxB ∧
      r.drKeyReal.rootKey.length ≤ maxB ∧ r.drKeyReal.chainKey.length ≤ maxB ∧ r.drKeyReal.pqrKey.length ≤ maxB ∧
      r.drKeyRand.rootKey.length ≤ maxB ∧ r.drKeyRand.chainKey.length ≤ maxB ∧ r.drKeyRand.pqrKey.length ≤ maxB :=
    fun r hr => by rcases List.mem_cons.mp hr with rfl | hr; exact hRB; exact hInv.respBytes r hr
  have hSeenB : ∀ t ∈ (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: vs.stA.st1.sim.base.seenKyberBaseKeys,
      t.2.2.2.length ≤ maxB := fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht; exact hEkB; exact hInv.seenBytes t ht
  have hFgLB : ∀ e ∈ (applyOptFgEntry vs e?).stA.st1.sim.fgL, fgEntryBytesLe maxB e := by
    cases e? with
    | none => exact hInv.fgLBytes
    | some e0 =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he; exact hEB e rfl; exact hInv.fgLBytes e he
  have hFgSessB : ∀ e ∈ (applyOptFgEntry vs e?).fgSessL, fgEntryBytesLe maxB e := by
    cases e? with
    | none => exact hInv.fgSessBytes
    | some e0 =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he; exact hEB e rfl; exact hInv.fgSessBytes e he
  cases e? with
  | none =>
    exact { hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
      opkKeys := hSt'.opkKeys, respKeys := hSt'.respKeys, opkLen := hSt'.opkLen,
      sessSumLen := hSt'.sessSumLen, usedOpkLen := hSt'.usedOpkLen, usedNoLen := hSt'.usedNoLen,
      seenLen := hSt'.seenLen, fgSessLen := hSt'.fgSessLen, fgLLen := hSt'.fgLLen,
      usedOpkKeys := hSt'.usedOpkKeys, usedNoKeys := hSt'.usedNoKeys, seenKeys := hSt'.seenKeys,
      opkBytes := hOpkB, respBytes := hRespB, seenBytes := hSeenB,
      fgLBytes := hFgLB, fgSessBytes := hFgSessB }
  | some e0 =>
    exact { hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
      opkKeys := hSt'.opkKeys, respKeys := hSt'.respKeys, opkLen := hSt'.opkLen,
      sessSumLen := hSt'.sessSumLen, usedOpkLen := hSt'.usedOpkLen, usedNoLen := hSt'.usedNoLen,
      seenLen := hSt'.seenLen, fgSessLen := hSt'.fgSessLen, fgLLen := hSt'.fgLLen,
      usedOpkKeys := hSt'.usedOpkKeys, usedNoKeys := hSt'.usedNoKeys, seenKeys := hSt'.seenKeys,
      opkBytes := hOpkB, respBytes := hRespB, seenBytes := hSeenB,
      fgLBytes := hFgLB, fgSessBytes := hFgSessB }

private def acceptPostOpkStmt : FStmt :=
  seqList [
    .mkTuple 12 [3, 15, 14, 13], .getField 21 0 8, .mkCons 21 12 21, .setField 0 0 8 21,
    .getField 21 7 5, .getField 23 2 9, .constBool 12 false,
    .mkTuple 18 [18, 22, 19, 20, 21, 11, 13, 16, 23, 17, 17, 12, 12],
    .getField 12 0 4, .call 19 idGdhFindPartner [12, 18], .getTag 9 19, .natOp 9 .eq 9 6,
    .ifTrue 9 (seqList [.getPay 19 19, .getField 19 19 10]) (.call 19 (cryptoBaseId + idSampleDRKey96) []),
    .setField 18 18 10 19, .getField 12 0 5, .mkCons 12 18 12, .setField 0 0 5 12,
    .ifTrue 23 (seqList [.constUnit 20, .mkTag 20 7 20, .mkTuple 0 [0, 20]])
      (seqList [.mkTag 20 8 17, .mkTuple 0 [0, 20]]) ]

private def acceptMidState {S : Setup} (vs1 : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) : GdhVMState S :=
  let sim := vs1.stA.st1.sim
  let base := sim.base
  let base' := { base with
    opkEntries := if isOpk then consumeOpksList base.opkEntries k.val j.val thirdVal else base.opkEntries
    usedRecvOPK := if isOpk then (k.val, j.val, thirdVal) :: base.usedRecvOPK else base.usedRecvOPK
    usedRecvNoOPK := if isOpk then base.usedRecvNoOPK else (k.val, j.val, thirdVal) :: base.usedRecvNoOPK }
  { vs1 with stA := { vs1.stA with st1 := { vs1.stA.st1 with sim := { sim with base := base' } } } }

private def acceptMid2State {S : Setup} (vs1 : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr) : GdhVMState S :=
  let m := acceptMidState vs1 isOpk k j thirdVal
  let sim := m.stA.st1.sim
  let base' := { sim.base with
    seenKyberBaseKeys := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: sim.base.seenKyberBaseKeys }
  { m with stA := { m.stA with st1 := { m.stA.st1 with sim := { sim with base := base' } } } }

private theorem gdhState_tuple_len (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : FVal) :
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15].length = 16 := rfl

private theorem respSess_tuple_len (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : FVal) :
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12].length = 13 := rfl

private theorem eval_acceptOpkBranch (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn fuel : Nat} (vs1 : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (oEntry? : Option OpkEntry) (hOpkLen : vs1.stA.st1.sim.base.opkEntries.length ≤ mOn)
    (hFuel : mOn + 2 ≤ fuel)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    {env : FEnv} (h0 : env 0 = gdhVMStateToFVal vs1) (h1 : env 1 = .bool isOpk)
    (h3 : env 3 = .nat k.val) (h4 : env 4 = .nat j.val) (h5 : env 5 = .nat thirdVal)
    (h8 : isOpk = true → ∃ oe, oEntry? = some oe ∧ env 8 = opkEntryToFVal (k.val, j.val, thirdVal) oe) :
    ∃ e1 c1, evalFStmt oracleSem (gdhFProg cfg S b) fuel
      (.ifTrue 1 (seqList [
        .getField 12 0 3, .call 12 idGdhMapConsumeOpk [12, 3, 4, 5], .setField 0 0 3 12,
        .mkTuple 12 [3, 4, 5], .getField 18 0 6, .mkCons 18 12 18, .setField 0 0 6 18,
        .mkTuple 18 [4, 5], .mkTuple 18 [3, 18], .mkTag 18 2 18, .getField 20 8 4, .mkTag 20 1 20])
        (seqList [.mkTuple 12 [3, 4, 5], .getField 18 0 7, .mkCons 18 12 18, .setField 0 0 7 18,
          .mkTuple 18 [4, 5], .mkTuple 18 [3, 18], .mkTag 18 3 18, .constUnit 20, .mkTag 20 0 20]))
      env = pure (some (e1, c1)) ∧
      e1 0 = gdhVMStateToFVal (acceptMidState vs1 isOpk k j thirdVal) ∧
      e1 18 = sessionIdToFVal sid ∧
      e1 20 = optToFVal FVal.bytes (if isOpk then oEntry?.map OpkEntry.opkPk else none) ∧
      (∀ v, v ≠ 0 → v ≠ 12 → v ≠ 18 → v ≠ 20 → e1 v = env v) ∧
      CostLe c1 0 (32 * mOn + 45) (6 * mOn + 32) (36 * mOn + 74) := by
  cases isOpk with
  | false =>
    rcases hSidInfo.2 rfl with ⟨l, rfl, rfl⟩
    rw [env_patch (env_patch (env_patch (env_patch (env_patch rfl h0) h1) h3) h4) h5]
    refine ⟨_, { steps := 1 } + { steps := 16, bulk := 16, heap := 41 },
      ShcrPureHelpers.evalFStmt_ifTrue_pure_false rfl
        (ShcrEvalBase.evalFStmt_of_evalPureBlock fuel (c := { steps := 16, bulk := 16, heap := 41 }) rfl),
      rfl, rfl, rfl, fun v h0' h12 h18 h20 => by simp only [Function.update_apply, h0', h12, h18, h20, ↓reduceIte],
      by decide, Nat.le_trans (by decide : 17 ≤ 45) (Nat.le_add_left _ _),
      Nat.le_trans (by decide : 16 ≤ 32) (Nat.le_add_left _ _),
      Nat.le_trans (by decide : 41 ≤ 74) (Nat.le_add_left _ _)⟩
  | true =>
    rcases hSidInfo.1 rfl with ⟨o, rfl, rfl⟩
    rcases h8 rfl with ⟨oe, rfl, h8v⟩
    have hGet : evalPureBlock (.getField 12 0 3) env =
        some (Function.update env 12 (.list (vs1.stA.st1.sim.base.opkEntries.map fun e => opkEntryToFVal e.1 e.2)),
          { steps := 1 }) := by rw [env_patch rfl h0]; rfl
    have hFuelOpk : vs1.stA.st1.sim.base.opkEntries.length + 2 ≤ fuel :=
      Nat.le_trans (Nat.add_le_add_right hOpkLen 2) hFuel
    let eA := Function.update env 12 (.list (vs1.stA.st1.sim.base.opkEntries.map fun e => opkEntryToFVal e.1 e.2))
    rcases eval_call_mapConsumeOpk_gdh (oracleSem := oracleSem) cfg S b
      (dst := 12) (vOpks := 12) (vU := 3) (vJ := 4) (vO := 5)
      (opks := vs1.stA.st1.sim.base.opkEntries) (u := k.val) (j := j.val) (o := o.val) (env := eA)
      hFuelOpk (by simp only [eA, Function.update_apply, ↓reduceIte])
      (by simp only [eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h3])
      (by simp only [eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h4])
      (by simp only [eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h5]) with
      ⟨cMap, hEvMap, hcMap⟩
    let eB := Function.update eA 12 (.list ((consumeOpksList vs1.stA.st1.sim.base.opkEntries k.val j.val o.val).map
      fun e => opkEntryToFVal e.1 e.2))
    have hB0 : eB 0 = gdhVMStateToFVal vs1 := by simp only [eB, eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h0]
    have hB3 : eB 3 = .nat k.val := by simp only [eB, eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h3]
    have hB4 : eB 4 = .nat j.val := by simp only [eB, eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h4]
    have hB5 : eB 5 = .nat o.val := by simp only [eB, eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h5]
    have hB8 : eB 8 = opkEntryToFVal (k.val, j.val, o.val) oe := by
      simp only [eB, eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h8v]
    have hB12 : eB 12 = .list ((consumeOpksList vs1.stA.st1.sim.base.opkEntries k.val j.val o.val).map
        fun e => opkEntryToFVal e.1 e.2) := by simp only [eB, Function.update_apply, ↓reduceIte]
    have hRest : ∃ e1, evalPureBlock (seqList [
        .setField 0 0 3 12, .mkTuple 12 [3, 4, 5], .getField 18 0 6, .mkCons 18 12 18,
        .setField 0 0 6 18, .mkTuple 18 [4, 5], .mkTuple 18 [3, 18], .mkTag 18 2 18,
        .getField 20 8 4, .mkTag 20 1 20]) eB = some (e1, { steps := 17, bulk := 32, heap := 58 }) ∧
        e1 0 = gdhVMStateToFVal (acceptMidState vs1 true k j o.val) ∧
        e1 18 = sessionIdToFVal (.recvOPK k j o) ∧
        e1 20 = optToFVal FVal.bytes (some oe.opkPk) ∧
        (∀ v, v ≠ 0 → v ≠ 12 → v ≠ 18 → v ≠ 20 → e1 v = eB v) := by
      rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl hB0) hB3) hB4) hB5) hB8) hB12]
      exact ⟨_, rfl, by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
        gdhVMStateToFVal, acceptMidState, consumeOpksList_len]; rfl,
        rfl, rfl, fun v h0' h12 h18 h20 => by simp only [Function.update_apply, h0', h12, h18, h20, ↓reduceIte]⟩
    rcases hRest with ⟨e1, hRest, h10, h118, h120, h1P⟩
    have hSL : seqList [
        .getField 12 0 3, .call 12 idGdhMapConsumeOpk [12, 3, 4, 5], .setField 0 0 3 12,
        .mkTuple 12 [3, 4, 5], .getField 18 0 6, .mkCons 18 12 18, .setField 0 0 6 18,
        .mkTuple 18 [4, 5], .mkTuple 18 [3, 18], .mkTag 18 2 18, .getField 20 8 4, .mkTag 20 1 20] =
        .seq (.getField 12 0 3) (.seq (.call 12 idGdhMapConsumeOpk [12, 3, 4, 5]) (seqList [
          .setField 0 0 3 12, .mkTuple 12 [3, 4, 5], .getField 18 0 6, .mkCons 18 12 18,
          .setField 0 0 6 18, .mkTuple 18 [4, 5], .mkTuple 18 [3, 18], .mkTag 18 2 18,
          .getField 20 8 4, .mkTag 20 1 20])) := rfl
    rw [hSL]
    refine ⟨e1, { steps := 1 } + ({ steps := 1 } + (cMap + { steps := 17, bulk := 32, heap := 58 })),
      ShcrPureHelpers.evalFStmt_ifTrue_pure_true h1
        (ShcrPureHelpers.evalFStmt_seq_pure (ShcrEvalBase.evalFStmt_of_evalPureBlock fuel hGet)
          (ShcrPureHelpers.evalFStmt_seq_pure hEvMap (ShcrEvalBase.evalFStmt_of_evalPureBlock fuel hRest))),
      h10, h118, h120,
      fun v h0' h12 h18 h20 => (h1P v h0' h12 h18 h20).trans
        (by simp only [eB, eA, Function.update_apply, h12, ↓reduceIte]),
      (CostLe.of_step1.add (CostLe.of_step1.add ((hcMap.mono (Nat.le_refl _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hOpkLen) 26) (Nat.mul_le_mul_left 6 hOpkLen)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 36 hOpkLen) 16)).add
        (CostLe.of_step (s := 17) (b := 32) (h := 58))))).poly_mono [mOn]
        (q1 := 0 + (0 + (0 + 0))) (q2 := 0)
        (s1 := 1 + (1 + (32 * nv 0 + 26 + 17))) (s2 := 32 * nv 0 + 45)
        (b1 := 0 + (0 + (6 * nv 0 + 32))) (b2 := 6 * nv 0 + 32)
        (h1 := 0 + (0 + (36 * nv 0 + 16 + 58))) (h2 := 36 * nv 0 + 74)⟩

private theorem eval_acceptPostOpk_prefix {S : Setup} (vs1 : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes)
    (hdr : HandshakeHdr) (senderHonest : Bool) (dk : DRKey) {e1 : FEnv}
    (h0 : e1 0 = gdhVMStateToFVal (acceptMidState vs1 isOpk k j thirdVal))
    (h2 : ∃ fs, e1 2 = .tuple fs ∧ fs[9]? = some (.bool senderHonest))
    (h3 : e1 3 = .nat k.val) (h7 : e1 7 = spkEntryToFVal (k.val, j.val) bEntry)
    (h11 : e1 11 = .bytes hdr.ikAPk) (h13 : e1 13 = .bytes hdr.ekAPk)
    (h14 : e1 14 = .nat hdr.spkId.toNat) (h15 : e1 15 = .nat hdr.pqspkId.toNat)
    (h16 : e1 16 = .bytes hdr.kemCt) (h17 : e1 17 = drKeyToFVal dk)
    (h18 : e1 18 = sessionIdToFVal sid) (h19 : e1 19 = .bytes bEntry.spkPk)
    (h20 : e1 20 = optToFVal FVal.bytes opkPk?) (h22 : e1 22 = .bytes kEntry.ikAPk) :
    let rInit : KeyIndRespEntry S :=
      { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := opkPk?,
        pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonest,
        drKeyReal := dk, drKeyRand := dk, tested := false, revealed := false }
    ∃ e2 c2, evalPurePrefix 9 acceptPostOpkStmt e1 {} =
      some (.seq (.call 19 idGdhFindPartner [12, 18])
        (.seq (.getTag 9 19) (.seq (.natOp 9 .eq 9 6)
          (.seq (.ifTrue 9 (seqList [.getPay 19 19, .getField 19 19 10])
            (.call 19 (cryptoBaseId + idSampleDRKey96) []))
            (seqList [.setField 18 18 10 19, .getField 12 0 5, .mkCons 12 18 12, .setField 0 0 5 12,
              .ifTrue 23 (seqList [.constUnit 20, .mkTag 20 7 20, .mkTuple 0 [0, 20]])
                (seqList [.mkTag 20 8 17, .mkTuple 0 [0, 20]])])))), e2, c2) ∧
      e2 0 = gdhVMStateToFVal (acceptMid2State vs1 isOpk k j thirdVal hdr) ∧
      e2 12 = .list (vs1.stA.st1.sim.base.sessions.map initSessToFVal) ∧
      e2 18 = respSessToFVal rInit ∧ e2 23 = .bool senderHonest ∧
      (∀ v, v ≠ 0 → v ≠ 12 → v ≠ 18 → v ≠ 21 → v ≠ 23 → e2 v = e1 v) ∧
      CostLe c2 0 26 16 44 := by
  rcases h2 with ⟨fs, h2t, h29⟩
  exact ⟨_, { steps := 26, bulk := 16, heap := 44 },
    by simp only [acceptPostOpkStmt, seqList, evalPurePrefix, evalPureBlock, evalPureAtom,
      h0, h2t, h29, h3, h7, h11, h13, h14, h15, h16, h17, h18, h19, h20, h22,
      gdhVMStateToFVal, acceptMidState, spkEntryToFVal,
      List.map_cons, List.map_nil, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set, gdhState_tuple_len,
      Nat.reduceLT, Option.map_some, HAdd.hAdd, Add.add, FCost.add]; rfl,
    by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, gdhVMStateToFVal,
      acceptMidState, acceptMid2State, seenKyberToFVal, List.map_cons]; rfl,
    by simp only [Function.update_apply, ↓reduceIte],
    by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, respSessToFVal],
    by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte],
    fun v h0' h12 h18' h21 h23 => by simp only [Function.update_apply, h0', h12, h18', h21, h23, ↓reduceIte],
    ⟨by decide, by decide, by decide, by decide⟩⟩

private theorem eval_acceptFinal_block {S : Setup} (vs1 : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr)
    (rInit : KeyIndRespEntry S) (dkRand : DRKey) {e4 : FEnv}
    (h0 : e4 0 = gdhVMStateToFVal (acceptMid2State vs1 isOpk k j thirdVal hdr))
    (h17 : e4 17 = drKeyToFVal rInit.drKeyReal) (h18 : e4 18 = respSessToFVal rInit)
    (h19 : e4 19 = drKeyToFVal dkRand) (h23 : e4 23 = .bool rInit.senderHonest) :
    let rEntry : KeyIndRespEntry S := { rInit with drKeyRand := dkRand }
    let vs' := pushAcceptRespState vs1 isOpk k j thirdVal hdr rEntry
    let resp : KeyIndResponse := if rInit.senderHonest then .acceptFreshResp else .drKeyResp rInit.drKeyReal
    ∃ eF cF, evalPureBlock (seqList [
        .setField 18 18 10 19, .getField 12 0 5, .mkCons 12 18 12, .setField 0 0 5 12,
        .ifTrue 23 (seqList [.constUnit 20, .mkTag 20 7 20, .mkTuple 0 [0, 20]])
          (seqList [.mkTag 20 8 17, .mkTuple 0 [0, 20]])]) e4 = some (eF, cF) ∧
      eF 0 = .tuple [gdhVMStateToFVal vs', keyIndRespToFVal resp] ∧
      CostLe cF 0 10 29 44 := by
  rcases rInit with ⟨sid0, ik0, spk0, opk0, pq0, hdr0, sh0, dkr0, dkrd0, t0, rev0⟩
  rw [env_patch (env_patch (env_patch (env_patch (env_patch rfl h0) h17) h18) h19) h23]
  cases sh0
  · exact ⟨_, { steps := 9, bulk := 29, heap := 43 }, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨_, { steps := 10, bulk := 29, heap := 44 }, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- Exact evaluation theorem for `acceptFinishTailStmt` (`GdhProg.lean:550-563`). -/
theorem eval_acceptFinishTail
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (e? : Option FgPatchEntry) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (senderHonest : Bool) (dk : DRKey)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hNoSid : ∀ r ∈ vs.stA.st1.sim.base.respSessions, r.sid ≠ sid)
    (hSt : GdhVMStructInv S mOn mOff vs) (hRU : GdhRespUsedInv vs)
    (hE32 : ∀ e, e? = some e → e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32)
    (hDk32 : dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)
    (hFuel : mOn + 4 ≤ fuel)
    {env : FEnv}
    (h0 : env 0 = gdhVMStateToFVal (applyOptFgEntry vs e?)) (h1 : env 1 = .bool isOpk)
    (h2 : ∃ fs, env 2 = .tuple fs ∧ fs[9]? = some (.bool senderHonest))
    (h3 : env 3 = .nat k.val) (h4 : env 4 = .nat j.val) (h5 : env 5 = .nat thirdVal)
    (h6 : env 6 = .nat 1) (h7 : env 7 = spkEntryToFVal (k.val, j.val) bEntry)
    (h8 : isOpk = true → ∃ oe, oEntry? = some oe ∧ env 8 = opkEntryToFVal (k.val, j.val, thirdVal) oe)
    (h11 : env 11 = .bytes hdr.ikAPk) (h13 : env 13 = .bytes hdr.ekAPk)
    (h14 : env 14 = .nat hdr.spkId.toNat) (h15 : env 15 = .nat hdr.pqspkId.toNat)
    (h16 : env 16 = .bytes hdr.kemCt) (h17 : env 17 = drKeyToFVal dk)
    (h19 : env 19 = .bytes bEntry.spkPk) (h22 : env 22 = .bytes kEntry.ikAPk) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel acceptFinishTailStmt env
      (do
        let vs1 := applyOptFgEntry vs e?
        let opkPk? : Option Bytes := if isOpk then oEntry?.map OpkEntry.opkPk else none
        let rInit : KeyIndRespEntry S :=
          { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := opkPk?,
            pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonest,
            drKeyReal := dk, drKeyRand := dk, tested := false, revealed := false }
        let partner? ← findPartnerSpec emitPrim PartnerFields.ofInit vs1.stA.st1.sim.base.sessions
          (PartnerFields.ofResp rInit)
        let dkRand ← match partner? with
          | some s => pure s.drKeyRand
          | none => sampleDRKey96VM (W := W)
        let rEntry : KeyIndRespEntry S := { rInit with drKeyRand := dkRand }
        let vs' := pushAcceptRespState vs1 isOpk k j thirdVal hdr rEntry
        let resp : KeyIndResponse := if senderHonest then .acceptFreshResp else .drKeyResp dk
        pure (resp, vs'))
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ GdhRespUsedInv res.2 ∧ c.q ≤ 8 * mOn ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          (∀ e, e? = some e → fgEntryBytesLe maxB e) →
          kEntry.ikAPk.length ≤ maxB → bEntry.spkPk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
          (∀ oe, isOpk = true → oEntry? = some oe → oe.opkPk.length ≤ maxB) →
          hdrBytesLe maxB hdr →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c (8 * mOn)
            (8 * mOn * primUnitStep (cS + 2) maxB + 130 * mOn + 240)
            (8 * mOn * primUnitBulk cB maxB + 8 * mOn * maxB + 96)
            (8 * mOn * primUnitHeap (cH + 3) maxB + 134 * mOn + 320))) := by
  let vs1 := applyOptFgEntry vs e?
  have hBaseEq : vs1.stA.st1.sim.base = vs.stA.st1.sim.base := by cases e? <;> rfl
  have hOpkL : vs1.stA.st1.sim.base.opkEntries.length ≤ mOn := by rw [hBaseEq]; exact hSt.opkLen
  have hSessL : vs1.stA.st1.sim.base.sessions.length ≤ mOn := by rw [hBaseEq]; exact hSt.sessLen
  have hFuel2 : mOn + 2 ≤ fuel := Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 4) mOn) hFuel
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 mOn) hFuel)
  obtain ⟨f0, hFuelEq⟩ := Nat.exists_eq_add_of_le' hFuel1
  have hFuelP : vs1.stA.st1.sim.base.sessions.length + 3 ≤ f0 := by
    have hF := hFuel; rw [hFuelEq] at hF
    exact Nat.le_trans (Nat.add_le_add_right hSessL 3) (Nat.le_of_succ_le_succ hF)
  dsimp only [acceptFinishTailStmt, seqList]
  rcases eval_acceptOpkBranch (oracleSem := oracleSem) cfg S b vs1 isOpk k j thirdVal sid oEntry?
    hOpkL hFuel2 hSidInfo h0 h1 h3 h4 h5 h8 with ⟨e1, c1, hEv1, h10, h118, h120, h1Pres, hc1⟩
  refine evalOk_seq_pureStmt hEv1 ?_
  let opkPk? : Option Bytes := if isOpk then oEntry?.map OpkEntry.opkPk else none
  let rInit : KeyIndRespEntry S :=
    { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := opkPk?,
      pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonest,
      drKeyReal := dk, drKeyRand := dk, tested := false, revealed := false }
  rcases eval_acceptPostOpk_prefix vs1 isOpk k j thirdVal sid kEntry bEntry opkPk? hdr senderHonest dk
    (e1 := e1) h10 (by rw [h1Pres 2 (by decide) (by decide) (by decide) (by decide)]; exact h2)
    (by rw [h1Pres 3 (by decide) (by decide) (by decide) (by decide), h3])
    (by rw [h1Pres 7 (by decide) (by decide) (by decide) (by decide), h7])
    (by rw [h1Pres 11 (by decide) (by decide) (by decide) (by decide), h11])
    (by rw [h1Pres 13 (by decide) (by decide) (by decide) (by decide), h13])
    (by rw [h1Pres 14 (by decide) (by decide) (by decide) (by decide), h14])
    (by rw [h1Pres 15 (by decide) (by decide) (by decide) (by decide), h15])
    (by rw [h1Pres 16 (by decide) (by decide) (by decide) (by decide), h16])
    (by rw [h1Pres 17 (by decide) (by decide) (by decide) (by decide), h17])
    h118 (by rw [h1Pres 19 (by decide) (by decide) (by decide) (by decide), h19])
    h120 (by rw [h1Pres 22 (by decide) (by decide) (by decide) (by decide), h22]) with
    ⟨e2, c2, hPre2, h20, h212, h218, h223, h2Pres, hc2⟩
  refine EvalOk.peel_prefix hPre2 ?_
  have hFP : EvalOk oracleSem (gdhFProg cfg S b) fuel (.call 19 idGdhFindPartner [12, 18]) e2
      (findPartnerSpec emitPrim PartnerFields.ofInit vs1.stA.st1.sim.base.sessions (PartnerFields.ofResp rInit))
      (fun res e' c =>
        e' = Function.update e2 19 (optToFVal initSessToFVal res) ∧
        (∀ s, res = some s → s ∈ vs1.stA.st1.sim.base.sessions) ∧ c.q ≤ 8 * mOn ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          (PartnerFields.ofResp rInit).bytesLe maxB →
          CostLe c (8 * mOn)
            (mOn * (8 * primUnitStep (cS + 2) maxB + 95) + 16)
            (mOn * (8 * primUnitBulk cB maxB + 7 * maxB))
            (mOn * (8 * primUnitHeap (cH + 3) maxB + 95) + 12))) := by
    rw [hFuelEq]
    refine EvalOk.call (gdhFProg_get_findPartner cfg S b) rfl ?_
    have hArgs : [12, 18].map e2 =
        [.list (vs1.stA.st1.sim.base.sessions.map initSessToFVal), respSessToFVal rInit] := by
      simp only [List.map_cons, List.map_nil, h212, h218]; rfl
    rw [hArgs]
    refine (eval_findPartner_gdh (oracleSem := oracleSem) hO hC cfg S b initSessToFVal
      PartnerFields.ofInit hasPartnerFields_init vs1.stA.st1.sim.base.sessions
      (hasPartnerFields_resp rInit) hFuelP).conseq rfl ?_
    intro res e0 c0 ⟨he0, hMem, hq0, hC0⟩
    refine ⟨by rw [he0], hMem,
      by simpa only [fcost_add_q, Nat.zero_add] using Nat.le_trans hq0 (Nat.mul_le_mul_left 8 hSessL), ?_⟩
    intro maxB hES hInv hTgtB
    rcases hC0 hES hInv.maxBGe hTgtB (fun s hs => by
      rw [hBaseEq] at hs; exact GdhEvalBase.PartnerFields.ofInit_bytesLe_gdh hInv hs) with ⟨hs, hb, hh⟩
    exact (CostLe.add_call (k := 4) (⟨hq0, hs, hb, hh⟩ : CostLe c0 _ _ _ _)).mono
      (Nat.mul_le_mul_left 8 hSessL)
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hSessL) 16)
      (Nat.mul_le_mul_right _ hSessL)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSessL) 12)
  refine evalOk_seq_post hFP ?_
  intro partner? e3 cFP ⟨he3, hPartMem, hqFP, hCFP⟩
  have h36 : e3 6 = .nat 1 := by
    rw [he3]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    rw [h2Pres 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      h1Pres 6 (by decide) (by decide) (by decide) (by decide), h6]
  have hTagP := GdhEvalHandshakeHelpers.eval_optIsSome_prefix initSessToFVal partner? 9 19 9 6
    (.seq (.ifTrue 9 (seqList [.getPay 19 19, .getField 19 19 10])
        (.call 19 (cryptoBaseId + idSampleDRKey96) []))
      (seqList [.setField 18 18 10 19, .getField 12 0 5, .mkCons 12 18 12, .setField 0 0 5 12,
        .ifTrue 23 (seqList [.constUnit 20, .mkTag 20 7 20, .mkTuple 0 [0, 20]])
          (seqList [.mkTag 20 8 17, .mkTuple 0 [0, 20]])])) (e := e3)
    (by simp only [he3, Function.update_apply, ↓reduceIte]) h36 (by decide)
  refine EvalOk.peel_prefix hTagP ?_
  let e3' := Function.update (Function.update e3 9 (.nat (if partner?.isSome then 1 else 0)))
    9 (.bool partner?.isSome)
  have hDkStep : EvalOk oracleSem (gdhFProg cfg S b) fuel
      (.ifTrue 9 (seqList [.getPay 19 19, .getField 19 19 10]) (.call 19 (cryptoBaseId + idSampleDRKey96) [])) e3'
      (match partner? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W))
      (fun dkRand e4 cDk =>
        e4 = Function.update e3' 19 (drKeyToFVal dkRand) ∧
        (∀ {maxB}, GdhVMInv S mOn mOff maxB vs →
          dkRand.rootKey.length ≤ maxB ∧ dkRand.chainKey.length ≤ maxB ∧ dkRand.pqrKey.length ≤ maxB) ∧
        CostLe cDk 0 112 0 114) := by
    cases hPEq : partner? with
    | some s =>
      refine EvalOk.ifTrue_true (by simp only [e3', hPEq, Function.update_apply, ↓reduceIte, Option.isSome_some]) ?_
      have hBlk : evalPureBlock (seqList [.getPay 19 19, .getField 19 19 10]) e3' =
          some (Function.update (Function.update e3' 19 (initSessToFVal s)) 19 (drKeyToFVal s.drKeyRand),
            { steps := 2 }) := by
        have h19s : e3' 19 = optToFVal initSessToFVal (some s) := by
          simp only [e3', he3, hPEq, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        simp only [seqList, evalPureBlock, evalPureAtom, h19s, optToFVal, initSessToFVal,
          Function.update_apply, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
          HAdd.hAdd, Add.add, FCost.add]; rfl
      refine EvalOk.of_evalPureBlock hBlk ⟨?_, fun hInv => ?_, ⟨by decide, by decide, by decide, by decide⟩⟩
      · funext v; by_cases hv : v = 19 <;> simp only [Function.update_apply, hv, ↓reduceIte]
      · have hsM : s ∈ vs.stA.st1.sim.base.sessions := by rw [← hBaseEq]; exact hPartMem s hPEq
        have hb := hInv.sessBytes s hsM
        exact ⟨hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | none =>
      refine EvalOk.ifTrue_false (by simp only [e3', hPEq, Function.update_apply, ↓reduceIte, Option.isSome_none]) ?_
      refine (eval_call_sampleDRKey96_gdh (oracleSem := oracleSem) cfg S b hFuel1).conseq rfl ?_
      intro dkRand e4 cS ⟨he4, hDkR, hDkC, hDkP, hCS⟩
      refine ⟨he4, fun hInv => ⟨len32_le_maxB (Nat.le_of_eq hDkR) hInv.maxBGe,
        len32_le_maxB (Nat.le_of_eq hDkC) hInv.maxBGe,
        len32_le_maxB (Nat.le_of_eq hDkP) hInv.maxBGe⟩,
        (CostLe.of_step1.add hCS).mono (by decide) (by decide) (by decide) (by decide)⟩
  refine EvalOk.conseq (comp :=
      (match partner? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W)) >>=
        fun dkRand => pure (if senderHonest then KeyIndResponse.acceptFreshResp else .drKeyResp dk,
          pushAcceptRespState vs1 isOpk k j thirdVal hdr { rInit with drKeyRand := dkRand }))
    ?_ (by cases partner? <;> rfl) (fun _ _ _ h => h)
  refine evalOk_seq_post hDkStep ?_
  intro dkRand e4 cDk ⟨he4, hDkRandB, hcDk⟩
  have h40 : e4 0 = gdhVMStateToFVal (acceptMid2State vs1 isOpk k j thirdVal hdr) := by
    simp only [he4, e3', he3, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h20]
  have h417 : e4 17 = drKeyToFVal rInit.drKeyReal := by
    simp only [he4, e3', he3, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    rw [h2Pres 17 (by decide) (by decide) (by decide) (by decide) (by decide),
      h1Pres 17 (by decide) (by decide) (by decide) (by decide), h17]
  have h418 : e4 18 = respSessToFVal rInit := by
    simp only [he4, e3', he3, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h218]; rfl
  have h419 : e4 19 = drKeyToFVal dkRand := by simp only [he4, Function.update_apply, ↓reduceIte]
  have h423 : e4 23 = .bool rInit.senderHonest := by
    simp only [he4, e3', he3, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h223]; rfl
  rcases eval_acceptFinal_block vs1 isOpk k j thirdVal hdr rInit dkRand h40 h417 h418 h419 h423 with
    ⟨eF, cF, hFinBlk, heF0, hcF⟩
  refine EvalOk.of_evalPureBlock hFinBlk ⟨heF0, ?_, ?_, ?_, ?_⟩
  · exact structInv_pushAccept hSt e? hE32 isOpk k j thirdVal hdr { rInit with drKeyRand := dkRand } hSidInfo hNoSid
  · exact gdhRespUsedInv_pushAccept (gdhRespUsedInv_applyOptFgEntry hRU e?) isOpk k j thirdVal hdr
      { rInit with drKeyRand := dkRand } hSidInfo
  · simp only [fcost_add_q, Nat.eq_zero_of_le_zero hc1.1, Nat.eq_zero_of_le_zero hc2.1,
      Nat.eq_zero_of_le_zero hcDk.1, Nat.eq_zero_of_le_zero hcF.1, Nat.zero_add, Nat.add_zero]
    exact hqFP
  · intro maxB hES hInv hEB hIkB hSpkB hPqB hOpkB hHdrB
    have hOpkPkB : ∀ pk, opkPk? = some pk → pk.length ≤ maxB := by
      intro pk hpk
      cases isOpk with
      | false => simp only [opkPk?, Bool.false_eq_true, ↓reduceIte] at hpk; cases hpk
      | true =>
        simp only [opkPk?, ↓reduceIte] at hpk
        cases hOEq : oEntry? with
        | none => rw [hOEq] at hpk; cases hpk
        | some oe =>
          rw [hOEq, Option.map_some, Option.some.injEq] at hpk
          rw [← hpk]; exact hOpkB oe rfl hOEq
    have hDkB : dk.rootKey.length ≤ maxB ∧ dk.chainKey.length ≤ maxB ∧ dk.pqrKey.length ≤ maxB :=
      ⟨len32_le_maxB (Nat.le_of_eq hDk32.1) hInv.maxBGe,
       len32_le_maxB (Nat.le_of_eq hDk32.2.1) hInv.maxBGe,
       len32_le_maxB (Nat.le_of_eq hDk32.2.2) hInv.maxBGe⟩
    have hDRB := hDkRandB hInv
    have hTgtB : (PartnerFields.ofResp rInit).bytesLe maxB :=
      ⟨hIkB, hSpkB, hOpkPkB, hPqB, hHdrB.1, hHdrB.2.1, hHdrB.2.2⟩
    refine ⟨vmInv_pushAccept hInv e? hEB isOpk k j thirdVal hdr { rInit with drKeyRand := dkRand }
        hSidInfo hNoSid ⟨hIkB, hSpkB, hOpkPkB, hPqB, hHdrB.1, hHdrB.2.1, hHdrB.2.2,
          hDkB.1, hDkB.2.1, hDkB.2.2, hDRB.1, hDRB.2.1, hDRB.2.2⟩ hHdrB.2.1,
      by cases senderHonest; exact hDkB; trivial, ?_⟩
    have h6Le : 6 ≤ maxB := Nat.le_trans (by decide : 6 ≤ 2 ^ 17) hInv.maxBGe
    obtain ⟨dM, hdM⟩ := Nat.exists_eq_add_of_le h6Le
    have hTot := (hc1.add (hc2.add ((hCFP hES hInv hTgtB).add ((CostLe.of_sh 2 4).add (hcDk.add hcF)))))
    rw [hdM] at hTot ⊢
    exact hTot.poly_mono [mOn, dM, primUnitStep (cS + 2) (6 + dM), primUnitBulk cB (6 + dM), primUnitHeap (cH + 3) (6 + dM)]
      (q1 := 0 + (0 + (8 * nv 0 + (0 + (0 + 0))))) (q2 := 8 * nv 0)
      (s1 := (32 * nv 0 + 45) + (26 + ((nv 0 * (8 * nv 2 + 95) + 16) + (2 + (112 + 10)))))
      (s2 := 8 * nv 0 * nv 2 + 130 * nv 0 + 240)
      (b1 := (6 * nv 0 + 32) + (16 + (nv 0 * (8 * nv 3 + 7 * (6 + nv 1)) + (0 + (0 + 29)))))
      (b2 := 8 * nv 0 * nv 3 + 8 * nv 0 * (6 + nv 1) + 96)
      (h1 := (36 * nv 0 + 74) + (44 + ((nv 0 * (8 * nv 4 + 95) + 12) + (4 + (114 + 44)))))
      (h2 := 8 * nv 0 * nv 4 + 134 * nv 0 + 320)

end AcceptTail

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail
