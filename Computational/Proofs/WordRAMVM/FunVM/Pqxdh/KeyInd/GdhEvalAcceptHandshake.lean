/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptCrypto
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptPre
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import

/-!
# FunVM KeyInd `Gdh` Accept Handshake Evaluation (`gdhHandleAcceptFn`, fn `72`)

Proves exact monadic evaluation (`eval_gdhHandleAcceptFn`) of `gdhHandleAcceptFn cfg.opkMode` (`72`),
composing `GdhEvalAcceptPre` (header/sender/OPK checks) and `GdhEvalAcceptCrypto` (post-lookup
crypto checks + `gdhAcceptFinishFn`), preserving `GdhVMStructInv`, `GdhRespUsedInv`, `GdhVMInv`,
and `respBytesLe`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake

open _root_.SignalPqxdh (Bytes DdhQuery HandshakeHdr KeyIndResponse OpkEntry PrimQuery
  QueryBudget SessionId Setup SigQuery primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal
  OracleHandler evalFStmt evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (idPrimPow8 optToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId handshakeHdrToFVal
  keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalFStmt_of_evalPureAtom
  evalPureBlock evalPurePrefix hdrBytesLe opkEntryToFVal prinEntryToFVal seenKyberToFVal
  spkEntryToFVal tripleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_ifTrue_pure_false
  evalFStmt_ifTrue_pure_true)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_q
  primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg gdhHandleAcceptFn
  idFindSkByPow idGdhFindSpkByKey mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv NExpr SigDdhCostBounded env_patch gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (eval_mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish (evalOk_seq_post)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers (costLe_none_to
  costLe_zero_any eval_call_findHonestPrin_gdh eval_call_findPrinById_gdh
  eval_call_findSpkByKey_gdh eval_call_hasSeenKyber_gdh eval_call_hasTriple_gdh
  eval_optIsSome_prefix)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail (GdhRespUsedInv
  gdhAcceptFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptCrypto
  (eval_acceptCryptoAndFinish)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptPre (acceptAfterHdrStmt
  acceptAfterPrinStmt acceptAfterSeenStmt acceptAfterSenderStmt acceptAfterSpkStmt
  acceptAfterUsedStmt eq_decide_eq_beq eval_acceptAdvPowBranch eval_acceptHdr_pre13
  eval_acceptOpkCheck eval_acceptOpkIdCheck eval_ifTrue_and_pure)

public section

/-- Pure header well-formedness check matching lines 568–578 of `gdhHandleAcceptFn`. -/
@[expose] def gdhAcceptHdrOk {S : Setup} (isOpk : Bool) (j : Fin S.N_recv) (thirdVal : Nat)
    (hdr : HandshakeHdr) : Bool :=
  (hdr.spkId.toNat == j.val % 2 ^ 32) &&
  (hdr.pqspkId.toNat == j.val % 2 ^ 32) &&
  (hdr.ikAPk.length == 32) &&
  (hdr.ekAPk.length == 32) &&
  (if isOpk then
    match hdr.opkId? with | some oid => oid.toNat == thirdVal % 2 ^ 32 | none => false
  else hdr.opkId?.isNone)

/-- Post-sender-KOSK body of `gdhHandleAcceptSpec`. -/
@[expose] def gdhAcceptPostSenderSpec {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (opkMode : Bool) {S : Setup} (vs : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hdr : HandshakeHdr) (senderHonest senderOk : Bool) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) :=
  if !senderOk then
    pure (.noneResp, vs)
  else
    match vs.stA.st1.sim.base.principals.find? (fun p => p.1 == k.val) with
    | none => pure (.noneResp, vs)
    | some (_, kEntry) =>
      match vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.val, j.val)) with
      | none => pure (.noneResp, vs)
      | some (_, bEntry) =>
        let opkRes : Option (Option OpkEntry) :=
          if isOpk then
            (vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal))).bind
              (fun p => if !p.2.consumed then some (some p.2) else none)
          else some none
        match opkRes with
        | none => pure (.noneResp, vs)
        | some oEntry? =>
          if decide ((k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.stA.st1.sim.base.seenKyberBaseKeys) then
            pure (.noneResp, vs)
          else do
            let cEk ← emitPrim (.isCanonical hdr.ekAPk)
            if !cEk then pure (.noneResp, vs)
            else
              let z32 := List.replicate 32 (0 : UInt8)
              let zIk ← emitPrim (.x25519 z32 hdr.ikAPk)
              if decide (zIk = z32) then pure (.noneResp, vs)
              else
                let zEk ← emitPrim (.x25519 z32 hdr.ekAPk)
                if decide (zEk = z32) then pure (.noneResp, vs)
                else
                  let dh4Res ←
                    if isOpk then
                      if !opkMode then do
                        let oe := oEntry?.getD ⟨[], [], false⟩
                        let d4 ← emitPrim (.x25519 oe.opkSk hdr.ekAPk)
                        pure (d4, !decide (d4 = z32))
                      else pure ([], true)
                    else pure ([], true)
                  if !dh4Res.2 then pure (.noneResp, vs)
                  else
                    let ss? ← emitPrim (.kemDecaps bEntry.pqspkSk hdr.kemCt)
                    match ss? with
                    | none => pure (.noneResp, vs)
                    | some ss =>
                      gdhAcceptFinishSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid
                        kEntry bEntry oEntry? hdr ss dh4Res.1 senderHonest

/-- Exact monadic specification matching `gdhHandleAcceptFn opkMode` (`72`). -/
@[expose] def gdhHandleAcceptSpec {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (opkMode : Bool) {S : Setup} (vs : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hdr : HandshakeHdr) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) := do
  if !gdhAcceptHdrOk isOpk j thirdVal hdr then
    pure (.noneResp, vs)
  else
    let usedList := if isOpk then vs.stA.st1.sim.base.usedRecvOPK else vs.stA.st1.sim.base.usedRecvNoOPK
    if decide ((k.val, j.val, thirdVal) ∈ usedList) then
      pure (.noneResp, vs)
    else
      let hon? ← ShcrKoskHelpers.findHonestPrinSpec emitPrim vs.stA.st1.sim.base.principals hdr.ikAPk
      let senderHonest := hon?.isSome
      let senderOk ← if senderHonest then pure true else do
        let wPk ← emitPrim (.pow8 hdr.ikAPk)
        pure ((vs.stA.st1.sim.advKeyPows.find? fun q => q.2 == wPk).map Prod.fst).isSome
      gdhAcceptPostSenderSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid hdr
        senderHonest senderOk

section AcceptHandshake

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

private theorem costLe_of_eq {c1 c2 : FCost} {q s b h : Nat}
    (heq : c2 = c1) (hc : CostLe c1 q s b h) : CostLe c2 q s b h :=
  heq ▸ hc

private theorem noSid_of_not_used {S : Setup} {vs : GdhVMState S} {isOpk : Bool}
    {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat} {sid : SessionId S}
    (hRU : GdhRespUsedInv vs)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hNotUsed : decide ((k.val, j.val, thirdVal) ∈
      (if isOpk then vs.stA.st1.sim.base.usedRecvOPK else vs.stA.st1.sim.base.usedRecvNoOPK)) = false) :
    ∀ r ∈ vs.stA.st1.sim.base.respSessions, r.sid ≠ sid := by
  intro r hr hEq
  cases isOpk with
  | true =>
    rcases hSidInfo.1 rfl with ⟨o, hO, hSid⟩
    have hMem := (hRU r hr).1 k j o (hEq.trans hSid)
    rw [← hO] at hMem
    simp only [↓reduceIte, decide_eq_false_iff_not] at hNotUsed
    exact hNotUsed hMem
  | false =>
    rcases hSidInfo.2 rfl with ⟨l, hL, hSid⟩
    have hMem := (hRU r hr).2 k j l (hEq.trans hSid)
    rw [← hL] at hMem
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hNotUsed
    exact hNotUsed hMem

private theorem acceptHandshake_cost_combine {cHdr cUsed cSend cLk cCry : FCost}
    {mOn mOff maxB cS cB cH : Nat}
    (hHdr : CostLe cHdr 0 36 0 36)
    (hUsed : CostLe cUsed 0 (18 * mOn + 22) 0 (20 * mOn + 16))
    (hSend : CostLe cSend (2 * mOn + 1)
      ((2 * mOn + 1) * primUnitStep (cS + 2) maxB + 31 * mOn + 48)
      ((2 * mOn + 1) * primUnitBulk cB maxB + 2 * mOn * maxB)
      ((2 * mOn + 1) * primUnitHeap (cH + 3) maxB + 31 * mOn + 38))
    (hLk : CostLe cLk 0 (64 * mOn + 90) (mOn * maxB) (72 * mOn + 70))
    (hCry : CostLe cCry (4 * mOff + 12 * mOn + 13)
      ((8 * mOn + 13) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 130 * mOn + 660)
      ((8 * mOn + 13) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 8 * mOn * maxB + 224)
      ((8 * mOn + 13) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 134 * mOn + 750)) :
    CostLe (cHdr + (cUsed + (cSend + (cLk + cCry))))
      (4 * mOff + 14 * mOn + 14)
      ((10 * mOn + 14) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 245 * mOn + 880)
      ((10 * mOn + 14) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 11 * mOn * maxB + 224)
      ((10 * mOn + 14) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 260 * mOn + 950) :=
  (hHdr.add (hUsed.add (hSend.add (hLk.add hCry)))).poly_mono
    [mOn, mOff, maxB, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := 0 + (0 + (2 * nv 0 + 1 + (0 + (4 * nv 1 + 12 * nv 0 + 13)))))
    (q2 := 4 * nv 1 + 14 * nv 0 + 14)
    (s1 := 36 + (18 * nv 0 + 22 + ((2 * nv 0 + 1) * nv 6 + 31 * nv 0 + 48 +
      (64 * nv 0 + 90 + ((8 * nv 0 + 13) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 130 * nv 0 + 660)))))
    (s2 := (10 * nv 0 + 14) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 245 * nv 0 + 880)
    (b1 := 0 + (0 + ((2 * nv 0 + 1) * nv 7 + 2 * nv 0 * nv 2 +
      (nv 0 * nv 2 + ((8 * nv 0 + 13) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 8 * nv 0 * nv 2 + 224)))))
    (b2 := (10 * nv 0 + 14) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 11 * nv 0 * nv 2 + 224)
    (h1 := 36 + (20 * nv 0 + 16 + ((2 * nv 0 + 1) * nv 8 + 31 * nv 0 + 38 +
      (72 * nv 0 + 70 + ((8 * nv 0 + 13) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 134 * nv 0 + 750)))))
    (h2 := (10 * nv 0 + 14) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 260 * nv 0 + 950)

/-- Exact evaluation theorem for `gdhHandleAcceptFn cfg.opkMode` (`72`). -/
theorem eval_gdhHandleAcceptFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hdr : HandshakeHdr)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hSt : GdhVMStructInv S mOn mOff vs) (hRU : GdhRespUsedInv vs)
    (hFuel : mOff + mOn + 5 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (gdhHandleAcceptFn cfg.opkMode).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool isOpk, .nat k.val, .nat j.val, .nat thirdVal,
        handshakeHdrToFVal hdr])
      (gdhHandleAcceptSpec emitPrim emitDdh cfg.opkMode vs isOpk k j thirdVal sid hdr)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ GdhRespUsedInv res.2 ∧
        c.q ≤ 4 * mOff + 14 * mOn + 14 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          hdrBytesLe maxB hdr →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c (4 * mOff + 14 * mOn + 14)
            ((10 * mOn + 14) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 245 * mOn + 880)
            ((10 * mOn + 14) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 11 * mOn * maxB + 224)
            ((10 * mOn + 14) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 260 * mOn + 950))) := by
  have hFuelOn4 : mOn + 4 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add (Nat.le_add_left mOn mOff) (by decide : 4 ≤ 5)) hFuel
  have hFuelOn2 : mOn + 2 ≤ fuel := Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 4) mOn) hFuelOn4
  have hFuelPrin : vs.stA.st1.sim.base.principals.length + 1 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add hSt.prinLen (by decide : 1 ≤ 2)) hFuelOn2
  have hFuelSpk : vs.stA.st1.sim.base.spkBundles.length + 1 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add hSt.spkLen (by decide : 1 ≤ 2)) hFuelOn2
  have hFuelSeen : vs.stA.st1.sim.base.seenKyberBaseKeys.length + 1 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add hSt.seenLen (by decide : 1 ≤ 2)) hFuelOn2
  have closeNone : ∀ {eN : FEnv} {cAcc : FCost}, eN 0 = gdhVMStateToFVal vs →
      cAcc.q ≤ 4 * mOff + 14 * mOn + 14 →
      (∀ {maxB}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
        ∀ {cN}, CostLe cN 0 6 0 12 →
        CostLe (cAcc + cN) (4 * mOff + 14 * mOn + 14)
          ((10 * mOn + 14) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 245 * mOn + 880)
          ((10 * mOn + 14) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 11 * mOn * maxB + 224)
          ((10 * mOn + 14) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 260 * mOn + 950)) →
      EvalOk oracleSem (gdhFProg cfg S b) fuel (mkGdhNone 0 0 22 23) eN (pure (.noneResp, vs))
        (fun res e' cN =>
          e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
          GdhVMStructInv S (mOn + 1) mOff res.2 ∧ GdhRespUsedInv res.2 ∧
          (cAcc + cN).q ≤ 4 * mOff + 14 * mOn + 14 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
            GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
            CostLe (cAcc + cN) (4 * mOff + 14 * mOn + 14)
              ((10 * mOn + 14) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 245 * mOn + 880)
              ((10 * mOn + 14) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 11 * mOn * maxB + 224)
              ((10 * mOn + 14) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 260 * mOn + 950))) := by
    intro eN cAcc heN0 hqAcc hCAcc
    rcases eval_mkGdhNone (t1 := 22) (t2 := 23) (by decide) (by decide) (by decide) heN0 with
      ⟨e', cN, hBlk, he'0, hcN⟩
    refine EvalOk.of_evalPureBlock hBlk ⟨he'0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU,
      by simpa only [fcost_add_q, Nat.eq_zero_of_le_zero hcN.1, Nat.add_zero] using hqAcc, ?_⟩
    intro maxB hES hInv hHdr
    exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _), trivial, hCAcc hES hInv hHdr hcN⟩
  rcases eval_acceptHdr_pre13 cfg.opkMode vs isOpk k j thirdVal hdr with
    ⟨e1, cPre, hPre, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h110, h111, h112, h113, h116, hcPre⟩
  refine EvalOk.peel_prefix hPre ?_
  dsimp only [seqList, gdhHandleAcceptSpec]
  rcases eval_ifTrue_and_pure (oracleSem := oracleSem) (p := gdhFProg cfg S b) (fuel := fuel)
      (sT := .natOp 13 .eq 10 12) (b2 := hdr.pqspkId.toNat == j.val % 2 ^ 32) h113 rfl
      (fun _ => by
        change evalPureBlock (.natOp 13 .eq 10 12) e1 =
          some (Function.update e1 13 (.bool (decide (hdr.pqspkId.toNat = j.val % 2 ^ 32))), { steps := 1, heap := 2 })
        rw [env_patch (env_patch rfl h110) h112]; rfl)
      (fun _ => by simp only [Function.update_apply, ↓reduceIte, eq_decide_eq_beq])
      (fun _ v h13' _ _ => by simp only [Function.update_apply, h13', ↓reduceIte]) with
    ⟨e2, cH1, hEvH1, h213, h2Pres, hcH1⟩
  refine evalOk_seq_pureStmt hEvH1 ?_
  rcases eval_ifTrue_and_pure (oracleSem := oracleSem) (p := gdhFProg cfg S b) (fuel := fuel)
      (sT := seqList [.bytesLen 14 6, .constNat 15 32, .natOp 13 .eq 14 15])
      (b2 := hdr.ikAPk.length == 32) h213 rfl
      (fun _ => by
        have h26 : e2 6 = .bytes hdr.ikAPk := by rw [h2Pres 6 (by decide) (by decide) (by decide), h16]
        change evalPureBlock (seqList [.bytesLen 14 6, .constNat 15 32, .natOp 13 .eq 14 15]) e2 =
          some (Function.update (Function.update (Function.update e2 14 (.nat hdr.ikAPk.length))
            15 (.nat 32)) 13 (.bool (decide (hdr.ikAPk.length = 32))), { steps := 3, heap := 6 })
        rw [env_patch rfl h26]; rfl)
      (fun _ => by simp only [Function.update_apply, ↓reduceIte, eq_decide_eq_beq])
      (fun _ v h13' h14' h15' => by simp only [Function.update_apply, h13', h14', h15', ↓reduceIte]) with
    ⟨e3, cH2, hEvH2, h313, h3Pres, hcH2⟩
  refine evalOk_seq_pureStmt hEvH2 ?_
  rcases eval_ifTrue_and_pure (oracleSem := oracleSem) (p := gdhFProg cfg S b) (fuel := fuel)
      (sT := seqList [.bytesLen 14 7, .constNat 15 32, .natOp 13 .eq 14 15])
      (b2 := hdr.ekAPk.length == 32) h313 rfl
      (fun _ => by
        have h37 : e3 7 = .bytes hdr.ekAPk := by
          rw [h3Pres 7 (by decide) (by decide) (by decide), h2Pres 7 (by decide) (by decide) (by decide), h17]
        change evalPureBlock (seqList [.bytesLen 14 7, .constNat 15 32, .natOp 13 .eq 14 15]) e3 =
          some (Function.update (Function.update (Function.update e3 14 (.nat hdr.ekAPk.length))
            15 (.nat 32)) 13 (.bool (decide (hdr.ekAPk.length = 32))), { steps := 3, heap := 6 })
        rw [env_patch rfl h37]; rfl)
      (fun _ => by simp only [Function.update_apply, ↓reduceIte, eq_decide_eq_beq])
      (fun _ v h13' h14' h15' => by simp only [Function.update_apply, h13', h14', h15', ↓reduceIte]) with
    ⟨e4, cH3, hEvH3, h413, h4Pres, hcH3⟩
  refine evalOk_seq_pureStmt hEvH3 ?_
  have h4E1 : ∀ v, v ≠ 13 → v ≠ 14 → v ≠ 15 → e4 v = e1 v := fun v h13' h14' h15' => by
    rw [h4Pres v h13' h14' h15', h3Pres v h13' h14' h15', h2Pres v h13' h14' h15']
  rcases eval_acceptOpkIdCheck (oracleSem := oracleSem) (p := gdhFProg cfg S b) (fuel := fuel)
      (by rw [h4E1 1 (by decide) (by decide) (by decide), h11])
      (by rw [h4E1 4 (by decide) (by decide) (by decide), h14])
      (by rw [h4E1 9 (by decide) (by decide) (by decide), h19])
      (by rw [h4E1 11 (by decide) (by decide) (by decide), h111]) h413 with
    ⟨e5, cH4, hEvH4, h513, h5Pres, hcH4⟩
  refine evalOk_seq_pureStmt hEvH4 ?_
  have h5E1 : ∀ v, v ≠ 13 → v ≠ 14 → v ≠ 15 → e5 v = e1 v := fun v h13' h14' h15' => by
    rw [h5Pres v h13' h14' h15', h4E1 v h13' h14' h15']
  have hcHdr : CostLe (cPre + (cH1 + (cH2 + (cH3 + (cH4 + { steps := 1 }))))) 0 36 0 36 :=
    (hcPre.add (hcH1.add (hcH2.add (hcH3.add (hcH4.add CostLe.of_step1))))).mono
      (by decide) (by decide) (by decide) (by decide)
  dsimp only [acceptAfterHdrStmt]
  change e5 13 = .bool (gdhAcceptHdrOk isOpk j thirdVal hdr) at h513
  cases hHdrOk : gdhAcceptHdrOk isOpk j thirdVal hdr with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine EvalOk.ifTrue_false (by rw [h513, hHdrOk]) ?_
    refine (closeNone (cAcc := cPre + (cH1 + (cH2 + (cH3 + (cH4 + { steps := 1 })))))
      (by rw [h5E1 0 (by decide) (by decide) (by decide), h10])
      (by rw [Nat.eq_zero_of_le_zero hcHdr.1]; exact Nat.zero_le _)
      (fun {maxB} _ _ _ {_} hcN => by
        have hComb := acceptHandshake_cost_combine (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
          hcHdr (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _)
          (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
            (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
        exact costLe_of_eq (by simp only [FCost.add_zero_left, FCost.add_assoc]) hComb)).conseq rfl ?_
    intro res e' cN h; simpa only [FCost.add_assoc] using h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_true (by rw [h513, hHdrOk]) ?_
    dsimp only [seqList]
    let usedList := if isOpk then vs.stA.st1.sim.base.usedRecvOPK else vs.stA.st1.sim.base.usedRecvNoOPK
    have hUsedLen : usedList.length ≤ mOn := by
      cases isOpk
      · simpa only [usedList, Bool.false_eq_true, ↓reduceIte] using hSt.usedNoLen
      · simpa only [usedList, ↓reduceIte] using hSt.usedOpkLen
    have hFuelUsed : usedList.length + 1 ≤ fuel :=
      Nat.le_trans (Nat.add_le_add hUsedLen (by decide : 1 ≤ 2)) hFuelOn2
    have hGetUsed : evalFStmt oracleSem (gdhFProg cfg S b) fuel
        (.ifTrue 1 (.getField 14 0 6) (.getField 14 0 7)) e5 =
        pure (some (Function.update e5 14 (.list (usedList.map tripleToFVal)),
          { steps := 1 } + { steps := 1 })) := by
      have h50 : e5 0 = gdhVMStateToFVal vs := by rw [h5E1 0 (by decide) (by decide) (by decide), h10]
      have h51 : e5 1 = .bool isOpk := by rw [h5E1 1 (by decide) (by decide) (by decide), h11]
      cases isOpk with
      | true =>
        exact evalFStmt_ifTrue_pure_true h51 (evalFStmt_of_evalPureAtom fuel (by rw [env_patch rfl h50]; rfl))
      | false =>
        exact evalFStmt_ifTrue_pure_false h51 (evalFStmt_of_evalPureAtom fuel (by rw [env_patch rfl h50]; rfl))
    refine evalOk_seq_pureStmt hGetUsed ?_
    rcases eval_call_hasTriple_gdh (oracleSem := oracleSem) cfg S b (dst := 15) (vTs := 14)
      (vA := 2) (vB := 3) (vC := 4) (a := k.val) (b0 := j.val) (c0 := thirdVal)
      (env := Function.update e5 14 (.list (usedList.map tripleToFVal))) hFuelUsed
      (by simp only [Function.update_apply, ↓reduceIte])
      (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h5E1 2 (by decide) (by decide) (by decide), h12])
      (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h5E1 3 (by decide) (by decide) (by decide), h13])
      (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h5E1 4 (by decide) (by decide) (by decide), h14]) with
      ⟨cTr, hEvTr, hCTr⟩
    refine evalOk_seq_pureStmt hEvTr ?_
    let e6 := Function.update (Function.update e5 14 (.list (usedList.map tripleToFVal)))
      15 (.bool (decide ((k.val, j.val, thirdVal) ∈ usedList)))
    have hNotTr : evalPureBlock (.boolNot 13 15) e6 =
        some (Function.update e6 13 (.bool !decide ((k.val, j.val, thirdVal) ∈ usedList)),
          { steps := 1, heap := 2 }) := by
      simp only [evalPureBlock, evalPureAtom, e6, Function.update_apply, ↓reduceIte]
    refine EvalOk.seq_pureBlock hNotTr ?_
    have hcUsed : CostLe (({ steps := 1 } + { steps := 1 }) + (cTr + ({ steps := 1, heap := 2 } + { steps := 1 })))
        0 (18 * mOn + 22) 0 (20 * mOn + 16) := by
      have hTr' : CostLe cTr 0 (18 * mOn + 16) 0 (20 * mOn + 12) :=
        hCTr.mono (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hUsedLen) 16)
          (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hUsedLen) 12)
      exact ((CostLe.of_step1.add CostLe.of_step1).add (hTr'.add ((CostLe.of_sh 1 2).add CostLe.of_step1))).poly_mono [mOn]
        (q1 := 0 + 0 + (0 + (0 + 0))) (q2 := 0)
        (s1 := 1 + 1 + (18 * nv 0 + 16 + (1 + 1))) (s2 := 18 * nv 0 + 22)
        (b1 := 0 + 0 + (0 + (0 + 0))) (b2 := 0)
        (h1 := 0 + 0 + (20 * nv 0 + 12 + (2 + 0))) (h2 := 20 * nv 0 + 16)
    dsimp only [acceptAfterUsedStmt]
    cases hUsed : decide ((k.val, j.val, thirdVal) ∈ usedList) with
    | true =>
      simp only [↓reduceIte]
      refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Bool.not_true]) ?_
      refine (closeNone (cAcc := (cPre + (cH1 + (cH2 + (cH3 + (cH4 + { steps := 1 }))))) +
          (({ steps := 1 } + { steps := 1 }) + (cTr + ({ steps := 1, heap := 2 } + { steps := 1 }))))
        (by simp only [e6, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h5E1 0 (by decide) (by decide) (by decide), h10])
        (by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcHdr.1, Nat.eq_zero_of_le_zero hCTr.1, Nat.zero_add]; exact Nat.zero_le _)
        (fun {maxB} _ _ _ {_} hcN => by
          have hComb := acceptHandshake_cost_combine (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
            hcHdr hcUsed (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _)
            (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
              (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
          exact costLe_of_eq (by simp only [FCost.add_zero_left, FCost.add_assoc]) hComb)).conseq rfl ?_
      intro res e' cN h; simpa only [FCost.add_assoc] using h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hNoSid := noSid_of_not_used hRU hSidInfo hUsed
      refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Bool.not_false]) ?_
      dsimp only [seqList]
      let e7 := Function.update e6 13 (.bool !false)
      have h7E1 : ∀ v, v ≠ 13 → v ≠ 14 → v ≠ 15 → e7 v = e1 v := fun v h13' h14' h15' => by
        simp only [e7, e6, Function.update_apply, h13', h14', h15', ↓reduceIte]; exact h5E1 v h13' h14' h15'
      have hGetPrin : evalPureBlock (.getField 14 0 1) e7 =
          some (Function.update e7 14 (.list (vs.stA.st1.sim.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
            { steps := 1 }) := by
        have h70 : e7 0 = gdhVMStateToFVal vs := by rw [h7E1 0 (by decide) (by decide) (by decide), h10]
        rw [env_patch rfl h70]; rfl
      refine EvalOk.seq_pureBlock hGetPrin ?_
      have hFuelHon : vs.stA.st1.sim.base.principals.length + 3 ≤ fuel :=
        Nat.le_trans (Nat.add_le_add hSt.prinLen (by decide : 3 ≤ 4)) hFuelOn4
      refine evalOk_seq_post (eval_call_findHonestPrin_gdh (oracleSem := oracleSem) hO hC cfg S b
        (dst := 15) (vPs := 14) (vIk := 6) (ps := vs.stA.st1.sim.base.principals) (ikB := hdr.ikAPk)
        (env := Function.update e7 14 (.list (vs.stA.st1.sim.base.principals.map fun p => prinEntryToFVal p.1 p.2)))
        hFuelHon
        (by simp only [Function.update_apply, ↓reduceIte])
        (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h7E1 6 (by decide) (by decide) (by decide), h16])) ?_
      intro hon? e8 cHon ⟨he8, _, hqHon0, hCHon0⟩
      have hqHon : cHon.q ≤ 2 * mOn := Nat.le_trans hqHon0 (Nat.mul_le_mul_left 2 hSt.prinLen)
      have hCHon : ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → hdr.ikAPk.length ≤ maxB →
          (∀ p ∈ vs.stA.st1.sim.base.principals, p.2.ikAPk.length ≤ maxB) →
          CostLe cHon (2 * mOn)
            (mOn * (2 * primUnitStep (cS + 2) maxB + 20) + 16)
            (mOn * (2 * primUnitBulk cB maxB + maxB))
            (mOn * (2 * primUnitHeap (cH + 3) maxB + 20) + 12) := fun hES hB hIk hPs =>
        (hCHon0 hES hB hIk hPs).mono (Nat.mul_le_mul_left 2 hSt.prinLen)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prinLen) 16)
          (Nat.mul_le_mul_right _ hSt.prinLen)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prinLen) 12)
      have hTagHon : evalPurePrefix 4 (.seq (.getTag 17 15) (.seq (.constNat 11 1)
          (.seq (.natOp 17 .eq 17 11) (.seq (.mov 13 17)
            (.seq (.ifTrue 13 .skip (seqList [.call 15 (cryptoBaseId + idPrimPow8) [6],
              .getField 12 0 10, .call 15 idFindSkByPow [12, 15], .getTag 15 15, .natOp 13 .eq 15 11]))
              (acceptAfterSenderStmt cfg.opkMode)))))) e8 {} =
          some (.seq (.ifTrue 13 .skip (seqList [.call 15 (cryptoBaseId + idPrimPow8) [6],
              .getField 12 0 10, .call 15 idFindSkByPow [12, 15], .getTag 15 15, .natOp 13 .eq 15 11]))
              (acceptAfterSenderStmt cfg.opkMode),
            Function.update (Function.update (Function.update (Function.update e8
              17 (.nat (if hon?.isSome then 1 else 0))) 11 (.nat 1)) 17 (.bool hon?.isSome)) 13 (.bool hon?.isSome),
            { steps := 4, heap := 6 }) := by
        have h815 : e8 15 = optToFVal (fun p => prinEntryToFVal p.1 p.2) hon? := by
          simp only [he8, Function.update_apply, ↓reduceIte]
        cases hon? <;> (rw [env_patch rfl h815]; rfl)
      refine EvalOk.peel_prefix hTagHon ?_
      let e9 := Function.update (Function.update (Function.update (Function.update e8
        17 (.nat (if hon?.isSome then 1 else 0))) 11 (.nat 1)) 17 (.bool hon?.isSome)) 13 (.bool hon?.isSome)
      refine EvalOk.conseq (comp :=
          (if hon?.isSome then pure true else do
            let wPk ← emitPrim (.pow8 hdr.ikAPk)
            pure ((vs.stA.st1.sim.advKeyPows.find? fun q => q.2 == wPk).map Prod.fst).isSome) >>= fun senderOk =>
          gdhAcceptPostSenderSpec emitPrim emitDdh cfg.opkMode vs isOpk k j thirdVal sid hdr
            hon?.isSome senderOk)
        ?_ (by cases hon? <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind])
        (fun _ _ _ h => h)
      refine evalOk_seq_post (eval_acceptAdvPowBranch (oracleSem := oracleSem) hO hC cfg S b vs
        hdr.ikAPk hon?.isSome hSt hFuelOn2 (env := e9)
        (by simp only [e9, he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h7E1 0 (by decide) (by decide) (by decide), h10])
        (by simp only [e9, he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h7E1 6 (by decide) (by decide) (by decide), h16])
        (by simp only [e9, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
        (by simp only [e9, Function.update_apply, ↓reduceIte])) ?_
      intro senderOk e10 cPow ⟨h1013, h10Pres, hqPow, hCPow⟩
      have h10E1 : ∀ v, v ≠ 11 → v ≠ 12 → v ≠ 13 → v ≠ 14 → v ≠ 15 → v ≠ 17 → e10 v = e1 v :=
        fun v h11' h12' h13' h14' h15' h17' => by
          rw [h10Pres v h12' h13' h15']
          simp only [e9, he8, Function.update_apply, h11', h13', h14', h15', h17', ↓reduceIte]
          exact h7E1 v h13' h14' h15'
      have h1011 : e10 11 = .nat 1 := by
        rw [h10Pres 11 (by decide) (by decide) (by decide)]
        simp only [e9, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      have h1014 : e10 14 = .list (vs.stA.st1.sim.base.principals.map fun p => prinEntryToFVal p.1 p.2) := by
        rw [h10Pres 14 (by decide) (by decide) (by decide)]
        simp only [e9, he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      have h1017 : e10 17 = .bool hon?.isSome := by
        rw [h10Pres 17 (by decide) (by decide) (by decide)]
        simp only [e9, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      have hcSend : ∀ {maxB}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
          CostLe ({ steps := 1 } + (cHon + ({ steps := 4, heap := 6 } + (cPow + { steps := 1 }))))
            (2 * mOn + 1)
            ((2 * mOn + 1) * primUnitStep (cS + 2) maxB + 31 * mOn + 48)
            ((2 * mOn + 1) * primUnitBulk cB maxB + 2 * mOn * maxB)
            ((2 * mOn + 1) * primUnitHeap (cH + 3) maxB + 31 * mOn + 38) := fun {maxB} hES hInv hHdr =>
        (CostLe.of_step1.add ((hCHon hES hInv.maxBGe hHdr.1 (fun p hp => (hInv.prinBytes p hp).2)).add
          ((CostLe.of_sh 4 6).add ((hCPow hES hInv.maxBGe hHdr.1).add CostLe.of_step1)))).poly_mono
          [mOn, maxB, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
          (q1 := 0 + (2 * nv 0 + (0 + (1 + 0)))) (q2 := 2 * nv 0 + 1)
          (s1 := 1 + (nv 0 * (2 * nv 2 + 20) + 16 + (4 + (nv 2 + 11 * nv 0 + 24 + 1))))
          (s2 := (2 * nv 0 + 1) * nv 2 + 31 * nv 0 + 48)
          (b1 := 0 + (nv 0 * (2 * nv 3 + nv 1) + (0 + (nv 3 + nv 0 * nv 1 + 0))))
          (b2 := (2 * nv 0 + 1) * nv 3 + 2 * nv 0 * nv 1)
          (h1 := 0 + (nv 0 * (2 * nv 4 + 20) + 12 + (6 + (nv 4 + 11 * nv 0 + 18 + 0))))
          (h2 := (2 * nv 0 + 1) * nv 4 + 31 * nv 0 + 38)
      have hqSendLe : 2 * mOn + 1 ≤ 4 * mOff + 14 * mOn + 14 :=
        NExpr.le_of_check [mOn, mOff] (2 * nv 0 + 1) (4 * nv 1 + 14 * nv 0 + 14) (by decide)
      dsimp only [acceptAfterSenderStmt, gdhAcceptPostSenderSpec]
      cases senderOk with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        refine EvalOk.ifTrue_false h1013 ?_
        refine (closeNone (cAcc := (cPre + (cH1 + (cH2 + (cH3 + (cH4 + { steps := 1 }))))) +
            ((({ steps := 1 } + { steps := 1 }) + (cTr + ({ steps := 1, heap := 2 } + { steps := 1 }))) +
            ({ steps := 1 } + (cHon + ({ steps := 4, heap := 6 } + (cPow + { steps := 1 }))))))
          (by rw [h10E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
          (by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcHdr.1, Nat.eq_zero_of_le_zero hCTr.1, Nat.zero_add, Nat.add_zero]
              exact Nat.le_trans (Nat.add_le_add hqHon hqPow) hqSendLe)
          (fun {maxB} hES hInv hHdr {_} hcN => by
            have hComb := acceptHandshake_cost_combine (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
              hcHdr hcUsed (hcSend hES hInv hHdr) (costLe_zero_any _ _ _ _)
              (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
            exact costLe_of_eq (by simp only [FCost.add_zero_left, FCost.add_assoc]) hComb)).conseq rfl ?_
        intro res e' cN h; simpa only [FCost.add_assoc] using h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine EvalOk.ifTrue_true h1013 ?_
        dsimp only [seqList]
        rcases eval_call_findPrinById_gdh (oracleSem := oracleSem) cfg S b (dst := 18) (vPs := 14)
          (vU := 2) (u := k.val) (env := e10) hFuelPrin h1014
          (by rw [h10E1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12]) with
          ⟨cP, hEvP, hCP⟩
        refine evalOk_seq_pureStmt hEvP ?_
        have hCP' : CostLe cP 0 (10 * mOn + 14) 0 (12 * mOn + 12) :=
          hCP.mono (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 14)
            (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)
        let pOpt := vs.stA.st1.sim.base.principals.find? (fun p => p.1 == k.val)
        have hTagP := eval_optIsSome_prefix (fun p => prinEntryToFVal p.1 p.2) pOpt 15 18 13 11
          (acceptAfterPrinStmt cfg.opkMode) (e := Function.update e10 18 (optToFVal (fun p => prinEntryToFVal p.1 p.2) pOpt))
          (by simp only [Function.update_apply, ↓reduceIte])
          (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1011]) (by decide)
        refine EvalOk.peel_prefix hTagP ?_
        dsimp only [acceptAfterPrinStmt]
        cases hPFind : pOpt with
        | none =>
          have hPFind' : vs.stA.st1.sim.base.principals.find? (fun p => p.1 == k.val) = none := hPFind
          rw [hPFind']
          refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_none]) ?_
          refine (closeNone (cAcc := (cPre + (cH1 + (cH2 + (cH3 + (cH4 + { steps := 1 }))))) +
              ((({ steps := 1 } + { steps := 1 }) + (cTr + ({ steps := 1, heap := 2 } + { steps := 1 }))) +
              (({ steps := 1 } + (cHon + ({ steps := 4, heap := 6 } + (cPow + { steps := 1 })))) +
              (cP + ({ steps := 2, heap := 4 } + { steps := 1 })))))
            (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
                rw [h10E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
            (by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcHdr.1, Nat.eq_zero_of_le_zero hCTr.1,
                  Nat.eq_zero_of_le_zero hCP.1, Nat.zero_add, Nat.add_zero]
                exact Nat.le_trans (Nat.add_le_add hqHon hqPow) hqSendLe)
            (fun {maxB} hES hInv hHdr {_} hcN => by
              have hc34 : CostLe ({ steps := 2, heap := 4 } + { steps := 1 }) 0 3 0 4 :=
                ⟨by decide, by decide, by decide, by decide⟩
              have hLk : CostLe (cP + ({ steps := 2, heap := 4 } + { steps := 1 })) 0 (64 * mOn + 90) (mOn * maxB) (72 * mOn + 70) :=
                (hCP'.add hc34).mono (by decide)
                  (by rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_right mOn (by decide)) (by decide))
                  (Nat.zero_le _)
                  (by rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_right mOn (by decide)) (by decide))
              have hComb := acceptHandshake_cost_combine (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
                hcHdr hcUsed (hcSend hES hInv hHdr) hLk
                (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                  (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
              exact costLe_of_eq (by simp only [FCost.add_assoc]) hComb)).conseq rfl ?_
          intro res e' cN h; simpa only [FCost.add_assoc] using h
        | some pkPair =>
          rcases pkPair with ⟨uP, kEntry⟩
          have hPFind' : vs.stA.st1.sim.base.principals.find? (fun p => p.1 == k.val) = some (uP, kEntry) := hPFind
          rw [hPFind']
          have huP : uP = k.val := by simpa only [beq_iff_eq] using List.find?_some hPFind
          have hkMem : (k.val, kEntry) ∈ vs.stA.st1.sim.base.principals :=
            huP ▸ List.mem_of_find?_eq_some hPFind
          refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_some]) ?_
          let e11 := Function.update (Function.update (Function.update e10 18 (optToFVal (fun p => prinEntryToFVal p.1 p.2) (some (uP, kEntry)))) 15 (.nat 1)) 13 (.bool true)
          have hUnpP : evalPurePrefix 2 (seqList [.getPay 18 18, .getField 15 0 2,
              .call 19 idGdhFindSpkByKey [15, 2, 3], .getTag 15 19, .natOp 13 .eq 15 11,
              acceptAfterSpkStmt cfg.opkMode]) e11 {} =
              some (.seq (.call 19 idGdhFindSpkByKey [15, 2, 3])
                (.seq (.getTag 15 19) (.seq (.natOp 13 .eq 15 11) (acceptAfterSpkStmt cfg.opkMode))),
                Function.update (Function.update e11 18 (prinEntryToFVal k.val kEntry)) 15
                  (.list (vs.stA.st1.sim.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2)),
                { steps := 2 }) := by
            have h110 : e11 0 = gdhVMStateToFVal vs := by
              simp only [e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
              rw [h10E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10]
            have h1118 : e11 18 = optToFVal (fun p => prinEntryToFVal p.1 p.2) (some (k.val, kEntry)) := by
              simp only [e11, huP, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
            rw [env_patch (env_patch rfl h110) h1118]; rfl
          refine EvalOk.peel_prefix (by simpa only [Option.isSome_some, ↓reduceIte] using hUnpP) ?_
          let e12 := Function.update (Function.update e11 18 (prinEntryToFVal k.val kEntry)) 15
            (.list (vs.stA.st1.sim.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2))
          rcases eval_call_findSpkByKey_gdh (oracleSem := oracleSem) cfg S b (dst := 19) (vSpk := 15)
            (vU := 2) (vJ := 3) (u := k.val) (j := j.val) (env := e12) hFuelSpk
            (by simp only [e12, Function.update_apply, ↓reduceIte])
            (by simp only [e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h10E1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12])
            (by simp only [e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h10E1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13]) with
            ⟨cSpk, hEvSpk, hCSpk⟩
          refine evalOk_seq_pureStmt hEvSpk ?_
          have hCSpk' : CostLe cSpk 0 (14 * mOn + 15) 0 (16 * mOn + 12) :=
            hCSpk.mono (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSt.spkLen) 15)
              (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSt.spkLen) 12)
          let sOpt := vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.val, j.val))
          have hTagS := eval_optIsSome_prefix (fun e => spkEntryToFVal e.1 e.2) sOpt 15 19 13 11
            (acceptAfterSpkStmt cfg.opkMode) (e := Function.update e12 19 (optToFVal (fun e => spkEntryToFVal e.1 e.2) sOpt))
            (by simp only [Function.update_apply, ↓reduceIte])
            (by simp only [e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1011]) (by decide)
          refine EvalOk.peel_prefix hTagS ?_
          dsimp only [acceptAfterSpkStmt]
          cases hSFind : sOpt with
          | none =>
            have hSFind' : vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.val, j.val)) = none := hSFind
            rw [hSFind']
            refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_none]) ?_
            refine (closeNone (cAcc := (cPre + (cH1 + (cH2 + (cH3 + (cH4 + { steps := 1 }))))) +
                ((({ steps := 1 } + { steps := 1 }) + (cTr + ({ steps := 1, heap := 2 } + { steps := 1 }))) +
                (({ steps := 1 } + (cHon + ({ steps := 4, heap := 6 } + (cPow + { steps := 1 })))) +
                (cP + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 2 } + (cSpk + ({ steps := 2, heap := 4 } + { steps := 1 })))))))))
              (by simp only [e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
                  rw [h10E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
              (by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcHdr.1, Nat.eq_zero_of_le_zero hCTr.1,
                    Nat.eq_zero_of_le_zero hCP.1, Nat.eq_zero_of_le_zero hCSpk.1, Nat.zero_add, Nat.add_zero]
                  exact Nat.le_trans (Nat.add_le_add hqHon hqPow) hqSendLe)
              (fun {maxB} hES hInv hHdr {_} hcN => by
                have hLk : CostLe (cP + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 2 } + (cSpk + ({ steps := 2, heap := 4 } + { steps := 1 }))))))
                    0 (64 * mOn + 90) (mOn * maxB) (72 * mOn + 70) :=
                  (hCP'.add ((CostLe.of_sh 2 4).add (CostLe.of_step1.add ((CostLe.of_sh 2 0).add
                    (hCSpk'.add ((CostLe.of_sh 2 4).add CostLe.of_step1)))))).poly_mono [mOn, maxB]
                    (q1 := 0 + (0 + (0 + (0 + (0 + (0 + 0)))))) (q2 := 0)
                    (s1 := 10 * nv 0 + 14 + (2 + (1 + (2 + (14 * nv 0 + 15 + (2 + 1)))))) (s2 := 64 * nv 0 + 90)
                    (b1 := 0 + (0 + (0 + (0 + (0 + (0 + 0)))))) (b2 := nv 0 * nv 1)
                    (h1 := 12 * nv 0 + 12 + (4 + (0 + (0 + (16 * nv 0 + 12 + (4 + 0)))))) (h2 := 72 * nv 0 + 70)
                have hComb := acceptHandshake_cost_combine (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
                  hcHdr hcUsed (hcSend hES hInv hHdr) hLk
                  (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                    (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
                exact costLe_of_eq (by simp only [FCost.add_assoc]) hComb)).conseq rfl ?_
            intro res e' cN h; simpa only [FCost.add_assoc] using h
          | some spPair =>
            rcases spPair with ⟨kj, bEntry⟩
            have hSFind' : vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.val, j.val)) = some (kj, bEntry) := hSFind
            rw [hSFind']
            have hKj : kj = (k.val, j.val) := by simpa only [beq_iff_eq] using List.find?_some hSFind
            have hbMem : ((k.val, j.val), bEntry) ∈ vs.stA.st1.sim.base.spkBundles :=
              hKj ▸ List.mem_of_find?_eq_some hSFind
            refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_some]) ?_
            dsimp only [seqList]
            let e13 := Function.update (Function.update (Function.update e12 19 (optToFVal (fun e => spkEntryToFVal e.1 e.2) (some (kj, bEntry)))) 15 (.nat 1)) 13 (.bool true)
            have hPayS : evalPureBlock (.getPay 19 19) e13 =
                some (Function.update e13 19 (spkEntryToFVal (k.val, j.val) bEntry), { steps := 1 }) := by
              simp only [evalPureBlock, evalPureAtom, e13, optToFVal, hKj, Function.update_apply,
                Nat.reduceEqDiff, ↓reduceIte]
            refine EvalOk.seq_pureBlock (by simpa only [Option.isSome_some, ↓reduceIte] using hPayS) ?_
            let e14 := Function.update e13 19 (spkEntryToFVal (k.val, j.val) bEntry)
            rcases eval_acceptOpkCheck (oracleSem := oracleSem) cfg S b vs isOpk k j thirdVal hSt
              hFuelOn2 (env := e14)
              (by simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h10E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
              (by simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h10E1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11])
              (by simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h10E1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12])
              (by simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h10E1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13])
              (by simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h10E1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h14])
              (by simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1011]) with
              ⟨e15, cOpk, hEvOpk, h1513, h1520, h15Pres, hcOpk⟩
            refine evalOk_seq_pureStmt hEvOpk ?_
            dsimp only [acceptAfterSeenStmt]
            let opkRes : Option (Option OpkEntry) :=
              if isOpk then
                (vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal))).bind
                  (fun p => if !p.2.consumed then some (some p.2) else none)
              else some none
            have h1513' : e15 13 = .bool opkRes.isSome := by
              rw [h1513]; dsimp only [opkRes]
              cases isOpk <;> cases vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal)) <;> rfl
            have h1520' : ∀ oe, isOpk = true → opkRes = some (some oe) →
                e15 20 = opkEntryToFVal (k.val, j.val, thirdVal) oe ∧
                ((k.val, j.val, thirdVal), oe) ∈ vs.stA.st1.sim.base.opkEntries := by
              intro oe hI hEq
              refine h1520 oe hI ?_
              rw [← hEq]; dsimp only [opkRes]
              cases isOpk <;> cases vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal)) <;> rfl
            cases hOpkRes : opkRes with
            | none =>
              have hOpkRes' : (if isOpk then
                  (vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal))).bind
                    (fun p => if !p.2.consumed then some (some p.2) else none)
                else some none) = none := hOpkRes
              rw [hOpkRes']
              refine EvalOk.ifTrue_false (by rw [h1513', hOpkRes]; rfl) ?_
              refine (closeNone (cAcc := (cPre + (cH1 + (cH2 + (cH3 + (cH4 + { steps := 1 }))))) +
                  ((({ steps := 1 } + { steps := 1 }) + (cTr + ({ steps := 1, heap := 2 } + { steps := 1 }))) +
                  (({ steps := 1 } + (cHon + ({ steps := 4, heap := 6 } + (cPow + { steps := 1 })))) +
                  (cP + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 2 } + (cSpk + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 1 } + (cOpk + { steps := 1 }))))))))))))
                (by rw [h15Pres 0 (by decide) (by decide) (by decide)]
                    simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
                    rw [h10E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
                (by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcHdr.1, Nat.eq_zero_of_le_zero hCTr.1,
                      Nat.eq_zero_of_le_zero hCP.1, Nat.eq_zero_of_le_zero hCSpk.1, Nat.eq_zero_of_le_zero hcOpk.1,
                      Nat.zero_add, Nat.add_zero]
                    exact Nat.le_trans (Nat.add_le_add hqHon hqPow) hqSendLe)
                (fun {maxB} hES hInv hHdr {_} hcN => by
                  have hLk : CostLe (cP + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 2 } + (cSpk + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 1 } + (cOpk + { steps := 1 })))))))))
                      0 (64 * mOn + 90) (mOn * maxB) (72 * mOn + 70) :=
                    (hCP'.add ((CostLe.of_sh 2 4).add (CostLe.of_step1.add ((CostLe.of_sh 2 0).add
                      (hCSpk'.add ((CostLe.of_sh 2 4).add (CostLe.of_step1.add (CostLe.of_step1.add
                        (hcOpk.add CostLe.of_step1))))))))).poly_mono [mOn, maxB]
                      (q1 := 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))) (q2 := 0)
                      (s1 := 10 * nv 0 + 14 + (2 + (1 + (2 + (14 * nv 0 + 15 + (2 + (1 + (1 + (18 * nv 0 + 26 + 1)))))))))
                      (s2 := 64 * nv 0 + 90)
                      (b1 := 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))) (b2 := nv 0 * nv 1)
                      (h1 := 12 * nv 0 + 12 + (4 + (0 + (0 + (16 * nv 0 + 12 + (4 + (0 + (0 + (20 * nv 0 + 20 + 0)))))))))
                      (h2 := 72 * nv 0 + 70)
                  have hComb := acceptHandshake_cost_combine (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
                    hcHdr hcUsed (hcSend hES hInv hHdr) hLk
                    (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                      (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
                  exact costLe_of_eq (by simp only [FCost.add_assoc]) hComb)).conseq rfl ?_
              intro res e' cN h; simpa only [FCost.add_assoc] using h
            | some oEntry? =>
              have hOpkRes' : (if isOpk then
                  (vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal))).bind
                    (fun p => if !p.2.consumed then some (some p.2) else none)
                else some none) = some oEntry? := hOpkRes
              rw [hOpkRes']
              refine EvalOk.ifTrue_true (by rw [h1513', hOpkRes]; rfl) ?_
              dsimp only [seqList]
              have h15E1 : ∀ v, v ≠ 11 → v ≠ 12 → v ≠ 13 → v ≠ 14 → v ≠ 15 → v ≠ 17 → v ≠ 18 → v ≠ 19 → v ≠ 20 → e15 v = e1 v :=
                fun v h11' h12' h13' h14' h15' h17' h18' h19' h20' => by
                  rw [h15Pres v h13' h15' h20']
                  simp only [e14, e13, e12, e11, Function.update_apply, h13', h15', h18', h19', ↓reduceIte]
                  exact h10E1 v h11' h12' h13' h14' h15' h17'
              have hGetSeen : evalPureBlock (.getField 15 0 8) e15 =
                  some (Function.update e15 15 (.list (vs.stA.st1.sim.base.seenKyberBaseKeys.map seenKyberToFVal)),
                    { steps := 1 }) := by
                have h150 : e15 0 = gdhVMStateToFVal vs := by
                  rw [h15E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10]
                rw [env_patch rfl h150]; rfl
              refine EvalOk.seq_pureBlock hGetSeen ?_
              rcases eval_call_hasSeenKyber_gdh (oracleSem := oracleSem) cfg S b (dst := 15) (vKs := 15)
                (vU := 2) (vS := 10) (vO := 8) (vCt := 7) (u := k.val) (s := hdr.pqspkId) (o := hdr.spkId)
                (ct := hdr.ekAPk)
                (env := Function.update e15 15 (.list (vs.stA.st1.sim.base.seenKyberBaseKeys.map seenKyberToFVal)))
                hFuelSeen
                (by simp only [Function.update_apply, ↓reduceIte])
                (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12])
                (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h110])
                (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h18])
                (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h17]) with
                ⟨cSeen, hEvSeen, hCSeen⟩
              refine evalOk_seq_pureStmt hEvSeen ?_
              let e16 := Function.update (Function.update e15 15 (.list (vs.stA.st1.sim.base.seenKyberBaseKeys.map seenKyberToFVal)))
                15 (.bool (decide ((k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.stA.st1.sim.base.seenKyberBaseKeys)))
              have hNotSeen : evalPureBlock (.boolNot 13 15) e16 =
                  some (Function.update e16 13 (.bool !decide ((k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.stA.st1.sim.base.seenKyberBaseKeys)),
                    { steps := 1, heap := 2 }) := by
                simp only [evalPureBlock, evalPureAtom, e16, Function.update_apply, ↓reduceIte]
              refine EvalOk.seq_pureBlock hNotSeen ?_
              have hcLkFull : ∀ {maxB}, hdrBytesLe maxB hdr →
                  CostLe (cP + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 2 } + (cSpk + ({ steps := 2, heap := 4 } +
                    ({ steps := 1 } + ({ steps := 1 } + (cOpk + ({ steps := 1 } + ({ steps := 1 } + (cSeen + ({ steps := 1, heap := 2 } + { steps := 1 })))))))))))))
                    0 (64 * mOn + 90) (mOn * maxB) (72 * mOn + 70) := fun {maxB} hHdr =>
                (hCP'.add ((CostLe.of_sh 2 4).add (CostLe.of_step1.add ((CostLe.of_sh 2 0).add
                  (hCSpk'.add ((CostLe.of_sh 2 4).add (CostLe.of_step1.add (CostLe.of_step1.add
                    (hcOpk.add (CostLe.of_step1.add (CostLe.of_step1.add
                      ((hCSeen.mono (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 22 hSt.seenLen) 17)
                        (Nat.mul_le_mul hSt.seenLen hHdr.2.1)
                        (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hSt.seenLen) 12)).add
                        ((CostLe.of_sh 1 2).add CostLe.of_step1))))))))))))).poly_mono [mOn, maxB]
                  (q1 := 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))))))) (q2 := 0)
                  (s1 := 10 * nv 0 + 14 + (2 + (1 + (2 + (14 * nv 0 + 15 + (2 + (1 + (1 + (18 * nv 0 + 26 + (1 + (1 + (22 * nv 0 + 17 + (1 + 1)))))))))))))
                  (s2 := 64 * nv 0 + 90)
                  (b1 := 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (nv 0 * nv 1 + (0 + 0)))))))))))))
                  (b2 := nv 0 * nv 1)
                  (h1 := 12 * nv 0 + 12 + (4 + (0 + (0 + (16 * nv 0 + 12 + (4 + (0 + (0 + (20 * nv 0 + 20 + (0 + (0 + (24 * nv 0 + 12 + (2 + 0)))))))))))))
                  (h2 := 72 * nv 0 + 70)
              cases hSeen : decide ((k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.stA.st1.sim.base.seenKyberBaseKeys) with
              | true =>
                simp only [↓reduceIte]
                refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Bool.not_true]) ?_
                refine (closeNone (cAcc := (cPre + (cH1 + (cH2 + (cH3 + (cH4 + { steps := 1 }))))) +
                    ((({ steps := 1 } + { steps := 1 }) + (cTr + ({ steps := 1, heap := 2 } + { steps := 1 }))) +
                    (({ steps := 1 } + (cHon + ({ steps := 4, heap := 6 } + (cPow + { steps := 1 })))) +
                    (cP + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 2 } + (cSpk + ({ steps := 2, heap := 4 } +
                      ({ steps := 1 } + ({ steps := 1 } + (cOpk + ({ steps := 1 } + ({ steps := 1 } + (cSeen + ({ steps := 1, heap := 2 } + { steps := 1 }))))))))))))))))
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
                      rw [h15E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
                  (by simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcHdr.1, Nat.eq_zero_of_le_zero hCTr.1,
                        Nat.eq_zero_of_le_zero hCP.1, Nat.eq_zero_of_le_zero hCSpk.1, Nat.eq_zero_of_le_zero hcOpk.1,
                        Nat.eq_zero_of_le_zero hCSeen.1, Nat.zero_add, Nat.add_zero]
                      exact Nat.le_trans (Nat.add_le_add hqHon hqPow) hqSendLe)
                  (fun {maxB} hES hInv hHdr {_} hcN => by
                    have hComb := acceptHandshake_cost_combine (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
                      hcHdr hcUsed (hcSend hES hInv hHdr) (hcLkFull hHdr)
                      (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                        (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
                    exact costLe_of_eq (by simp only [FCost.add_assoc]) hComb)).conseq rfl ?_
                intro res e' cN h; simpa only [FCost.add_assoc] using h
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Bool.not_false]) ?_
                have hOVal : isOpk = true → ∃ oe, oEntry? = some oe ∧ e15 20 = opkEntryToFVal (k.val, j.val, thirdVal) oe := by
                  intro hI
                  simp only [opkRes, hI, ↓reduceIte] at hOpkRes
                  cases hFind : vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal)) with
                  | none => rw [hFind] at hOpkRes; cases hOpkRes
                  | some p =>
                    rcases p with ⟨_, oe⟩
                    rw [hFind] at hOpkRes
                    cases hCons : oe.consumed
                    · simp only [Option.bind_some, hCons, Bool.not_false, ↓reduceIte, Option.some.injEq] at hOpkRes
                      subst hOpkRes
                      exact ⟨oe, rfl, (h1520' oe hI (by simp only [opkRes, hI, ↓reduceIte, hFind, Option.bind_some, hCons, Bool.not_false])).1⟩
                    · simp only [Option.bind_some, hCons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOpkRes; cases hOpkRes
                have hOeMem : ∀ oe, isOpk = true → oEntry? = some oe →
                    ((k.val, j.val, thirdVal), oe) ∈ vs.stA.st1.sim.base.opkEntries := by
                  intro oe hI hOe
                  exact (h1520' oe hI (hOpkRes.trans (congrArg some hOe))).2
                refine (eval_acceptCryptoAndFinish (oracleSem := oracleSem) hO hC cfg S b vs isOpk
                  k j thirdVal sid kEntry bEntry oEntry? (e15 20) hdr hon?.isSome hSidInfo hOVal
                  hNoSid hSt hRU hFuel (env := Function.update e16 13 (.bool !false))
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h14])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h15])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h16])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h17])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15Pres 11 (by decide) (by decide) (by decide)]; simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1011])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15E1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h116])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15Pres 17 (by decide) (by decide) (by decide)]; simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1017])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15Pres 18 (by decide) (by decide) (by decide)]; simp only [e14, e13, e12, e11, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h15Pres 19 (by decide) (by decide) (by decide)]; simp only [e14, Function.update_apply, ↓reduceIte])
                  (by simp only [e16, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])).conseq
                    (by
                      dsimp only
                      congr 1; funext cEk; split
                      · rfl
                      · congr 1; funext zIk; split
                        · rfl
                        · congr 1; funext zEk; split
                          · rfl
                          · cases isOpk with
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.not_true]
                              congr 1; funext ss?; cases ss? <;> rfl
                            | true =>
                              cases cfg.opkMode with
                              | true =>
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
                                congr 1; funext ss?; cases ss? <;> rfl
                              | false =>
                                simp only [Bool.not_false, ↓reduceIte, pure_bind]
                                congr 1; funext d4; split
                                · rfl
                                · congr 1; funext ss?; cases ss? <;> rfl) ?_
                intro res eF cCry ⟨heF0, hStF, hRUF, hqCry, hInvCry⟩
                refine ⟨heF0, hStF, hRUF, ?_, ?_⟩
                · simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcPre.1, Nat.eq_zero_of_le_zero hcH1.1,
                    Nat.eq_zero_of_le_zero hcH2.1, Nat.eq_zero_of_le_zero hcH3.1,
                    Nat.eq_zero_of_le_zero hcH4.1, Nat.eq_zero_of_le_zero hCTr.1,
                    Nat.eq_zero_of_le_zero hCP.1, Nat.eq_zero_of_le_zero hCSpk.1,
                    Nat.eq_zero_of_le_zero hcOpk.1, Nat.eq_zero_of_le_zero hCSeen.1,
                    Nat.zero_add, Nat.add_zero]
                  exact Nat.le_trans (Nat.add_le_add hqHon (Nat.add_le_add hqPow hqCry))
                    (NExpr.le_of_check [mOn, mOff] (2 * nv 0 + (1 + (4 * nv 1 + 12 * nv 0 + 13)))
                      (4 * nv 1 + 14 * nv 0 + 14) (by decide))
                · intro maxB hES hInv hHdr
                  have hKB := hInv.prinBytes _ hkMem
                  have hSB := hInv.spkBytes _ hbMem
                  rcases hInvCry hES hInv hKB.1 hKB.2 hSB.1 hSB.2.1 hSB.2.2.1 hSB.2.2.2
                    (fun oe hI hOe => hInv.opkBytes _ (hOeMem oe hI hOe)) hHdr with ⟨hInvF, hRespF, hCCry⟩
                  refine ⟨hInvF, hRespF, ?_⟩
                  have hComb := acceptHandshake_cost_combine (mOn := mOn) (mOff := mOff) (maxB := maxB) (cS := cS) (cB := cB) (cH := cH)
                    hcHdr hcUsed (hcSend hES hInv hHdr) (hcLkFull hHdr) hCCry
                  exact costLe_of_eq (by simp only [FCost.add_assoc]) hComb

end AcceptHandshake

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake
