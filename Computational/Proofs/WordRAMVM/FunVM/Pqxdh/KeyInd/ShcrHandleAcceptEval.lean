/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptFinishEval -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# SH-CR `FunVM` `handleAcceptFn` (fn 61) Evaluation & Coupling

Provides:
1. `acceptHdrOk`, `acceptKoskSenderSpec`, `acceptOpkLookup`, and `handleAcceptSpec`.
2. `eval_handleAcceptFn` (fn 61), establishing `c.q ≤ 12 * mOn + 7`, `FCost` bounds, and
   preservation of `ShcrVMStructInv`, `ShcrVMInv`, `RespUsedInv`, and `PausedFresh`.
3. `evalDistEq_handleAcceptSpec`: `simulateQ (primBaseImpl P)` coupling against
   `pqxdhKeyIndShCrActivePrimImpl1Key true S (.acceptOPK / .acceptNoOPK ...)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleAcceptEval

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup Bytes PrincipalEntry SpkBundleEntry OpkEntry HandshakeHdr
  AcceptKeysInput SessionId KeyIndQuery KeyIndResponse KeyIndState PrimQuery primSpec Primitives
  PrimBaseSpec primBaseImpl buildSecrets checkAndMarkKyberBaseKeySeen)
open _root_.SignalPqxdh.Security (primQ acceptKeysPrim evalHkdfOrRoPrim findHonestPrincipalPrim
  recordKeyIndRespPrim pqxdhKeyIndImplPrim koskSenderOkPrim)
open _root_.SignalPqxdh.Security.RoKem (KeyIndShCrState isNoneKeyIndResp liftShCrBasePrim
  recordAcceptKemGenericPrim runKeyIndShCrAcceptPrim pqxdhKeyIndShCrPrimImpl)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (pqxdhKeyIndShCrActivePrimImpl1Key)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FStmt FProg FEnv FCost OracleHandler
  mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (HandlesPrimOracle CryptoInstalled
  primQueryOp optToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId idRevList
  idFindPrinById idFindSpkByKey idFindOpkByKey idHasTriple idHasSeenKyber idHasBytes
  idFindHonestPrin idIsAdvReg idSessionPartner idFindPartner idMapConsumeOpk idEvalRo
  idAcceptFinish revListFn findPrinByIdFn findSpkByKeyFn findOpkByKeyFn hasTripleFn
  hasSeenKyberFn hasBytesFn findHonestPrinFn isAdvRegFn sessionPartnerFn findPartnerFn
  mapConsumeOpkFn evalRoFn acceptFinishFn handleAcceptFn mkRespNone handshakeHdrToFVal
  keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  ShcrVMState ShcrVMInv prinEntryToFVal spkEntryToFVal opkEntryToFVal tripleToFVal
  seenKyberToFVal shcrVMStateToFVal hdrBytesLe fuel_succ_of_add_le uint32_beq_ofNat_iff
  RegMap rmGet EnvAgrees envAgrees_mkCalleeEnv
  evalOk_peel_regs evalOk_block_regs evalOk_call_regs evalOk_seq_call_regs
  evalOk_seq_call_pure_regs evalOk_ifTrue_true_regs evalOk_ifTrue_false_regs nv nle_trans)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_findPrinByIdFn
  eval_findSpkByKeyFn eval_findOpkByKeyFn eval_hasTripleFn eval_hasSeenKyberFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (fcost_add_steps
  fcost_add_bulk fcost_add_q fcost_add_heap EmitShort primUnitStep primUnitBulk primUnitHeap
  findHonestPrinSpec eval_findHonestPrinFn isAdvRegSpec eval_isAdvRegFn
  simulateQ_primQ_isCanonical simulateQ_primQ_x25519 simulateQ_primQ_kemDecaps
  simulateQ_koskSenderOk)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (ShcrVMStructInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval (stripProvHst)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval (PausedFresh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval (opkOptToFVal
  RespUsedInv acceptFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptFinishEval (eval_acceptFinishFn
  acceptFinishTargetPrim evalDistEq_acceptFinishSpec)

/-! ## 1. `handleAcceptSpec` & Pure Guard Helpers -/

/-- Header well-formedness check performed at entry to `handleAcceptFn` (fn 61). -/
@[expose] def acceptHdrOk (isOpk : Bool) (j thirdVal : Nat) (hdr : HandshakeHdr) : Bool :=
  hdr.spkId == UInt32.ofNat j &&
  hdr.pqspkId == UInt32.ofNat j &&
  hdr.ikAPk.length == 32 &&
  hdr.ekAPk.length == 32 &&
  (if isOpk then hdr.opkId? == some (UInt32.ofNat thirdVal) else hdr.opkId? == none)

/-- KOSK sender check performed by `handleAcceptFn` (fn 61). -/
@[expose] def acceptKoskSenderSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (ikAPk : Bytes) : OracleComp (unifSpec + W) Bool :=
  findHonestPrinSpec emitPrim vs.hst.base.principals ikAPk >>= fun p? =>
    if p?.isSome then pure true else isAdvRegSpec emitPrim vs.hst.base.advKeys ikAPk

/-- Optional OPK lookup and unconsumed check performed by `handleAcceptFn` (fn 61). -/
@[expose] def acceptOpkLookup {S : Setup} (vs : ShcrVMState S) (isOpk : Bool)
    (k j thirdVal : Nat) : Option (Option OpkEntry) :=
  if isOpk then
    match vs.hst.base.opkEntries.find? fun p => p.1 == (k, j, thirdVal) with
    | none => none
    | some (_, oEntry) => if oEntry.consumed then none else some (some oEntry)
  else
    some none

/-- Pure `OracleComp` specification for `handleAcceptFn` (fn 61). -/
@[expose] def handleAcceptSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (hdr : HandshakeHdr) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  if !acceptHdrOk isOpk j.val thirdVal hdr then
    pure (.noneResp, vs.hst)
  else if (if isOpk then vs.hst.base.usedRecvOPK else vs.hst.base.usedRecvNoOPK).contains (k.val, j.val, thirdVal) then
    pure (.noneResp, vs.hst)
  else
    acceptKoskSenderSpec emitPrim vs hdr.ikAPk >>= fun koskOk =>
    if !koskOk then
      pure (.noneResp, vs.hst)
    else
      match vs.hst.base.principals.find? fun p => p.1 == k.val with
      | none => pure (.noneResp, vs.hst)
      | some (_, kEntry) =>
        match vs.hst.base.spkBundles.find? fun p => p.1 == (k.val, j.val) with
        | none => pure (.noneResp, vs.hst)
        | some (_, bEntry) =>
          match acceptOpkLookup vs isOpk k.val j.val thirdVal with
          | none => pure (.noneResp, vs.hst)
          | some oEntry? =>
            if vs.hst.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) then
              pure (.noneResp, vs.hst)
            else
              acceptFinishSpec emitPrim vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr

/-! ## 2. Evaluation of `handleAcceptFn` (fn 61) -/

section EvalHandleAccept
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {oracleSem : OracleHandler W}
  {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {cS cB cH : Nat}

private theorem mkReg {env : FEnv} {m m' : RegMap} (hA : EnvAgrees env m) (r : FVar) {v : FVal}
    (hr : rmGet m r = some v) (hA' : EnvAgrees env m') : EnvAgrees env ((r, v) :: m') :=
  EnvAgrees.cons (hA.get r hr) hA'

private theorem nat_beq_eq_decide (a b : Nat) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

private theorem acceptFinishSpec_sessions_eq {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (acceptFinishSpec emitPrim vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr)) :
    res.2.base.sessions = vs.hst.base.sessions := by
  dsimp only [acceptFinishSpec] at hMem
  rcases MonadAttach.mem_support_bind.mp hMem with ⟨c, _, hMem⟩
  by_cases hc : (!c) = true; · simp only [hc, ite_true, MonadAttach.mem_support_pure] at hMem; rw [hMem]
  simp only [hc, Bool.false_eq_true, ite_false] at hMem; rcases MonadAttach.mem_support_bind.mp hMem with ⟨d1, _, hMem⟩
  by_cases h1 : (d1 == List.replicate 32 0) = true; · simp only [h1, ite_true, MonadAttach.mem_support_pure] at hMem; rw [hMem]
  simp only [h1, Bool.false_eq_true, ite_false] at hMem; rcases MonadAttach.mem_support_bind.mp hMem with ⟨d2, _, hMem⟩
  by_cases h2 : (d2 == List.replicate 32 0) = true; · simp only [h2, ite_true, MonadAttach.mem_support_pure] at hMem; rw [hMem]
  simp only [h2, Bool.false_eq_true, ite_false] at hMem; rcases MonadAttach.mem_support_bind.mp hMem with ⟨d3, _, hMem⟩
  by_cases h3 : (d3 == List.replicate 32 0) = true; · simp only [h3, ite_true, MonadAttach.mem_support_pure] at hMem; rw [hMem]
  simp only [h3, Bool.false_eq_true, ite_false] at hMem; rcases MonadAttach.mem_support_bind.mp hMem with ⟨p4, _, hMem⟩
  by_cases h4 : (!p4.1) = true; · simp only [h4, ite_true, MonadAttach.mem_support_pure] at hMem; rw [hMem]
  simp only [h4, Bool.false_eq_true, ite_false] at hMem; rcases MonadAttach.mem_support_bind.mp hMem with ⟨ss?, _, hMem⟩
  cases ss? with
  | none => simp only [MonadAttach.mem_support_pure] at hMem; rw [hMem]
  | some _ =>
    rcases MonadAttach.mem_support_bind.mp hMem with ⟨_, _, hMem⟩
    rcases MonadAttach.mem_support_bind.mp hMem with ⟨_, _, hMem⟩
    rcases MonadAttach.mem_support_bind.mp hMem with ⟨_, _, hMem⟩
    rcases MonadAttach.mem_support_bind.mp hMem with ⟨_, _, hMem⟩
    simp only [MonadAttach.mem_support_pure] at hMem; rw [hMem]; rfl

private theorem respFresh_of_not_used {S : Setup} {vs : ShcrVMState S} (hRU : RespUsedInv vs)
    {isOpk : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat} {sid : SessionId S}
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
                (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hNotUsed : (k.val, j.val, thirdVal) ∉
      if isOpk then vs.hst.base.usedRecvOPK else vs.hst.base.usedRecvNoOPK) :
    ∀ r ∈ vs.hst.base.respSessions, r.sid ≠ sid := by
  intro r hr hEq; have hMem := hRU r hr; rw [hEq] at hMem
  cases isOpk with
  | true => rcases hSidInfo.1 rfl with ⟨o, rfl, hS⟩; simp only [hS, ite_true] at hMem hNotUsed; exact hNotUsed hMem
  | false => rcases hSidInfo.2 rfl with ⟨l, rfl, hS⟩; simp only [hS, Bool.false_eq_true, ite_false] at hMem hNotUsed; exact hNotUsed hMem

private def HaPost {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH mOn mOff : Nat) (vs : ShcrVMState S) (hdr : HandshakeHdr)
    (qK qC sM sC bM bX hM hC : Nat)
    (res : KeyIndResponse × KeyIndShCrState S) (e' : FEnv) (c : FCost) : Prop :=
  ∃ t' : AvlTree,
    let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
    e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
    ShcrVMStructInv S (mOn + 1) mOff vs' ∧ RespUsedInv vs' ∧ (PausedFresh vs → PausedFresh vs') ∧
    c.q ≤ qK * mOn + qC ∧
    (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
      ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
      c.steps ≤ (qK * mOn + qC) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + sM * mOn + sC ∧
      c.bulk ≤ (qK * mOn + qC) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + bM * mOn + 20) * maxB + bX ∧
      c.heap ≤ (qK * mOn + qC) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + hM * mOn + 25 * maxB + hC)

private theorem eval_if_false_none {S : Setup} {p : FProg} {fuel : Nat} {sThen : FStmt}
    {vs : ShcrVMState S} {env : FEnv} {m : RegMap} (hA : EnvAgrees env m)
    (h0 : rmGet m 0 = some (shcrVMStateToFVal vs)) (h13 : rmGet m 13 = some (.bool false))
    {post : (KeyIndResponse × KeyIndShCrState S) → FEnv → FCost → Prop}
    (hPost : ∀ e', e' 0 = .tuple [shcrVMStateToFVal vs, keyIndRespToFVal .noneResp] →
      post (.noneResp, vs.hst) e' { steps := 6, heap := 8 }) :
    EvalOk oracleSem p fuel (.ifTrue 13 sThen (mkRespNone 0 0 22 23)) env (pure (.noneResp, vs.hst)) post := by
  refine evalOk_ifTrue_false_regs hA h13 rfl ?_
  refine evalOk_block_regs (c := { steps := 5, heap := 8 }) (EnvAgrees.cons (hA.get 0 h0) .nil) rfl rfl ?_
  intro e' hA'
  exact hPost e' (hA'.get 0 rfl)

private def haCallFinStmt : FStmt := seqList [.mkTuple 21 [2, 3, 4, 18, 19, 20, 5], .call 0 idAcceptFinish [0, 1, 21]]
private def haPostOpkStmt : FStmt := seqList [.getField 16 0 8, .call 15 idHasSeenKyber [16, 2, 10, 8, 7], .boolNot 13 15, .ifTrue 13 haCallFinStmt (mkRespNone 0 0 22 23)]
private def haOpkBranchStmt : FStmt := .ifTrue 1 (seqList [.getField 16 0 3, .call 20 idFindOpkByKey [16, 2, 3, 4], .getTag 16 20, .natOp 13 .eq 16 17, .ifTrue 13 (seqList [.getPay 20 20, .getField 16 20 5, .boolNot 13 16]) .skip]) (seqList [.constUnit 20, .constBool 13 true])
private def haPostSpkStmt : FStmt := seqList [.getPay 19 19, haOpkBranchStmt, .ifTrue 13 haPostOpkStmt (mkRespNone 0 0 22 23)]
private def haPostPrinStmt : FStmt := seqList [.getPay 18 18, .getField 16 0 2, .call 19 idFindSpkByKey [16, 2, 3], .getTag 16 19, .natOp 13 .eq 16 17, .ifTrue 13 haPostSpkStmt (mkRespNone 0 0 22 23)]
private def haPostKoskStmt : FStmt := seqList [.call 18 idFindPrinById [14, 2], .getTag 16 18, .natOp 13 .eq 16 17, .ifTrue 13 haPostPrinStmt (mkRespNone 0 0 22 23)]
private def haPostUsedStmt : FStmt := seqList [.getField 14 0 1, .call 15 idFindHonestPrin [14, 6], .getTag 16 15, .constNat 17 1, .natOp 13 .eq 16 17, .ifTrue 13 .skip (seqList [.getField 16 0 10, .call 13 idIsAdvReg [16, 6]]), .ifTrue 13 haPostKoskStmt (mkRespNone 0 0 22 23)]
private def haPostHdrStmt : FStmt := seqList [.ifTrue 1 (.getField 14 0 6) (.getField 14 0 7), .call 15 idHasTriple [14, 2, 3, 4], .boolNot 13 15, .ifTrue 13 haPostUsedStmt (mkRespNone 0 0 22 23)]

private def haPostKoskComp {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (hdr : HandshakeHdr) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  match vs.hst.base.principals.find? fun p => p.1 == k.val with
  | none => pure (.noneResp, vs.hst)
  | some (_, kEntry) =>
    match vs.hst.base.spkBundles.find? fun p => p.1 == (k.val, j.val) with
    | none => pure (.noneResp, vs.hst)
    | some (_, bEntry) =>
      match acceptOpkLookup vs isOpk k.val j.val thirdVal with
      | none => pure (.noneResp, vs.hst)
      | some oEntry? =>
        if vs.hst.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) then
          pure (.noneResp, vs.hst)
        else
          acceptFinishSpec emitPrim vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr

private theorem le_of_add2_le {a b c d : Nat} (h : a + b + c ≤ d) : a ≤ d :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right _ c) h)

private theorem eval_haPostOpk (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p) (hRev : p[idRevList]? = some revListFn)
    (hHSK : p[idHasSeenKyber]? = some hasSeenKyberFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn) (hFPa : p[idFindPartner]? = some findPartnerFn)
    (hMC : p[idMapConsumeOpk]? = some mapConsumeOpkFn) (hER : p[idEvalRo]? = some evalRoFn) (hAF : p[idAcceptFinish]? = some acceptFinishFn)
    {S : Setup} {mOn mOff f' : Nat} (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 8 ≤ f')
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (hRU : RespUsedInv vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
                (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hNotUsed : (k.val, j.val, thirdVal) ∉ if isOpk then vs.hst.base.usedRecvOPK else vs.hst.base.usedRecvNoOPK)
    (kEntry : PrincipalEntry) (hkMem : (k.val, kEntry) ∈ vs.hst.base.principals)
    (bEntry : SpkBundleEntry) (hbMem : ((k.val, j.val), bEntry) ∈ vs.hst.base.spkBundles)
    (oEntry? : Option OpkEntry)
    (hOpkT : isOpk = true → ∃ oe, oEntry? = some oe ∧ ((k.val, j.val, thirdVal), oe) ∈ vs.hst.base.opkEntries)
    (hOpkF : isOpk = false → oEntry? = none) (hdr : HandshakeHdr) (e7 : FEnv)
    (hA : EnvAgrees e7 [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
      (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (7, .bytes hdr.ekAPk), (8, .nat hdr.spkId.toNat),
      (10, .nat hdr.pqspkId.toNat), (18, prinEntryToFVal k.val kEntry),
      (19, spkEntryToFVal (k.val, j.val) bEntry), (20, opkOptToFVal k.val j.val thirdVal oEntry?)]) :
    EvalOk oracleSem p (f' + 1) haPostOpkStmt e7
      (if vs.hst.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) then
        pure (.noneResp, vs.hst) else acceptFinishSpec emitPrim vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr)
      (HaPost emitPrim cS cB cH mOn mOff vs hdr 10 6 210 825 10 510 220 1085) := by
  have hSeenLen := hSt.seenLen
  dsimp only [haPostOpkStmt, seqList]
  refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hA rfl ?_; intro _ hA1
  obtain ⟨eK, cK, hHSK0, hHSKv, hsK, hbK, hqK, hhK⟩ :=
    eval_hasSeenKyberFn (oracleSem := oracleSem) vs.hst.base.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk
      (fuel := f') (Nat.le_trans hSeenLen (le_of_add2_le hFuel))
  refine evalOk_seq_call_pure_regs (args := [16, 2, 10, 8, 7]) hHSK rfl hA1 rfl hHSK0 hHSKv ?_; intro _ hA2
  refine evalOk_peel_regs (n := 1) (cPre := { steps := 1, heap := 2 }) hA2 rfl ?_; intro _ hA3
  have hA3' := hA3.rebind 13 (.bool (!vs.hst.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)))
    (by rw [hA3.get 13 rfl, List.contains_eq_mem])
  have hsK' := Nat.le_trans hsK (Nat.add_le_add_right (Nat.mul_le_mul_left 22 hSeenLen) 10)
  have hhK' := Nat.le_trans hhK (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hSeenLen) 12)
  cases hSeen : vs.hst.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) with
  | true =>
    have hA3t := hA3'.rebind 13 (.bool false) (by rw [hA3'.get 13 rfl, hSeen]; rfl)
    refine eval_if_false_none hA3t rfl rfl fun eEnd hEnd0 => ?_
    refine ⟨vs.roTree, hEnd0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU, id,
      by simp only [fcost_add_q, hqK, Nat.zero_add]; exact Nat.zero_le _,
      fun {maxB} _ hInv hHdr => ?_⟩
    have hbK' := Nat.le_trans hbK (Nat.mul_le_mul hSeenLen hHdr.2.1)
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_zero]
    exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
      nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
        (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (show _ ≤ 7 from Nat.le_of_ble_eq_true rfl) hsK')
          (show _ ≤ 7 from Nat.le_of_ble_eq_true rfl)) 1)
        (e1 := 1 + ((7 + (22 * nv 0 + 10)) + 7)) (e2 := (10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 210 * nv 0 + 825),
      nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hbK'
        (e1 := nv 0 * nv 3) (e2 := (10 * nv 0 + 6) * nv 1 + (4 * nv 2 + 10 * nv 0 + 20) * nv 3 + 510),
      nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
        (Nat.add_le_add hhK' (show _ ≤ 10 from Nat.le_of_ble_eq_true rfl))
        (e1 := (24 * nv 0 + 12) + 10) (e2 := (10 * nv 0 + 6) * nv 1 + 140 * nv 2 + 220 * nv 0 + 25 * nv 3 + 1085)⟩
  | false =>
    have hA3f := hA3'.rebind 13 (.bool true) (by rw [hA3'.get 13 rfl, hSeen]; rfl)
    refine evalOk_ifTrue_true_regs hA3f rfl rfl ?_
    dsimp only [haCallFinStmt, seqList]
    refine evalOk_peel_regs (n := 1) (cPre := { steps := 8, heap := 9 }) hA3f rfl ?_; intro _ hA4
    have hAFSid : (isOpk = true → ∃ o : Fin S.N_opk, ∃ oe, thirdVal = o.val ∧ sid = .recvOPK k j o ∧ oEntry? = some oe ∧ (k.val, j.val, o.val) ∉ vs.hst.base.usedRecvOPK) ∧
        (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧ oEntry? = none ∧ (k.val, j.val, l.val) ∉ vs.hst.base.usedRecvNoOPK) :=
      ⟨fun hT => by rcases hSidInfo.1 hT with ⟨o, rfl, hS⟩; rcases hOpkT hT with ⟨oe, hOE, _⟩; simp only [hT, ite_true] at hNotUsed; exact ⟨o, oe, rfl, hS, hOE, hNotUsed⟩,
       fun hF => by rcases hSidInfo.2 hF with ⟨l, rfl, hS⟩; simp only [hF, Bool.false_eq_true, ite_false] at hNotUsed; exact ⟨l, rfl, hS, hOpkF hF, hNotUsed⟩⟩
    refine evalOk_call_regs (args := [0, 1, 21]) hAF rfl hA4 rfl ?_
    refine ShcrEvalBase.EvalOk.conseq_support (eval_acceptFinishFn hO hC hAvl hInst hRev hFP hSP hFPa hMC hER (fuel := f') hFuel
      vs hSt isOpk k j thirdVal sid kEntry bEntry oEntry? hdr hAFSid (respFresh_of_not_used hRU hSidInfo hNotUsed))
      fun res e0 c0 hSup h => ?_
    rcases h with ⟨t', h0', hSt', hRU', hq0, hc0⟩
    have hSessEq := acceptFinishSpec_sessions_eq emitPrim vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr hSup
    refine ⟨t', by rw [Function.update_self, h0'], hSt', hRU' hRU,
      fun hPF p hp => ⟨(hPF p hp).1, by simpa [hSessEq] using (hPF p hp).2⟩,
      by simp only [fcost_add_q, hqK, Nat.zero_add]; exact hq0, fun {maxB} hSh hInv hHdr => ?_⟩
    obtain ⟨hk1, hk2⟩ := hInv.prinBytes (k.val, kEntry) hkMem
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hInv.spkBytes ((k.val, j.val), bEntry) hbMem
    have hoB : ∀ oe, oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB := fun oe hoe => by
      cases isOpk with
      | false => rw [hOpkF rfl] at hoe; cases hoe
      | true => rcases hOpkT rfl with ⟨oe', hoe', hM⟩; rw [hoe] at hoe'; rcases Option.some.inj hoe' with rfl; exact hInv.opkBytes _ hM
    obtain ⟨hInv', hs0, hb0, hh0⟩ := hc0 hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 hoB
    have hbK' := Nat.le_trans hbK (Nat.mul_le_mul hSeenLen hHdr.2.1)
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
    have hStTail : 1 + (1 + (8 + (1 + 1 + 1 + 2 + c0.steps))) ≤
        (10 * mOn + 6) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 185 * mOn + 780 :=
      nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
        (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
          (Nat.add_le_add (show _ ≤ 5 from Nat.le_of_ble_eq_true rfl) hs0) 8) 1) 1)
        (e1 := 1 + (1 + (8 + (5 + ((10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 185 * nv 0 + 760)))))
        (e2 := (10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 185 * nv 0 + 780)
    exact ⟨hInv',
      nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
        (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (show _ ≤ 7 from Nat.le_of_ble_eq_true rfl) hsK') hStTail) 1)
        (e1 := 1 + ((7 + (22 * nv 0 + 10)) + ((10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 185 * nv 0 + 780)))
        (e2 := (10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 210 * nv 0 + 825),
      nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] (Nat.add_le_add hbK' hb0)
        (e1 := nv 0 * nv 3 + ((10 * nv 0 + 6) * nv 1 + (4 * nv 2 + 9 * nv 0 + 20) * nv 3 + 500))
        (e2 := (10 * nv 0 + 6) * nv 1 + (4 * nv 2 + 10 * nv 0 + 20) * nv 3 + 510),
      nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
        (Nat.add_le_add hhK' (Nat.add_le_add_left (Nat.add_le_add_left hh0 9) 2))
        (e1 := (24 * nv 0 + 12) + (2 + (9 + ((10 * nv 0 + 6) * nv 1 + 140 * nv 2 + 190 * nv 0 + 25 * nv 3 + 1020))))
        (e2 := (10 * nv 0 + 6) * nv 1 + 140 * nv 2 + 220 * nv 0 + 25 * nv 3 + 1085)⟩

private theorem eval_haOpkBranch {p : FProg} (hFOK : p[idFindOpkByKey]? = some findOpkByKeyFn)
    {S : Setup} {mOn mOff f' : Nat} (hFuel : mOn ≤ f') (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (e6 : FEnv)
    (hA : EnvAgrees e6 [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
      (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (7, .bytes hdr.ekAPk), (8, .nat hdr.spkId.toNat),
      (10, .nat hdr.pqspkId.toNat), (17, .nat 1), (18, prinEntryToFVal k.val kEntry),
      (19, spkEntryToFVal (k.val, j.val) bEntry)]) :
    EvalOk oracleSem p (f' + 1) haOpkBranchStmt e6 (pure ())
      (fun _ e7 c7 =>
        EnvAgrees e7 [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
          (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (7, .bytes hdr.ekAPk), (8, .nat hdr.spkId.toNat),
          (10, .nat hdr.pqspkId.toNat), (13, .bool (acceptOpkLookup vs isOpk k.val j.val thirdVal).isSome),
          (18, prinEntryToFVal k.val kEntry), (19, spkEntryToFVal (k.val, j.val) bEntry)] ∧
        (∀ oEntry?, acceptOpkLookup vs isOpk k.val j.val thirdVal = some oEntry? →
          e7 20 = opkOptToFVal k.val j.val thirdVal oEntry? ∧
          (isOpk = true → ∃ oe, oEntry? = some oe ∧ ((k.val, j.val, thirdVal), oe) ∈ vs.hst.base.opkEntries) ∧
          (isOpk = false → oEntry? = none)) ∧
        c7.q = 0 ∧ c7.steps ≤ 18 * mOn + 30 ∧ c7.bulk = 0 ∧ c7.heap ≤ 20 * mOn + 28) := by
  have hOpkLen := hSt.opkLen
  dsimp only [haOpkBranchStmt]
  cases isOpk with
  | false =>
    refine evalOk_ifTrue_false_regs hA rfl rfl ?_
    refine evalOk_block_regs (c := { steps := 2, heap := 3 }) hA rfl rfl ?_; intro _ hA1
    refine ⟨mkReg hA1 0 rfl <| mkReg hA1 1 rfl <| mkReg hA1 2 rfl <| mkReg hA1 3 rfl <|
        mkReg hA1 4 rfl <| mkReg hA1 5 rfl <| mkReg hA1 7 rfl <| mkReg hA1 8 rfl <|
        mkReg hA1 10 rfl <| mkReg hA1 13 rfl <| mkReg hA1 18 rfl <| mkReg hA1 19 rfl .nil,
      fun oEntry? ho => ?_, rfl, Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl), rfl,
      Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl)⟩
    simp only [acceptOpkLookup, Bool.false_eq_true, ite_false, Option.some.injEq] at ho; subst ho
    exact ⟨hA1.get 20 rfl, (fun h => by cases h), fun _ => rfl⟩
  | true =>
    refine evalOk_ifTrue_true_regs hA rfl rfl ?_
    dsimp only [seqList]
    refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hA rfl ?_; intro _ hA1
    obtain ⟨eO, cO, hFO0, hFOv, hsO, hbO, hqO, hhO⟩ :=
      eval_findOpkByKeyFn (oracleSem := oracleSem) vs.hst.base.opkEntries k.val j.val thirdVal
        (fuel := f') (Nat.le_trans hOpkLen hFuel)
    refine evalOk_seq_call_pure_regs (args := [16, 2, 3, 4]) hFOK rfl hA1 rfl hFO0 hFOv ?_; intro _ hA2
    have hsO' := Nat.le_trans hsO (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hOpkLen) 10)
    have hhO' := Nat.le_trans hhO (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hOpkLen) 12)
    cases hOFind : vs.hst.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal)) with
    | none =>
      have hA2' := hA2.rebind 20 (optToFVal (fun e : (Nat × Nat × Nat) × OpkEntry => opkEntryToFVal e.1 e.2) none)
        (by rw [hA2.get 20 rfl, hOFind])
      refine evalOk_block_regs (c := { steps := 3, heap := 4 }) hA2' rfl rfl ?_; intro _ hA3
      refine ⟨mkReg hA3 0 rfl <| mkReg hA3 1 rfl <| mkReg hA3 2 rfl <| mkReg hA3 3 rfl <|
          mkReg hA3 4 rfl <| mkReg hA3 5 rfl <| mkReg hA3 7 rfl <| mkReg hA3 8 rfl <|
          mkReg hA3 10 rfl <|
          EnvAgrees.cons (by rw [hA3.get 13 rfl]; simp only [acceptOpkLookup, ↓reduceIte, hOFind, Option.isSome_none]; rfl) <|
          mkReg hA3 18 rfl <| mkReg hA3 19 rfl .nil,
        (fun _ ho => by simp only [acceptOpkLookup, ↓reduceIte, hOFind] at ho; cases ho),
        (by simp only [fcost_add_q, hqO, Nat.zero_add]),
        (by simp only [fcost_add_steps, List.length_cons, List.length_nil]
            exact nle_trans [mOn] (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
              (Nat.add_le_add (show _ ≤ 6 from Nat.le_of_ble_eq_true rfl) hsO')
              (show _ ≤ 3 from Nat.le_of_ble_eq_true rfl)) 1) 1)
              (e1 := 1 + (1 + ((6 + (18 * nv 0 + 10)) + 3))) (e2 := 18 * nv 0 + 30)),
        (by simp only [fcost_add_bulk, hbO, Nat.zero_add]),
        (by simp only [fcost_add_heap, Nat.zero_add]
            exact nle_trans [mOn] (Nat.add_le_add hhO' (show _ ≤ 4 from Nat.le_of_ble_eq_true rfl))
              (e1 := (20 * nv 0 + 12) + 4) (e2 := 20 * nv 0 + 28))⟩
    | some oPair =>
      rcases oPair with ⟨oIdx, oEntry⟩
      have hoIdx : oIdx = (k.val, j.val, thirdVal) := beq_iff_eq.mp (by simpa using List.find?_some hOFind)
      subst hoIdx
      have hoMem : ((k.val, j.val, thirdVal), oEntry) ∈ vs.hst.base.opkEntries := List.mem_of_find?_eq_some hOFind
      have hA2' := hA2.rebind 20 (optToFVal (fun e => opkEntryToFVal e.1 e.2) (some ((k.val, j.val, thirdVal), oEntry)))
        (by rw [hA2.get 20 rfl, hOFind])
      refine evalOk_block_regs (c := { steps := 6, heap := 6 }) hA2' rfl rfl ?_; intro _ hA3
      refine ⟨mkReg hA3 0 rfl <| mkReg hA3 1 rfl <| mkReg hA3 2 rfl <| mkReg hA3 3 rfl <|
          mkReg hA3 4 rfl <| mkReg hA3 5 rfl <| mkReg hA3 7 rfl <| mkReg hA3 8 rfl <|
          mkReg hA3 10 rfl <|
          EnvAgrees.cons (by rw [hA3.get 13 rfl]; cases hC : oEntry.consumed <;> simp only [acceptOpkLookup, ↓reduceIte, hOFind, hC, Bool.not_true, Bool.not_false, Bool.false_eq_true, Option.isSome_none, Option.isSome_some]) <|
          mkReg hA3 18 rfl <| mkReg hA3 19 rfl .nil,
        (fun oEntry? ho => by
          cases hC : oEntry.consumed
          · simp only [acceptOpkLookup, ↓reduceIte, hOFind, hC, Bool.false_eq_true, Option.some.injEq] at ho; subst ho
            exact ⟨hA3.get 20 rfl, (fun _ => ⟨oEntry, rfl, hoMem⟩), fun h => by cases h⟩
          · simp only [acceptOpkLookup, ↓reduceIte, hOFind, hC] at ho; cases ho),
        (by simp only [fcost_add_q, hqO, Nat.zero_add]),
        (by simp only [fcost_add_steps, List.length_cons, List.length_nil]
            exact nle_trans [mOn] (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
              (Nat.add_le_add (show _ ≤ 6 from Nat.le_of_ble_eq_true rfl) hsO')
              (show _ ≤ 6 from Nat.le_of_ble_eq_true rfl)) 1) 1)
              (e1 := 1 + (1 + ((6 + (18 * nv 0 + 10)) + 6))) (e2 := 18 * nv 0 + 30)),
        (by simp only [fcost_add_bulk, hbO, Nat.zero_add]),
        (by simp only [fcost_add_heap, Nat.zero_add]
            exact nle_trans [mOn] (Nat.add_le_add hhO' (show _ ≤ 6 from Nat.le_of_ble_eq_true rfl))
              (e1 := (20 * nv 0 + 12) + 6) (e2 := 20 * nv 0 + 28))⟩

private theorem eval_haPostKosk (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p) (hRev : p[idRevList]? = some revListFn)
    (hFPB : p[idFindPrinById]? = some findPrinByIdFn) (hFSK : p[idFindSpkByKey]? = some findSpkByKeyFn)
    (hFOK : p[idFindOpkByKey]? = some findOpkByKeyFn) (hHSK : p[idHasSeenKyber]? = some hasSeenKyberFn)
    (hFP : p[idFindHonestPrin]? = some findHonestPrinFn) (hSP : p[idSessionPartner]? = some sessionPartnerFn)
    (hFPa : p[idFindPartner]? = some findPartnerFn) (hMC : p[idMapConsumeOpk]? = some mapConsumeOpkFn)
    (hER : p[idEvalRo]? = some evalRoFn) (hAF : p[idAcceptFinish]? = some acceptFinishFn)
    {S : Setup} {mOn mOff f' : Nat} (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 8 ≤ f')
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (hRU : RespUsedInv vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
                (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hNotUsed : (k.val, j.val, thirdVal) ∉ if isOpk then vs.hst.base.usedRecvOPK else vs.hst.base.usedRecvNoOPK)
    (hdr : HandshakeHdr) (env : FEnv)
    (hA : EnvAgrees env [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
      (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (7, .bytes hdr.ekAPk), (8, .nat hdr.spkId.toNat),
      (10, .nat hdr.pqspkId.toNat), (14, .list (vs.hst.base.principals.map fun e => prinEntryToFVal e.1 e.2)),
      (17, .nat 1)]) :
    EvalOk oracleSem p (f' + 1) haPostKoskStmt env (haPostKoskComp emitPrim vs isOpk k j thirdVal sid hdr)
      (HaPost emitPrim cS cB cH mOn mOff vs hdr 10 6 255 920 10 510 270 1170) := by
  have hPLen := hSt.prinLen; have hSpkLen := hSt.spkLen; have hFuelM : mOn ≤ f' := le_of_add2_le hFuel
  obtain ⟨eP, cP, hFP0, hFPv, hsP, hbP, hqP, hhP⟩ :=
    eval_findPrinByIdFn (oracleSem := oracleSem) vs.hst.base.principals k.val (fuel := f') (Nat.le_trans hPLen hFuelM)
  have hsP' := Nat.le_trans hsP (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hPLen) 10)
  have hhP' := Nat.le_trans hhP (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hPLen) 12)
  dsimp only [haPostKoskStmt, haPostKoskComp, seqList]
  refine evalOk_seq_call_pure_regs (args := [14, 2]) hFPB rfl hA rfl hFP0 hFPv ?_; intro _ hA1
  cases hPFind : vs.hst.base.principals.find? (fun p => p.1 == k.val) with
  | none =>
    have hA1' := hA1.rebind 18 (optToFVal (fun e : Nat × PrincipalEntry => prinEntryToFVal e.1 e.2) none) (by rw [hA1.get 18 rfl, hPFind])
    refine evalOk_peel_regs (n := 2) (cPre := { steps := 2, heap := 4 }) hA1' rfl ?_; intro _ hA2
    refine eval_if_false_none hA2 rfl rfl fun eEnd hEnd0 => ?_
    refine ⟨vs.roTree, hEnd0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU, id,
      by simp only [fcost_add_q, hqP, Nat.zero_add]; exact Nat.zero_le _, fun {maxB} _ hInv _ => ?_⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hbP, Nat.zero_add, Nat.add_zero]
    exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
      nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
        (Nat.add_le_add (Nat.add_le_add (show _ ≤ 4 from Nat.le_of_ble_eq_true rfl) hsP')
          (show _ ≤ 8 from Nat.le_of_ble_eq_true rfl))
        (e1 := (4 + (10 * nv 0 + 10)) + 8) (e2 := (10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 255 * nv 0 + 920),
      Nat.zero_le _,
      nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
        (Nat.add_le_add hhP' (show _ ≤ 12 from Nat.le_of_ble_eq_true rfl))
        (e1 := (12 * nv 0 + 12) + 12) (e2 := (10 * nv 0 + 6) * nv 1 + 140 * nv 2 + 270 * nv 0 + 25 * nv 3 + 1170)⟩
  | some kPair =>
    rcases kPair with ⟨kIdx, kEntry⟩
    have hkIdx : kIdx = k.val := beq_iff_eq.mp (by simpa using List.find?_some hPFind); subst hkIdx
    have hkMem : (k.val, kEntry) ∈ vs.hst.base.principals := List.mem_of_find?_eq_some hPFind
    have hA1' := hA1.rebind 18 (optToFVal (fun e => prinEntryToFVal e.1 e.2) (some (k.val, kEntry))) (by rw [hA1.get 18 rfl, hPFind])
    refine evalOk_peel_regs (n := 2) (cPre := { steps := 2, heap := 4 }) hA1' rfl ?_; intro _ hA2
    refine evalOk_ifTrue_true_regs hA2 rfl rfl ?_
    dsimp only [haPostPrinStmt, seqList]
    refine evalOk_peel_regs (n := 2) (cPre := { steps := 2 }) hA2 rfl ?_; intro _ hA3
    obtain ⟨eS, cS', hFS0, hFSv, hsS, hbS, hqS, hhS⟩ :=
      eval_findSpkByKeyFn (oracleSem := oracleSem) vs.hst.base.spkBundles k.val j.val (fuel := f') (Nat.le_trans hSpkLen hFuelM)
    have hsS' := Nat.le_trans hsS (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSpkLen) 10)
    have hhS' := Nat.le_trans hhS (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSpkLen) 12)
    refine evalOk_seq_call_pure_regs (args := [16, 2, 3]) hFSK rfl hA3 rfl hFS0 hFSv ?_; intro _ hA4
    cases hBFind : vs.hst.base.spkBundles.find? (fun p => p.1 == (k.val, j.val)) with
    | none =>
      have hA4' := hA4.rebind 19 (optToFVal (fun e : (Nat × Nat) × SpkBundleEntry => spkEntryToFVal e.1 e.2) none) (by rw [hA4.get 19 rfl, hBFind])
      refine evalOk_peel_regs (n := 2) (cPre := { steps := 2, heap := 4 }) hA4' rfl ?_; intro _ hA5
      refine eval_if_false_none hA5 rfl rfl fun eEnd hEnd0 => ?_
      refine ⟨vs.roTree, hEnd0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU, id,
        by simp only [fcost_add_q, hqP, hqS, Nat.zero_add]; exact Nat.zero_le _, fun {maxB} _ hInv _ => ?_⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hbP, hbS, Nat.zero_add, Nat.add_zero]
      exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add (Nat.add_le_add (show _ ≤ 4 from Nat.le_of_ble_eq_true rfl) hsP')
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
              (Nat.add_le_add (show _ ≤ 5 from Nat.le_of_ble_eq_true rfl) hsS')
              (show _ ≤ 8 from Nat.le_of_ble_eq_true rfl)) 2) 1) 2))
          (e1 := (4 + (10 * nv 0 + 10)) + (2 + (1 + (2 + ((5 + (14 * nv 0 + 10)) + 8)))))
          (e2 := (10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 255 * nv 0 + 920),
        Nat.zero_le _,
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add hhP' (Nat.add_le_add_left (Nat.add_le_add hhS' (show _ ≤ 12 from Nat.le_of_ble_eq_true rfl)) 4))
          (e1 := (12 * nv 0 + 12) + (4 + ((16 * nv 0 + 12) + 12)))
          (e2 := (10 * nv 0 + 6) * nv 1 + 140 * nv 2 + 270 * nv 0 + 25 * nv 3 + 1170)⟩
    | some bPair =>
      rcases bPair with ⟨bIdx, bEntry⟩
      have hbIdx : bIdx = (k.val, j.val) := beq_iff_eq.mp (by simpa using List.find?_some hBFind); subst hbIdx
      have hbMem : ((k.val, j.val), bEntry) ∈ vs.hst.base.spkBundles := List.mem_of_find?_eq_some hBFind
      have hA4' := hA4.rebind 19 (optToFVal (fun e => spkEntryToFVal e.1 e.2) (some ((k.val, j.val), bEntry))) (by rw [hA4.get 19 rfl, hBFind])
      refine evalOk_peel_regs (n := 2) (cPre := { steps := 2, heap := 4 }) hA4' rfl ?_; intro _ hA5
      refine evalOk_ifTrue_true_regs hA5 rfl rfl ?_
      dsimp only [haPostSpkStmt, seqList]
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hA5 rfl ?_; intro e6 hA6
      refine ShcrEvalBase.EvalOk.seq_step_pure
        (eval_haOpkBranch hFOK hFuelM vs hSt isOpk k j thirdVal hdr kEntry bEntry e6
          (mkReg hA6 0 rfl <| mkReg hA6 1 rfl <| mkReg hA6 2 rfl <| mkReg hA6 3 rfl <|
           mkReg hA6 4 rfl <| mkReg hA6 5 rfl <| mkReg hA6 7 rfl <| mkReg hA6 8 rfl <|
           mkReg hA6 10 rfl <| mkReg hA6 17 rfl <| mkReg hA6 18 rfl <| mkReg hA6 19 rfl .nil))
        fun _ e7 c7 h => ?_
      rcases h with ⟨hA7, h720, hq7, hs7, hb7, hh7⟩
      cases hOpkRes : acceptOpkLookup vs isOpk k.val j.val thirdVal with
      | none =>
        have hA7' := hA7.rebind 13 (.bool false) (by rw [hA7.get 13 rfl, hOpkRes]; rfl)
        refine eval_if_false_none hA7' rfl rfl fun eEnd hEnd0 => ?_
        refine ⟨vs.roTree, hEnd0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU, id,
          by simp only [fcost_add_q, hqP, hqS, hq7, Nat.zero_add]; exact Nat.zero_le _, fun {maxB} _ hInv _ => ?_⟩
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hbP, hbS, hb7, Nat.zero_add, Nat.add_zero]
        have hStMid : (5 + cS'.steps) + (2 + (1 + (1 + (c7.steps + 6)))) ≤ 32 * mOn + 56 :=
          nle_trans [mOn] (Nat.add_le_add (Nat.add_le_add_left hsS' 5)
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hs7 6) 1) 1) 2))
            (e1 := (5 + (14 * nv 0 + 10)) + (2 + (1 + (1 + ((18 * nv 0 + 30) + 6))))) (e2 := 32 * nv 0 + 56)
        exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
          nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
            (Nat.add_le_add (Nat.add_le_add (show _ ≤ 4 from Nat.le_of_ble_eq_true rfl) hsP')
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hStMid 2) 1) 2))
            (e1 := (4 + (10 * nv 0 + 10)) + (2 + (1 + (2 + (32 * nv 0 + 56)))))
            (e2 := (10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 255 * nv 0 + 920),
          Nat.zero_le _,
          nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
            (Nat.add_le_add hhP' (Nat.add_le_add_left (Nat.add_le_add hhS'
              (Nat.add_le_add_left (Nat.add_le_add_right hh7 8) 4)) 4))
            (e1 := (12 * nv 0 + 12) + (4 + ((16 * nv 0 + 12) + (4 + ((20 * nv 0 + 28) + 8)))))
            (e2 := (10 * nv 0 + 6) * nv 1 + 140 * nv 2 + 270 * nv 0 + 25 * nv 3 + 1170)⟩
      | some oEntry? =>
        obtain ⟨h720', hOpkT, hOpkF⟩ := h720 oEntry? hOpkRes
        have hA7' := hA7.rebind 13 (.bool true) (by rw [hA7.get 13 rfl, hOpkRes]; rfl)
        refine evalOk_ifTrue_true_regs hA7' rfl rfl ?_
        refine (eval_haPostOpk hO hC hAvl hInst hRev hHSK hFP hSP hFPa hMC hER hAF (f' := f') hFuel
          vs hSt hRU isOpk k j thirdVal sid hSidInfo hNotUsed kEntry hkMem bEntry hbMem oEntry? hOpkT hOpkF hdr e7
          (mkReg hA7' 0 rfl <| mkReg hA7' 1 rfl <| mkReg hA7' 2 rfl <| mkReg hA7' 3 rfl <|
           mkReg hA7' 4 rfl <| mkReg hA7' 5 rfl <| mkReg hA7' 7 rfl <| mkReg hA7' 8 rfl <|
           mkReg hA7' 10 rfl <| mkReg hA7' 18 rfl <| mkReg hA7' 19 rfl <| EnvAgrees.cons h720' .nil)).conseq rfl ?_
        intro res eEnd c8 h; rcases h with ⟨tFin, hEnd0, hStFin, hRUFin, hPFFin, hq8, hc8⟩
        refine ⟨tFin, hEnd0, hStFin, hRUFin, hPFFin,
          by simp only [fcost_add_q, hqP, hqS, hq7, Nat.zero_add]; exact hq8,
          fun {maxB} hSh hInv hHdr => ?_⟩
        obtain ⟨hInvFin, hs8, hb8, hh8⟩ := hc8 hSh hInv hHdr
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
          hbP, hbS, hb7, Nat.zero_add, Nat.add_zero]
        have hStMid : (5 + cS'.steps) + (2 + (1 + (1 + (c7.steps + (1 + c8.steps))))) ≤
            (10 * mOn + 6) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 242 * mOn + 880 :=
          nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
            (Nat.add_le_add (Nat.add_le_add_left hsS' 5)
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
                (Nat.add_le_add hs7 (Nat.add_le_add_left hs8 1)) 1) 1) 2))
            (e1 := (5 + (14 * nv 0 + 10)) + (2 + (1 + (1 + ((18 * nv 0 + 30) + (1 + ((10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 210 * nv 0 + 825)))))))
            (e2 := (10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 242 * nv 0 + 880)
        exact ⟨hInvFin,
          nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
            (Nat.add_le_add (Nat.add_le_add (show _ ≤ 4 from Nat.le_of_ble_eq_true rfl) hsP')
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hStMid 2) 1) 2))
            (e1 := (4 + (10 * nv 0 + 10)) + (2 + (1 + (2 + ((10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 242 * nv 0 + 880)))))
            (e2 := (10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 255 * nv 0 + 920),
          hb8,
          nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
            (Nat.add_le_add hhP' (Nat.add_le_add_left (Nat.add_le_add hhS'
              (Nat.add_le_add_left (Nat.add_le_add hh7 hh8) 4)) 4))
            (e1 := (12 * nv 0 + 12) + (4 + ((16 * nv 0 + 12) + (4 + ((20 * nv 0 + 28) + ((10 * nv 0 + 6) * nv 1 + 140 * nv 2 + 220 * nv 0 + 25 * nv 3 + 1085))))))
            (e2 := (10 * nv 0 + 6) * nv 1 + 140 * nv 2 + 270 * nv 0 + 25 * nv 3 + 1170)⟩

private theorem fcost_add_assoc (a b c : FCost) : a + b + c = a + (b + c) := by
  cases a; cases b; cases c
  change FCost.mk (_ + _ + _) (_ + _ + _) (_ + _ + _) (_ + _ + _) =
    FCost.mk (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _))
  simp only [Nat.add_assoc]

private theorem eval_acceptHdrCheck {S : Setup} {p : FProg} {fuel : Nat}
    (vs : ShcrVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr)
    {comp : OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S)}
    {post : (KeyIndResponse × KeyIndShCrState S) → FEnv → FCost → Prop}
    (hRest : ∀ e1 c1,
      EnvAgrees e1 [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
        (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (6, .bytes hdr.ikAPk), (7, .bytes hdr.ekAPk),
        (8, .nat hdr.spkId.toNat), (10, .nat hdr.pqspkId.toNat),
        (13, .bool (acceptHdrOk isOpk j.val thirdVal hdr))] →
      c1.q = 0 → c1.steps ≤ 45 → c1.bulk = 0 → c1.heap ≤ 45 →
      EvalOk oracleSem p fuel (.ifTrue 13 haPostHdrStmt (mkRespNone 0 0 22 23)) e1 comp
        (fun a e c => post a e (c1 + c))) :
    EvalOk oracleSem p fuel handleAcceptFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .bool isOpk, .nat k.val, .nat j.val, .nat thirdVal, handshakeHdrToFVal hdr])
      comp post := by
  let c1b := (hdr.spkId == UInt32.ofNat j.val)
  let c2b := (c1b && hdr.pqspkId == UInt32.ofNat j.val)
  let c3b := (c2b && hdr.ikAPk.length == 32)
  let c4b := (c3b && hdr.ekAPk.length == 32)
  have hS4 : ∀ (ed : FEnv) (cd : FCost),
      EnvAgrees ed [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
        (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (6, .bytes hdr.ikAPk), (7, .bytes hdr.ekAPk),
        (8, .nat hdr.spkId.toNat), (9, optToFVal (fun x => .nat x.toNat) hdr.opkId?),
        (10, .nat hdr.pqspkId.toNat), (11, .nat (2 ^ 32)), (13, .bool c4b)] →
      cd.q = 0 → cd.steps ≤ 33 → cd.bulk = 0 → cd.heap ≤ 31 →
      EvalOk oracleSem p fuel (seqList [
        .ifTrue 13 (.ifTrue 1 (seqList [.getTag 14 9, .constNat 15 1, .natOp 13 .eq 14 15,
            .ifTrue 13 (seqList [.getPay 14 9, .natOp 15 .mod 4 11, .natOp 13 .eq 14 15]) .skip])
          (seqList [.getTag 14 9, .constNat 15 0, .natOp 13 .eq 14 15])) .skip,
        .ifTrue 13 haPostHdrStmt (mkRespNone 0 0 22 23)]) ed comp (fun a e c => post a e (cd + c)) := by
    intro ed cd hAd hqd hsd hbd hhd
    dsimp only [seqList]
    have hPack : ∀ (ee : FEnv) (ce : FCost),
        EnvAgrees ee [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
          (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (6, .bytes hdr.ikAPk), (7, .bytes hdr.ekAPk),
          (8, .nat hdr.spkId.toNat), (10, .nat hdr.pqspkId.toNat),
          (13, .bool (acceptHdrOk isOpk j.val thirdVal hdr))] →
        ce.q = 0 → ce.steps ≤ 12 → ce.bulk = 0 → ce.heap ≤ 14 →
        EvalOk oracleSem p fuel (.ifTrue 13 haPostHdrStmt (mkRespNone 0 0 22 23)) ee comp
          (fun a e c => post a e (cd + (ce + c))) := fun ee ce hAe hqe hse hbe hhe =>
      (hRest ee (cd + ce) hAe (by simp only [fcost_add_q, hqd, hqe])
        (nle_trans [] (Nat.add_le_add hsd hse) (e1 := 33 + 12) (e2 := 45))
        (by simp only [fcost_add_bulk, hbd, hbe])
        (nle_trans [] (Nat.add_le_add hhd hhe) (e1 := 31 + 14) (e2 := 45))).conseq rfl
        fun _ _ _ h => by simpa only [fcost_add_assoc] using h
    cases hC4 : c4b with
    | false =>
      have hAd' := hAd.rebind 13 (.bool false) (by rw [hAd.get 13 rfl, hC4])
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hAd' rfl ?_; intro ee hAe
      exact hPack ee _ (mkReg hAe 0 rfl <| mkReg hAe 1 rfl <| mkReg hAe 2 rfl <| mkReg hAe 3 rfl <|
        mkReg hAe 4 rfl <| mkReg hAe 5 rfl <| mkReg hAe 6 rfl <| mkReg hAe 7 rfl <|
        mkReg hAe 8 rfl <| mkReg hAe 10 rfl <|
        EnvAgrees.cons (by rw [hAe.get 13 rfl]; simp only [acceptHdrOk]; change FVal.bool false = FVal.bool (c4b && _); rw [hC4]; rfl) .nil)
        rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
    | true =>
      have hAd' := hAd.rebind 13 (.bool true) (by rw [hAd.get 13 rfl, hC4])
      have hAccEq : acceptHdrOk isOpk j.val thirdVal hdr =
          (if isOpk then hdr.opkId? == some (UInt32.ofNat thirdVal) else hdr.opkId? == none) := by
        dsimp only [acceptHdrOk]; change (c4b && _) = _; rw [hC4]; rfl
      cases isOpk <;> cases hOpk : hdr.opkId? with
      | none =>
        have hAd'' := hAd'.rebind 9 (.tagged 0 .unit) (by rw [hAd'.get 9 rfl, hOpk]; rfl)
        refine evalOk_peel_regs (n := 1) hAd'' rfl ?_; intro ee hAe
        exact hPack ee _ (mkReg hAe 0 rfl <| mkReg hAe 1 rfl <| mkReg hAe 2 rfl <| mkReg hAe 3 rfl <|
          mkReg hAe 4 rfl <| mkReg hAe 5 rfl <| mkReg hAe 6 rfl <| mkReg hAe 7 rfl <|
          mkReg hAe 8 rfl <| mkReg hAe 10 rfl <|
          EnvAgrees.cons (by rw [hAe.get 13 rfl, hAccEq, hOpk]; rfl) .nil)
          rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
      | some v =>
        have hAd'' := hAd'.rebind 9 (.tagged 1 (.nat v.toNat)) (by rw [hAd'.get 9 rfl, hOpk]; rfl)
        refine evalOk_peel_regs (n := 1) hAd'' rfl ?_; intro ee hAe
        exact hPack ee _ (mkReg hAe 0 rfl <| mkReg hAe 1 rfl <| mkReg hAe 2 rfl <| mkReg hAe 3 rfl <|
          mkReg hAe 4 rfl <| mkReg hAe 5 rfl <| mkReg hAe 6 rfl <| mkReg hAe 7 rfl <|
          mkReg hAe 8 rfl <| mkReg hAe 10 rfl <|
          EnvAgrees.cons (by rw [hAe.get 13 rfl, hAccEq, hOpk]; rfl) .nil)
          rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
  have hS3 : ∀ (ec : FEnv) (cc : FCost),
      EnvAgrees ec [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
        (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (6, .bytes hdr.ikAPk), (7, .bytes hdr.ekAPk),
        (8, .nat hdr.spkId.toNat), (9, optToFVal (fun x => .nat x.toNat) hdr.opkId?),
        (10, .nat hdr.pqspkId.toNat), (11, .nat (2 ^ 32)), (13, .bool c3b)] →
      cc.q = 0 → cc.steps ≤ 27 → cc.bulk = 0 → cc.heap ≤ 23 →
      EvalOk oracleSem p fuel (seqList [
        .ifTrue 13 (seqList [.bytesLen 14 7, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
        .ifTrue 13 (.ifTrue 1 (seqList [.getTag 14 9, .constNat 15 1, .natOp 13 .eq 14 15,
            .ifTrue 13 (seqList [.getPay 14 9, .natOp 15 .mod 4 11, .natOp 13 .eq 14 15]) .skip])
          (seqList [.getTag 14 9, .constNat 15 0, .natOp 13 .eq 14 15])) .skip,
        .ifTrue 13 haPostHdrStmt (mkRespNone 0 0 22 23)]) ec comp (fun a e c => post a e (cc + c)) := by
    intro ec cc hAc hqc hsc hbc hhc
    dsimp only [seqList]
    cases hC3 : c3b with
    | false =>
      have hAc' := hAc.rebind 13 (.bool false) (by rw [hAc.get 13 rfl, hC3])
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hAc' rfl ?_; intro ed hAd
      refine (hS4 ed (cc + { steps := 1 })
        (mkReg hAd 0 rfl <| mkReg hAd 1 rfl <| mkReg hAd 2 rfl <| mkReg hAd 3 rfl <| mkReg hAd 4 rfl <|
         mkReg hAd 5 rfl <| mkReg hAd 6 rfl <| mkReg hAd 7 rfl <| mkReg hAd 8 rfl <| mkReg hAd 9 rfl <|
         mkReg hAd 10 rfl <| mkReg hAd 11 rfl <|
         EnvAgrees.cons (by rw [hAd.get 13 rfl]; dsimp only [c4b]; rw [hC3]; rfl) .nil)
        (by simp only [fcost_add_q, hqc]) (nle_trans [] (Nat.add_le_add_right hsc 1) (e1 := 27 + 1) (e2 := 33))
        (by simp only [fcost_add_bulk, hbc]) (nle_trans [] hhc (e1 := 23) (e2 := 31))).conseq rfl
        fun _ _ _ h => by simpa only [fcost_add_assoc] using h
    | true =>
      have hAc' := hAc.rebind 13 (.bool true) (by rw [hAc.get 13 rfl, hC3])
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 4, heap := 6 }) hAc' rfl ?_; intro ed hAd
      refine (hS4 ed (cc + { steps := 4, heap := 6 })
        (mkReg hAd 0 rfl <| mkReg hAd 1 rfl <| mkReg hAd 2 rfl <| mkReg hAd 3 rfl <| mkReg hAd 4 rfl <|
         mkReg hAd 5 rfl <| mkReg hAd 6 rfl <| mkReg hAd 7 rfl <| mkReg hAd 8 rfl <| mkReg hAd 9 rfl <|
         mkReg hAd 10 rfl <| mkReg hAd 11 rfl <|
         EnvAgrees.cons (by rw [hAd.get 13 rfl]; dsimp only [c4b]; rw [hC3, Bool.true_and, nat_beq_eq_decide]; rfl) .nil)
        (by simp only [fcost_add_q, hqc]) (nle_trans [] (Nat.add_le_add_right hsc 4) (e1 := 27 + 4) (e2 := 33))
        (by simp only [fcost_add_bulk, hbc]) (nle_trans [] (Nat.add_le_add_right hhc 6) (e1 := 23 + 6) (e2 := 31))).conseq rfl
        fun _ _ _ h => by simpa only [fcost_add_assoc] using h
  have hS2 : ∀ (eb : FEnv) (cb : FCost),
      EnvAgrees eb [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
        (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (6, .bytes hdr.ikAPk), (7, .bytes hdr.ekAPk),
        (8, .nat hdr.spkId.toNat), (9, optToFVal (fun x => .nat x.toNat) hdr.opkId?),
        (10, .nat hdr.pqspkId.toNat), (11, .nat (2 ^ 32)), (13, .bool c2b)] →
      cb.q = 0 → cb.steps ≤ 21 → cb.bulk = 0 → cb.heap ≤ 15 →
      EvalOk oracleSem p fuel (seqList [
        .ifTrue 13 (seqList [.bytesLen 14 6, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
        .ifTrue 13 (seqList [.bytesLen 14 7, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
        .ifTrue 13 (.ifTrue 1 (seqList [.getTag 14 9, .constNat 15 1, .natOp 13 .eq 14 15,
            .ifTrue 13 (seqList [.getPay 14 9, .natOp 15 .mod 4 11, .natOp 13 .eq 14 15]) .skip])
          (seqList [.getTag 14 9, .constNat 15 0, .natOp 13 .eq 14 15])) .skip,
        .ifTrue 13 haPostHdrStmt (mkRespNone 0 0 22 23)]) eb comp (fun a e c => post a e (cb + c)) := by
    intro eb cb hAb hqb hsb hbb hhb
    dsimp only [seqList]
    cases hC2 : c2b with
    | false =>
      have hAb' := hAb.rebind 13 (.bool false) (by rw [hAb.get 13 rfl, hC2])
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hAb' rfl ?_; intro ec hAc
      refine (hS3 ec (cb + { steps := 1 })
        (mkReg hAc 0 rfl <| mkReg hAc 1 rfl <| mkReg hAc 2 rfl <| mkReg hAc 3 rfl <| mkReg hAc 4 rfl <|
         mkReg hAc 5 rfl <| mkReg hAc 6 rfl <| mkReg hAc 7 rfl <| mkReg hAc 8 rfl <| mkReg hAc 9 rfl <|
         mkReg hAc 10 rfl <| mkReg hAc 11 rfl <|
         EnvAgrees.cons (by rw [hAc.get 13 rfl]; dsimp only [c3b]; rw [hC2]; rfl) .nil)
        (by simp only [fcost_add_q, hqb]) (nle_trans [] (Nat.add_le_add_right hsb 1) (e1 := 21 + 1) (e2 := 27))
        (by simp only [fcost_add_bulk, hbb]) (nle_trans [] hhb (e1 := 15) (e2 := 23))).conseq rfl
        fun _ _ _ h => by simpa only [fcost_add_assoc] using h
    | true =>
      have hAb' := hAb.rebind 13 (.bool true) (by rw [hAb.get 13 rfl, hC2])
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 4, heap := 6 }) hAb' rfl ?_; intro ec hAc
      refine (hS3 ec (cb + { steps := 4, heap := 6 })
        (mkReg hAc 0 rfl <| mkReg hAc 1 rfl <| mkReg hAc 2 rfl <| mkReg hAc 3 rfl <| mkReg hAc 4 rfl <|
         mkReg hAc 5 rfl <| mkReg hAc 6 rfl <| mkReg hAc 7 rfl <| mkReg hAc 8 rfl <| mkReg hAc 9 rfl <|
         mkReg hAc 10 rfl <| mkReg hAc 11 rfl <|
         EnvAgrees.cons (by rw [hAc.get 13 rfl]; dsimp only [c3b]; rw [hC2, Bool.true_and, nat_beq_eq_decide]; rfl) .nil)
        (by simp only [fcost_add_q, hqb]) (nle_trans [] (Nat.add_le_add_right hsb 4) (e1 := 21 + 4) (e2 := 27))
        (by simp only [fcost_add_bulk, hbb]) (nle_trans [] (Nat.add_le_add_right hhb 6) (e1 := 15 + 6) (e2 := 23))).conseq rfl
        fun _ _ _ h => by simpa only [fcost_add_assoc] using h
  dsimp only [handleAcceptFn, seqList]
  refine evalOk_peel_regs (n := 12) (cPre := { steps := 12, heap := 6 }) (envAgrees_mkCalleeEnv _) rfl ?_; intro ea hAa
  cases hC1 : c1b with
  | false =>
    have hAa' := hAa.rebind 13 (.bool false) (by rw [hAa.get 13 rfl]; dsimp only [c1b] at hC1; rw [← hC1]; exact congrArg FVal.bool (uint32_beq_ofNat_iff hdr.spkId j.val).symm)
    refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hAa' rfl ?_; intro eb hAb
    refine (hS2 eb ({ steps := 12, heap := 6 } + { steps := 1 })
      (mkReg hAb 0 rfl <| mkReg hAb 1 rfl <| mkReg hAb 2 rfl <| mkReg hAb 3 rfl <| mkReg hAb 4 rfl <|
       mkReg hAb 5 rfl <| mkReg hAb 6 rfl <| mkReg hAb 7 rfl <| mkReg hAb 8 rfl <| mkReg hAb 9 rfl <|
       mkReg hAb 10 rfl <| mkReg hAb 11 rfl <|
       EnvAgrees.cons (by rw [hAb.get 13 rfl]; dsimp only [c2b]; rw [hC1]; rfl) .nil)
      rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)).conseq rfl
      fun _ _ _ h => by simpa only [fcost_add_assoc] using h
  | true =>
    have hAa' := hAa.rebind 13 (.bool true) (by rw [hAa.get 13 rfl]; dsimp only [c1b] at hC1; rw [← hC1]; exact congrArg FVal.bool (uint32_beq_ofNat_iff hdr.spkId j.val).symm)
    refine evalOk_peel_regs (n := 1) (cPre := { steps := 2, heap := 2 }) hAa' rfl ?_; intro eb hAb
    refine (hS2 eb ({ steps := 12, heap := 6 } + { steps := 2, heap := 2 })
      (mkReg hAb 0 rfl <| mkReg hAb 1 rfl <| mkReg hAb 2 rfl <| mkReg hAb 3 rfl <| mkReg hAb 4 rfl <|
       mkReg hAb 5 rfl <| mkReg hAb 6 rfl <| mkReg hAb 7 rfl <| mkReg hAb 8 rfl <| mkReg hAb 9 rfl <|
       mkReg hAb 10 rfl <| mkReg hAb 11 rfl <|
       EnvAgrees.cons (by rw [hAb.get 13 rfl]; dsimp only [c2b]; rw [hC1, Bool.true_and, uint32_beq_ofNat_iff]; rfl) .nil)
      rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)).conseq rfl
      fun _ _ _ h => by simpa only [fcost_add_assoc] using h

theorem eval_handleAcceptFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p)
    (hRev : p[idRevList]? = some revListFn) (hFPB : p[idFindPrinById]? = some findPrinByIdFn)
    (hFSK : p[idFindSpkByKey]? = some findSpkByKeyFn) (hFOK : p[idFindOpkByKey]? = some findOpkByKeyFn)
    (hHT : p[idHasTriple]? = some hasTripleFn) (hHSK : p[idHasSeenKyber]? = some hasSeenKyberFn)
    (hHas : p[idHasBytes]? = some hasBytesFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hAR : p[idIsAdvReg]? = some isAdvRegFn) (hSP : p[idSessionPartner]? = some sessionPartnerFn)
    (hFPa : p[idFindPartner]? = some findPartnerFn) (hMC : p[idMapConsumeOpk]? = some mapConsumeOpkFn)
    (hER : p[idEvalRo]? = some evalRoFn) (hAF : p[idAcceptFinish]? = some acceptFinishFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 9 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (hRU : RespUsedInv vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
                (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hdr : HandshakeHdr) :
    EvalOk oracleSem p fuel handleAcceptFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .bool isOpk, .nat k.val, .nat j.val, .nat thirdVal, handshakeHdrToFVal hdr])
      (handleAcceptSpec emitPrim vs isOpk k j thirdVal sid hdr)
      (fun res e' c => ∃ t' : AvlTree,
        let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧ RespUsedInv vs' ∧ (PausedFresh vs → PausedFresh vs') ∧
        c.q ≤ 12 * mOn + 7 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ (12 * mOn + 7) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1100 ∧
          c.bulk ≤ (12 * mOn + 7) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 12 * mOn + 20) * maxB + 520 ∧
          c.heap ≤ (12 * mOn + 7) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 25 * maxB + 1350)) := by
  change EvalOk _ _ _ _ _ _ (HaPost emitPrim cS cB cH mOn mOff vs hdr 12 7 310 1100 12 520 330 1350)
  refine eval_acceptHdrCheck vs isOpk k j thirdVal hdr fun e1 c1 hA1 hq1 hs1 hb1 hh1 => ?_
  dsimp only [handleAcceptSpec]
  cases hHdrOk : acceptHdrOk isOpk j.val thirdVal hdr with
  | false =>
    simp only [Bool.not_false, ite_true]
    have hA1' := hA1.rebind 13 (.bool false) (by rw [hA1.get 13 rfl, hHdrOk])
    refine eval_if_false_none hA1' rfl rfl fun eEnd hEnd0 => ?_
    refine ⟨vs.roTree, hEnd0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU, id,
      by simp only [fcost_add_q, hq1]; exact Nat.zero_le _, fun {maxB} _ hInv _ => ?_⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hb1, Nat.add_zero]
    exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
      Nat.le_add_left_of_le (nle_trans [] (Nat.add_le_add_right hs1 6) (e1 := 45 + 6) (e2 := 1100)),
      Nat.zero_le _,
      Nat.le_add_left_of_le (nle_trans [] (Nat.add_le_add_right hh1 8) (e1 := 45 + 8) (e2 := 1350))⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hA1' := hA1.rebind 13 (.bool true) (by rw [hA1.get 13 rfl, hHdrOk])
    refine evalOk_ifTrue_true_regs hA1' rfl rfl ?_
    let usedList := if isOpk then vs.hst.base.usedRecvOPK else vs.hst.base.usedRecvNoOPK
    have hUsedLen : usedList.length ≤ mOn := by dsimp only [usedList]; cases isOpk; exact hSt.usedNoLen; exact hSt.usedOpkLen
    have hAfterUsed : ∀ e2,
        EnvAgrees e2 [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
          (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (6, .bytes hdr.ikAPk), (7, .bytes hdr.ekAPk),
          (8, .nat hdr.spkId.toNat), (10, .nat hdr.pqspkId.toNat),
          (14, .list (usedList.map tripleToFVal))] →
        EvalOk oracleSem p fuel (seqList [.call 15 idHasTriple [14, 2, 3, 4], .boolNot 13 15,
            .ifTrue 13 haPostUsedStmt (mkRespNone 0 0 22 23)]) e2
          (if usedList.contains (k.val, j.val, thirdVal) then pure (.noneResp, vs.hst)
            else acceptKoskSenderSpec emitPrim vs hdr.ikAPk >>= fun koskOk =>
              if !koskOk then pure (.noneResp, vs.hst)
              else haPostKoskComp emitPrim vs isOpk k j thirdVal sid hdr)
          (fun res e' c => HaPost emitPrim cS cB cH mOn mOff vs hdr 12 7 310 1100 12 520 330 1350
            res e' (c1 + ({ steps := 1 } + ({ steps := 2 } + c)))) := by
      intro e2 hA2
      rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hFuel'⟩
      have hFuelM : mOn ≤ f' := le_of_add2_le hFuel'
      obtain ⟨eT, cT, hHT0, hHTv, hsT, hbT, hqT, hhT⟩ :=
        eval_hasTripleFn (oracleSem := oracleSem) usedList k.val j.val thirdVal (fuel := f') (Nat.le_trans hUsedLen hFuelM)
      have hsT' := Nat.le_trans hsT (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hUsedLen) 10)
      have hhT' := Nat.le_trans hhT (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hUsedLen) 12)
      dsimp only [seqList]
      refine evalOk_seq_call_pure_regs (args := [14, 2, 3, 4]) hHT rfl hA2 rfl hHT0 hHTv ?_; intro _ hA3
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 1, heap := 2 }) hA3 rfl ?_; intro _ hA4
      have hA4' := hA4.rebind 13 (.bool (!usedList.contains (k.val, j.val, thirdVal)))
        (by rw [hA4.get 13 rfl, List.contains_eq_mem])
      cases hUsed : usedList.contains (k.val, j.val, thirdVal) with
      | true =>
        simp only [ite_true]
        have hA4t := hA4'.rebind 13 (.bool false) (by rw [hA4'.get 13 rfl, hUsed]; rfl)
        refine eval_if_false_none hA4t rfl rfl fun eEnd hEnd0 => ?_
        refine ⟨vs.roTree, hEnd0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU, id,
          by simp only [fcost_add_q, hq1, hqT, Nat.zero_add]; exact Nat.zero_le _, fun {maxB} _ hInv _ => ?_⟩
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
          hb1, hbT, Nat.zero_add, Nat.add_zero]
        exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
          nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
            (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
              (Nat.add_le_add (show _ ≤ 6 from Nat.le_of_ble_eq_true rfl) hsT')
              (show _ ≤ 7 from Nat.le_of_ble_eq_true rfl)) 2) 1))
            (e1 := 45 + (1 + (2 + ((6 + (18 * nv 0 + 10)) + 7))))
            (e2 := (12 * nv 0 + 7) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1100),
          Nat.zero_le _,
          nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
            (Nat.add_le_add hh1 (Nat.add_le_add hhT' (show _ ≤ 10 from Nat.le_of_ble_eq_true rfl)))
            (e1 := 45 + ((20 * nv 0 + 12) + 10))
            (e2 := (12 * nv 0 + 7) * nv 1 + 140 * nv 2 + 330 * nv 0 + 25 * nv 3 + 1350)⟩
      | false =>
        have hNotUsed : (k.val, j.val, thirdVal) ∉ if isOpk then vs.hst.base.usedRecvOPK else vs.hst.base.usedRecvNoOPK := by
          have hUsed' : (if isOpk then vs.hst.base.usedRecvOPK else vs.hst.base.usedRecvNoOPK).contains (k.val, j.val, thirdVal) = false := hUsed
          rw [List.contains_eq_mem, decide_eq_false_iff_not] at hUsed'; exact hUsed'
        simp only [Bool.false_eq_true, ite_false]
        have hA4f := hA4'.rebind 13 (.bool true) (by rw [hA4'.get 13 rfl, hUsed]; rfl)
        refine evalOk_ifTrue_true_regs hA4f rfl rfl ?_
        dsimp only [haPostUsedStmt, acceptKoskSenderSpec, seqList]
        refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hA4f rfl ?_; intro _ hA5
        have hPLen := hSt.prinLen; have hAdvLen := hSt.advLen
        have hFuelP : vs.hst.base.principals.length + 2 ≤ f' :=
          Nat.le_trans (Nat.add_le_add_right hPLen 2)
            (Nat.le_trans (Nat.add_le_add (Nat.le_add_right mOn _) (Nat.le_of_ble_eq_true rfl)) hFuel')
        refine EvalOk.conseq ?_ (by simp only [bind_assoc]; rfl) fun _ _ _ h => h
        refine evalOk_seq_call_regs (args := [14, 6]) hFP rfl hA5 rfl
          (eval_findHonestPrinFn hO hC hInst vs.hst.base.principals hdr.ikAPk (fuel := f') hFuelP)
          (retOf := fun peer? => optToFVal (fun x => prinEntryToFVal x.1 x.2) peer?)
          (fun _ _ _ h => h.1) fun peer? e6 c6 h e6' hA6 => ?_
        rcases h with ⟨_, _, hq6, hc6⟩
        have hAfterTag : ∀ e7,
            EnvAgrees e7 [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
              (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (6, .bytes hdr.ikAPk), (7, .bytes hdr.ekAPk),
              (8, .nat hdr.spkId.toNat), (10, .nat hdr.pqspkId.toNat), (13, .bool peer?.isSome),
              (14, .list (vs.hst.base.principals.map fun e => prinEntryToFVal e.1 e.2)), (17, .nat 1)] →
            EvalOk oracleSem p (f' + 1)
              (.seq (.ifTrue 13 .skip (seqList [.getField 16 0 10, .call 13 idIsAdvReg [16, 6]]))
                (.ifTrue 13 haPostKoskStmt (mkRespNone 0 0 22 23))) e7
              ((if peer?.isSome then pure true else isAdvRegSpec emitPrim vs.hst.base.advKeys hdr.ikAPk) >>=
                fun koskOk => if !koskOk then pure (.noneResp, vs.hst)
                  else haPostKoskComp emitPrim vs isOpk k j thirdVal sid hdr)
              (fun res e' c => HaPost emitPrim cS cB cH mOn mOff vs hdr 12 7 310 1100 12 520 330 1350
                res e' (c1 + ({ steps := 1 } + ({ steps := 2 } + (({ steps := [14, 2, 3, 4].length + 2 } + cT) +
                  ({ steps := 1, heap := 2 } + ({ steps := 1 } + ({ steps := 1 } +
                    (({ steps := [14, 6].length + 2 } + c6) + ({ steps := 3, heap := 6 } + c)))))))))) := by
          intro e7 hA7
          have hAdvStep : EvalOk oracleSem p (f' + 1)
              (.ifTrue 13 .skip (seqList [.getField 16 0 10, .call 13 idIsAdvReg [16, 6]])) e7
              (if peer?.isSome then pure true else isAdvRegSpec emitPrim vs.hst.base.advKeys hdr.ikAPk)
              (fun koskOk e8 c8 =>
                EnvAgrees e8 [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val),
                  (4, .nat thirdVal), (5, handshakeHdrToFVal hdr), (7, .bytes hdr.ekAPk), (8, .nat hdr.spkId.toNat),
                  (10, .nat hdr.pqspkId.toNat), (13, .bool koskOk),
                  (14, .list (vs.hst.base.principals.map fun e => prinEntryToFVal e.1 e.2)), (17, .nat 1)] ∧
                c8.q ≤ 1 ∧
                (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
                  c8.steps ≤ primUnitStep cS maxB + 10 * mOn + 32 ∧
                  c8.bulk ≤ primUnitBulk cB maxB + mOn * maxB ∧
                  c8.heap ≤ primUnitHeap cH maxB + 12 * mOn + 30)) := by
            cases hPeer : peer?.isSome with
            | true =>
              simp only [ite_true]
              have hA7t := hA7.rebind 13 (.bool true) (by rw [hA7.get 13 rfl, hPeer])
              refine evalOk_ifTrue_true_regs hA7t rfl rfl ?_
              refine evalOk_block_regs (c := {}) hA7t rfl rfl ?_; intro _ hA8
              exact ⟨mkReg hA8 0 rfl <| mkReg hA8 1 rfl <| mkReg hA8 2 rfl <| mkReg hA8 3 rfl <|
                mkReg hA8 4 rfl <| mkReg hA8 5 rfl <| mkReg hA8 7 rfl <| mkReg hA8 8 rfl <|
                mkReg hA8 10 rfl <| mkReg hA8 13 rfl <| mkReg hA8 14 rfl <| mkReg hA8 17 rfl .nil,
                Nat.le_of_ble_eq_true rfl, fun _ _ _ =>
                  ⟨Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl), Nat.zero_le _, Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl)⟩⟩
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hA7f := hA7.rebind 13 (.bool false) (by rw [hA7.get 13 rfl, hPeer])
              refine evalOk_ifTrue_false_regs hA7f rfl rfl ?_
              dsimp only [seqList]
              refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hA7f rfl ?_; intro _ hAa
              have hFuelA : vs.hst.base.advKeys.length + 1 ≤ f' :=
                Nat.le_trans (Nat.add_le_add_right hAdvLen 1)
                  (Nat.le_trans (Nat.add_le_add (Nat.le_add_right mOn _) (Nat.le_of_ble_eq_true rfl)) hFuel')
              refine evalOk_call_regs (args := [16, 6]) hAR rfl hAa rfl ?_
              refine (eval_isAdvRegFn hO hC hInst hHas vs.hst.base.advKeys hdr.ikAPk (fuel := f') hFuelA).conseq rfl
                fun b e0 c0 h => ?_
              rcases h with ⟨h0', hq0, hc0⟩
              have hA8 := hAa.update 13 (e0 0)
              refine ⟨mkReg hA8 0 rfl <| mkReg hA8 1 rfl <| mkReg hA8 2 rfl <| mkReg hA8 3 rfl <|
                  mkReg hA8 4 rfl <| mkReg hA8 5 rfl <| mkReg hA8 7 rfl <| mkReg hA8 8 rfl <|
                  mkReg hA8 10 rfl <| EnvAgrees.cons (by rw [hA8.get 13 rfl, h0']) <|
                  mkReg hA8 14 rfl <| mkReg hA8 17 rfl .nil,
                by simp only [fcost_add_q, Nat.zero_add]; exact hq0, fun {maxB} hSh hInv hHdr => ?_⟩
              obtain ⟨hs0, hb0, hh0⟩ := hc0 hSh hInv.maxBGe hHdr.1
              have hs0' := Nat.le_trans hs0 (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hAdvLen) _) 20)
              have hb0' := Nat.le_trans hb0 (Nat.add_le_add_left (Nat.mul_le_mul_right maxB hAdvLen) _)
              have hh0' := Nat.le_trans hh0 (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hAdvLen) _) 20)
              simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
              exact ⟨nle_trans [primUnitStep cS maxB, mOn]
                  (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 4 from Nat.le_of_ble_eq_true rfl) hs0') 1) 1)
                  (e1 := 1 + (1 + (4 + (nv 0 + 10 * nv 1 + 20)))) (e2 := nv 0 + 10 * nv 1 + 32),
                hb0',
                nle_trans [primUnitHeap cH maxB, mOn] hh0' (e1 := nv 0 + 12 * nv 1 + 20) (e2 := nv 0 + 12 * nv 1 + 30)⟩
          refine ShcrEvalBase.EvalOk.seq_step hAdvStep fun koskOk e8 c8 h => ?_
          rcases h with ⟨hA8, hq8, hc8⟩
          cases koskOk with
          | false =>
            simp only [Bool.not_false, ite_true]
            refine eval_if_false_none hA8 rfl rfl fun eEnd hEnd0 => ?_
            refine ⟨vs.roTree, hEnd0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU, id, ?_, fun {maxB} hSh hInv hHdr => ?_⟩
            · simp only [fcost_add_q, hq1, hqT, Nat.zero_add, Nat.add_zero]
              exact nle_trans [mOn] (Nat.add_le_add (Nat.le_trans hq6 (Nat.mul_le_mul_left 2 hPLen)) hq8)
                (e1 := 2 * nv 0 + 1) (e2 := 12 * nv 0 + 7)
            · obtain ⟨hs6, hb6, hh6⟩ := hc6 hSh hInv.maxBGe hHdr.1 (fun x hx => (hInv.prinBytes x hx).2)
              obtain ⟨hs8, hb8, hh8⟩ := hc8 hSh hInv hHdr
              have hs6' := Nat.le_trans hs6 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hPLen) 12)
              have hb6' := Nat.le_trans hb6 (Nat.mul_le_mul_right _ hPLen)
              have hh6' := Nat.le_trans hh6 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hPLen) 12)
              simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
                hb1, hbT, Nat.zero_add, Nat.add_zero]
              have hStTail : (4 + c6.steps) + (3 + (c8.steps + 6)) ≤
                  (2 * mOn + 1) * primUnitStep cS maxB + 30 * mOn + 60 :=
                nle_trans [mOn, primUnitStep cS maxB]
                  (Nat.add_le_add (Nat.add_le_add_left hs6' 4) (Nat.add_le_add_left (Nat.add_le_add_right hs8 6) 3))
                  (e1 := (4 + (nv 0 * (2 * nv 1 + 20) + 12)) + (3 + ((nv 1 + 10 * nv 0 + 32) + 6)))
                  (e2 := (2 * nv 0 + 1) * nv 1 + 30 * nv 0 + 60)
              exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
                nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
                  (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
                    (Nat.add_le_add (show _ ≤ 6 from Nat.le_of_ble_eq_true rfl) hsT')
                    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hStTail 1) 1) 1)) 2) 1))
                  (e1 := 45 + (1 + (2 + ((6 + (18 * nv 0 + 10)) + (1 + (1 + (1 + ((2 * nv 0 + 1) * nv 1 + 30 * nv 0 + 60))))))))
                  (e2 := (12 * nv 0 + 7) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1100),
                nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] (Nat.add_le_add hb6' hb8)
                  (e1 := nv 0 * (2 * nv 1 + nv 3) + (nv 1 + nv 0 * nv 3))
                  (e2 := (12 * nv 0 + 7) * nv 1 + (4 * nv 2 + 12 * nv 0 + 20) * nv 3 + 520),
                nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
                  (Nat.add_le_add hh1 (Nat.add_le_add hhT' (Nat.add_le_add_left
                    (Nat.add_le_add hh6' (Nat.add_le_add_left (Nat.add_le_add_right hh8 8) 6)) 2)))
                  (e1 := 45 + ((20 * nv 0 + 12) + (2 + ((nv 0 * (2 * nv 1 + 20) + 12) + (6 + ((nv 1 + 12 * nv 0 + 30) + 8))))))
                  (e2 := (12 * nv 0 + 7) * nv 1 + 140 * nv 2 + 330 * nv 0 + 25 * nv 3 + 1350)⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            refine evalOk_ifTrue_true_regs hA8 rfl rfl ?_
            refine (eval_haPostKosk hO hC hAvl hInst hRev hFPB hFSK hFOK hHSK hFP hSP hFPa hMC hER hAF
              (f' := f') hFuel' vs hSt hRU isOpk k j thirdVal sid hSidInfo hNotUsed hdr e8
              (mkReg hA8 0 rfl <| mkReg hA8 1 rfl <| mkReg hA8 2 rfl <| mkReg hA8 3 rfl <|
               mkReg hA8 4 rfl <| mkReg hA8 5 rfl <| mkReg hA8 7 rfl <| mkReg hA8 8 rfl <|
               mkReg hA8 10 rfl <| mkReg hA8 14 rfl <| mkReg hA8 17 rfl .nil)).conseq rfl ?_
            intro res eEnd c9 h; rcases h with ⟨tFin, hEnd0, hStFin, hRUFin, hPFFin, hq9, hc9⟩
            refine ⟨tFin, hEnd0, hStFin, hRUFin, hPFFin, ?_, fun {maxB} hSh hInv hHdr => ?_⟩
            · simp only [fcost_add_q, hq1, hqT, Nat.zero_add, Nat.add_zero]
              exact nle_trans [mOn] (Nat.add_le_add (Nat.le_trans hq6 (Nat.mul_le_mul_left 2 hPLen)) (Nat.add_le_add hq8 hq9))
                (e1 := 2 * nv 0 + (1 + (10 * nv 0 + 6))) (e2 := 12 * nv 0 + 7)
            · obtain ⟨hs6, hb6, hh6⟩ := hc6 hSh hInv.maxBGe hHdr.1 (fun x hx => (hInv.prinBytes x hx).2)
              obtain ⟨hs8, hb8, hh8⟩ := hc8 hSh hInv hHdr
              obtain ⟨hInvFin, hs9, hb9, hh9⟩ := hc9 hSh hInv hHdr
              have hs6' := Nat.le_trans hs6 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hPLen) 12)
              have hb6' := Nat.le_trans hb6 (Nat.mul_le_mul_right _ hPLen)
              have hh6' := Nat.le_trans hh6 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hPLen) 12)
              simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
                hb1, hbT, Nat.zero_add, Nat.add_zero]
              have hStTail : (4 + c6.steps) + (3 + (c8.steps + (1 + c9.steps))) ≤
                  (12 * mOn + 7) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 285 * mOn + 980 :=
                nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
                  (Nat.add_le_add (Nat.add_le_add_left hs6' 4)
                    (Nat.add_le_add_left (Nat.add_le_add hs8 (Nat.add_le_add_left hs9 1)) 3))
                  (e1 := (4 + (nv 0 * (2 * nv 1 + 20) + 12)) + (3 + ((nv 1 + 10 * nv 0 + 32) + (1 + ((10 * nv 0 + 6) * nv 1 + 200 * nv 2 + 255 * nv 0 + 920)))))
                  (e2 := (12 * nv 0 + 7) * nv 1 + 200 * nv 2 + 285 * nv 0 + 980)
              have hHpTail : c6.heap + (6 + (c8.heap + c9.heap)) ≤
                  (12 * mOn + 7) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 302 * mOn + 25 * maxB + 1225 :=
                nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
                  (Nat.add_le_add hh6' (Nat.add_le_add_left (Nat.add_le_add hh8 hh9) 6))
                  (e1 := (nv 0 * (2 * nv 1 + 20) + 12) + (6 + ((nv 1 + 12 * nv 0 + 30) + ((10 * nv 0 + 6) * nv 1 + 140 * nv 2 + 270 * nv 0 + 25 * nv 3 + 1170))))
                  (e2 := (12 * nv 0 + 7) * nv 1 + 140 * nv 2 + 302 * nv 0 + 25 * nv 3 + 1225)
              exact ⟨hInvFin,
                nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
                  (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
                    (Nat.add_le_add (show _ ≤ 6 from Nat.le_of_ble_eq_true rfl) hsT')
                    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hStTail 1) 1) 1)) 2) 1))
                  (e1 := 45 + (1 + (2 + ((6 + (18 * nv 0 + 10)) + (1 + (1 + (1 + ((12 * nv 0 + 7) * nv 1 + 200 * nv 2 + 285 * nv 0 + 980))))))))
                  (e2 := (12 * nv 0 + 7) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1100),
                nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB]
                  (Nat.add_le_add hb6' (Nat.add_le_add hb8 hb9))
                  (e1 := nv 0 * (2 * nv 1 + nv 3) + ((nv 1 + nv 0 * nv 3) + ((10 * nv 0 + 6) * nv 1 + (4 * nv 2 + 10 * nv 0 + 20) * nv 3 + 510)))
                  (e2 := (12 * nv 0 + 7) * nv 1 + (4 * nv 2 + 12 * nv 0 + 20) * nv 3 + 520),
                nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
                  (Nat.add_le_add hh1 (Nat.add_le_add hhT' (Nat.add_le_add_left hHpTail 2)))
                  (e1 := 45 + ((20 * nv 0 + 12) + (2 + ((12 * nv 0 + 7) * nv 1 + 140 * nv 2 + 302 * nv 0 + 25 * nv 3 + 1225))))
                  (e2 := (12 * nv 0 + 7) * nv 1 + 140 * nv 2 + 330 * nv 0 + 25 * nv 3 + 1350)⟩
        cases peer? with
        | none =>
          refine evalOk_peel_regs (n := 3) (cPre := { steps := 3, heap := 6 }) hA6 rfl ?_; intro e7 hA7
          exact hAfterTag e7 (mkReg hA7 0 rfl <| mkReg hA7 1 rfl <| mkReg hA7 2 rfl <| mkReg hA7 3 rfl <|
            mkReg hA7 4 rfl <| mkReg hA7 5 rfl <| mkReg hA7 6 rfl <| mkReg hA7 7 rfl <|
            mkReg hA7 8 rfl <| mkReg hA7 10 rfl <| mkReg hA7 13 rfl <| mkReg hA7 14 rfl <| mkReg hA7 17 rfl .nil)
        | some pEnt =>
          refine evalOk_peel_regs (n := 3) (cPre := { steps := 3, heap := 6 }) hA6 rfl ?_; intro e7 hA7
          exact hAfterTag e7 (mkReg hA7 0 rfl <| mkReg hA7 1 rfl <| mkReg hA7 2 rfl <| mkReg hA7 3 rfl <|
            mkReg hA7 4 rfl <| mkReg hA7 5 rfl <| mkReg hA7 6 rfl <| mkReg hA7 7 rfl <|
            mkReg hA7 8 rfl <| mkReg hA7 10 rfl <| mkReg hA7 13 rfl <| mkReg hA7 14 rfl <| mkReg hA7 17 rfl .nil)
    dsimp only [haPostHdrStmt, seqList]
    cases isOpk with
    | false =>
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 2 }) hA1' rfl ?_; intro e2 hA2
      exact hAfterUsed e2 (mkReg hA2 0 rfl <| mkReg hA2 1 rfl <| mkReg hA2 2 rfl <| mkReg hA2 3 rfl <|
        mkReg hA2 4 rfl <| mkReg hA2 5 rfl <| mkReg hA2 6 rfl <| mkReg hA2 7 rfl <|
        mkReg hA2 8 rfl <| mkReg hA2 10 rfl <| mkReg hA2 14 rfl .nil)
    | true =>
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 2 }) hA1' rfl ?_; intro e2 hA2
      exact hAfterUsed e2 (mkReg hA2 0 rfl <| mkReg hA2 1 rfl <| mkReg hA2 2 rfl <| mkReg hA2 3 rfl <|
        mkReg hA2 4 rfl <| mkReg hA2 5 rfl <| mkReg hA2 6 rfl <| mkReg hA2 7 rfl <|
        mkReg hA2 8 rfl <| mkReg hA2 10 rfl <| mkReg hA2 14 rfl .nil)

end EvalHandleAccept

/-! ## 3. `simulateQ (primBaseImpl P)` Coupling for `handleAcceptSpec` -/

private theorem simulateQ_primQ_hkdfDerive96_ha (P : Primitives) (bs : Bytes) :
    simulateQ (α := primSpec.Range (.hkdfDerive96 bs)) (primBaseImpl P) (primQ (.hkdfDerive96 bs)) =
      pure (P.hkdfDerive96 bs) := by
  simp [primQ, primBaseImpl, SignalPqxdh.primImpl, simulateQ_query]

private theorem simulateQ_acceptKeysPrim_replayFalse (P : Primitives) (inp : AcceptKeysInput)
    (hRep : inp.replayOk = false) :
    simulateQ (primBaseImpl P) (acceptKeysPrim inp) = pure none := by
  dsimp only [acceptKeysPrim]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_primQ_isCanonical, simulateQ_primQ_x25519,
    simulateQ_primQ_kemDecaps, pure_bind]
  rw [simulateQ_primQ_hkdfDerive96_ha, pure_bind]
  cases inp.trustedPeer <;> simp [hRep, guard, Option.bind]

private theorem stateT_run_bind {σ α β : Type} (m : StateT σ (OracleComp PrimBaseSpec) α) (f : α → StateT σ (OracleComp PrimBaseSpec) β) (s : σ) : (m >>= f).run s = m.run s >>= fun p => (f p.1).run p.2 := rfl
private theorem stateT_run_liftM {σ α : Type} (m : OracleComp PrimBaseSpec α) (s : σ) : (liftM m : StateT σ (OracleComp PrimBaseSpec) α).run s = m >>= fun a => pure (a, s) := rfl
private theorem stateT_run_pure {σ α : Type} (a : α) (s : σ) : (pure a : StateT σ (OracleComp PrimBaseSpec) α).run s = pure (a, s) := rfl
private theorem stateT_run_set {σ : Type} (s' s : σ) : (set s' : StateT σ (OracleComp PrimBaseSpec) PUnit).run s = pure ((), s') := rfl
private theorem stateT_run_get {σ : Type} (s : σ) : (get : StateT σ (OracleComp PrimBaseSpec) σ).run s = pure (s, s) := rfl

private theorem recordAcceptKem_none {S : Setup} (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr) (hst : KeyIndShCrState S) :
    (recordAcceptKemGenericPrim KeyIndState.spkBundles isNoneKeyIndResp k j hdr .noneResp).run hst = pure (.noneResp, hst) := by
  simp [recordAcceptKemGenericPrim, StateT.run, isNoneKeyIndResp]

private theorem runKeyIndShCrAcceptPrim_run {S : Setup} (k : Fin S.N_id) (j : Fin S.N_recv)
    (hdr : HandshakeHdr) (gq : KeyIndQuery S) (hst : KeyIndShCrState S) :
    (runKeyIndShCrAcceptPrim S k j hdr gq).run hst =
      ((pqxdhKeyIndImplPrim true S gq).run hst.base >>= fun p =>
        (recordAcceptKemGenericPrim KeyIndState.spkBundles isNoneKeyIndResp k j hdr p.1).run { hst with base := p.2 }) := by
  dsimp only [runKeyIndShCrAcceptPrim, liftShCrBasePrim, StateT.run, StateT.bind, StateT.pure,
    StateT.get, StateT.set, StateT.lift, get, set, getThe, MonadState.get, MonadState.set,
    MonadStateOf.get, MonadStateOf.set, liftM, monadLift, MonadLift.monadLift, Bind.bind, Pure.pure]
  simp only [PFunctor.FreeM.bind_assoc]; congr 1

private theorem evalDistEq_none_strip {S : Setup} (P : Primitives) (hst : KeyIndShCrState S) :
    EvalDistEq (simulateQ (primBaseImpl P) (pure (KeyIndResponse.noneResp, stripProvHst hst)))
      (Prod.map id stripProvHst <$> simulateQ (primBaseImpl P) (pure (KeyIndResponse.noneResp, hst))) := by simp

private theorem evalDistEq_none_run {S : Setup} (P : Primitives) (k : Fin S.N_id) (j : Fin S.N_recv)
    (hdr : HandshakeHdr) (hst : KeyIndShCrState S) :
    EvalDistEq (simulateQ (primBaseImpl P) (pure (KeyIndResponse.noneResp, stripProvHst hst)))
      (Prod.map id stripProvHst <$> simulateQ (primBaseImpl P)
        ((pure KeyIndResponse.noneResp : StateT (KeyIndState S) (OracleComp PrimBaseSpec) KeyIndResponse).run hst.base >>=
          fun p => (recordAcceptKemGenericPrim KeyIndState.spkBundles isNoneKeyIndResp k j hdr p.1).run { hst with base := p.2 })) := by
  simp only [stateT_run_pure, pure_bind, recordAcceptKem_none]; exact evalDistEq_none_strip P hst

private theorem evalDistEq_rhs_eq {α β : Type} {P : Primitives} {f : α → β}
    {lhs : OracleComp unifSpec β} {rhs1 rhs2 : OracleComp PrimBaseSpec α}
    (h : rhs1 = rhs2) (hd : EvalDistEq lhs (f <$> simulateQ (primBaseImpl P) rhs2)) :
    EvalDistEq lhs (f <$> simulateQ (primBaseImpl P) rhs1) := h ▸ hd

private theorem evalDistEq_seenTail {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry) (hdr : HandshakeHdr)
    (hBF : hst.base.spkBundles.find? (fun p => p.1 == (k.val, j.val)) = some ((k.val, j.val), bEntry))
    (hHdrLen : hdr.ikAPk.length = 32 ∧ hdr.ekAPk.length = 32)
    (hOpkMatch : (isOpk = true → oEntry?.isSome = true ∧ hdr.opkId?.isSome = true) ∧
                 (isOpk = false → oEntry? = none ∧ hdr.opkId? = none)) :
    EvalDistEq
      (simulateQ (primBaseImpl P)
        (if hst.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) then
          pure (.noneResp, stripProvHst hst)
        else acceptFinishSpec primQueryOp vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr))
      (Prod.map id stripProvHst <$> simulateQ (primBaseImpl P)
        (acceptFinishTargetPrim isOpk k j thirdVal sid kEntry bEntry oEntry? hdr hst)) := by
  cases hSeen : hst.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) with
  | true =>
    have hRep : (checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).1 = false := by
      have hMem : (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ hst.base.seenKyberBaseKeys := by simpa using hSeen
      simp [checkAndMarkKyberBaseKeySeen, hMem]
    simp only [ite_true, acceptFinishTargetPrim, simulateQ_bind]
    rw [simulateQ_acceptKeysPrim_replayFalse P _ hRep, pure_bind]; exact evalDistEq_none_strip P hst
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hReplay : (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ hst.base.seenKyberBaseKeys := by
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at hSeen; exact hSeen
    exact evalDistEq_acceptFinishSpec P vs hSt hst hEq isOpk k j thirdVal sid kEntry bEntry oEntry? hdr
      hBF hReplay hHdrLen hOpkMatch

private theorem bool_and5_perm (a b c d e : Bool) :
    (a && b && c && d && e) = (a && b && d && e && c) := by
  rw [Bool.and_assoc (a && b) c d, Bool.and_comm c d, ← Bool.and_assoc (a && b) d c,
      Bool.and_assoc (a && b && d) c e, Bool.and_comm c e, ← Bool.and_assoc (a && b && d) e c]

theorem evalDistEq_handleAcceptSpec {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hdr : HandshakeHdr) (gq : KeyIndQuery S)
    (hGq : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o ∧ gq = .acceptOPK k j o hdr) ∧
           (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧ gq = .acceptNoOPK k j l hdr)) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleAcceptSpec primQueryOp vs isOpk k j thirdVal sid hdr))
      (Prod.map id stripProvHst <$> simulateQ (primBaseImpl P)
        ((pqxdhKeyIndShCrActivePrimImpl1Key true S gq).run hst)) := by
  have hPLen : hst.base.principals.length ≤ S.N_dh := by
    rw [← show vs.hst.base.principals = hst.base.principals by rw [hEq]; rfl]; exact hSt.prin_len_le_N_dh
  rcases vs with ⟨vhst, roTree, chosenPk, paused?, chalSs, chalCt⟩
  dsimp only at hEq; subst hEq
  cases isOpk with
  | true =>
    rcases hGq.1 rfl with ⟨o, rfl, rfl, rfl⟩
    dsimp only [pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl]; rw [runKeyIndShCrAcceptPrim_run]
    dsimp only [handleAcceptSpec, acceptOpkLookup, stripProvHst, pqxdhKeyIndImplPrim]
    simp only [stateT_run_bind, stateT_run_get, pure_bind]
    have hHdrEq : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val && hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) = acceptHdrOk true j.val o.val hdr := by
      dsimp only [acceptHdrOk]; simp only [ite_true]; exact bool_and5_perm _ _ _ _ _
    rw [hHdrEq]; cases hHdr : acceptHdrOk true j.val o.val hdr with
    | false => simp only [Bool.not_false, ite_true]; exact evalDistEq_none_run P k j hdr hst
    | true =>
      have hHdrUnp : hdr.ikAPk.length = 32 ∧ hdr.ekAPk.length = 32 ∧ hdr.opkId? = some (UInt32.ofNat o.val) := by
        simp only [acceptHdrOk, ite_true, Bool.and_eq_true, beq_iff_eq] at hHdr; exact ⟨hHdr.1.1.2, hHdr.1.2, hHdr.2⟩
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      cases hUsed : hst.base.usedRecvOPK.contains (k.val, j.val, o.val) with
      | true => simp only [ite_true]; exact evalDistEq_none_run P k j hdr hst
      | false =>
        simp only [Bool.false_eq_true, ite_false, stateT_run_bind, stateT_run_liftM, bind_assoc, pure_bind]
        rw [simulateQ_bind, simulateQ_bind, map_bind]; dsimp only [acceptKoskSenderSpec]
        rw [simulateQ_koskSenderOk P S hst.base.principals hst.base.advKeys hdr.ikAPk hPLen]
        refine EvalDistEq.bind (EvalDistEq.refl _) fun koskOk => ?_
        cases koskOk with
        | false => simp only [Bool.not_false, ite_true]; exact evalDistEq_none_run P k j hdr hst
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          cases hPF : hst.base.principals.find? (fun p => p.1 == k.val) with
          | none => dsimp only; exact evalDistEq_none_run P k j hdr hst
          | some kPair =>
            rcases kPair with ⟨kIdx, kEntry⟩; dsimp only
            cases hBF : hst.base.spkBundles.find? (fun p => p.1 == (k.val, j.val)) with
            | none => dsimp only; exact evalDistEq_none_run P k j hdr hst
            | some bPair =>
              rcases bPair with ⟨bIdx, bEntry⟩
              have hbIdx : bIdx = (k.val, j.val) := beq_iff_eq.mp (by simpa using List.find?_some hBF); subst hbIdx; dsimp only
              cases hOF : hst.base.opkEntries.find? (fun p => p.1 == (k.val, j.val, o.val)) with
              | none => dsimp only; exact evalDistEq_none_run P k j hdr hst
              | some oPair =>
                rcases oPair with ⟨oIdx, oEntry⟩; dsimp only
                cases hCons : oEntry.consumed with
                | true => simp only [ite_true]; exact evalDistEq_none_run P k j hdr hst
                | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  refine evalDistEq_rhs_eq (rhs2 := acceptFinishTargetPrim true k j o.val (.recvOPK k j o) kEntry bEntry (some oEntry) hdr hst) ?_
                    (evalDistEq_seenTail P ⟨stripProvHst hst, roTree, chosenPk, paused?, chalSs, chalCt⟩ hSt hst rfl
                      true k j o.val (.recvOPK k j o) kEntry bEntry (some oEntry) hdr hBF ⟨hHdrUnp.1, hHdrUnp.2.1⟩
                      ⟨fun _ => ⟨rfl, by simp [hHdrUnp.2.2]⟩, fun h => (by cases h)⟩)
                  dsimp only [acceptFinishTargetPrim]
                  simp only [stateT_run_bind, stateT_run_liftM, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def, Option.map_some, ite_true]
                  congr 1; funext x; cases x
                  · simp only [stateT_run_pure, pure_bind, recordAcceptKem_none]
                  · simp only [stateT_run_bind, stateT_run_liftM, bind_assoc, pure_bind]
                    congr 1; funext ss?; cases ss?
                    · simp only [stateT_run_pure, pure_bind, recordAcceptKem_none]
                    · simp only [stateT_run_bind, stateT_run_liftM, stateT_run_set, bind_assoc, pure_bind]
                      congr 1; funext dh1; congr 1; funext dh2; congr 1; funext dh3; congr 1; funext dh4
                      congr 1; funext p0; rcases p0 with ⟨dk, roCache'⟩
                      congr 1; funext p1; congr 1; funext p1'; rcases p1' with ⟨_, st2⟩
                      congr 1; funext p2; cases p2 <;> simp only [stateT_run_pure, pure_bind]
  | false =>
    rcases hGq.2 rfl with ⟨l, rfl, rfl, rfl⟩
    dsimp only [pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl]; rw [runKeyIndShCrAcceptPrim_run]
    dsimp only [handleAcceptSpec, acceptOpkLookup, stripProvHst, pqxdhKeyIndImplPrim]
    simp only [stateT_run_bind, stateT_run_get, pure_bind]
    have hHdrEq : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val && hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) = acceptHdrOk false j.val l.val hdr := by
      dsimp only [acceptHdrOk]; simp only [Bool.false_eq_true, ite_false]; exact bool_and5_perm _ _ _ _ _
    rw [hHdrEq]; cases hHdr : acceptHdrOk false j.val l.val hdr with
    | false => simp only [Bool.not_false, ite_true]; exact evalDistEq_none_run P k j hdr hst
    | true =>
      have hHdrUnp : hdr.ikAPk.length = 32 ∧ hdr.ekAPk.length = 32 ∧ hdr.opkId? = none := by
        simp only [acceptHdrOk, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hHdr; exact ⟨hHdr.1.1.2, hHdr.1.2, hHdr.2⟩
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases hUsed : hst.base.usedRecvNoOPK.contains (k.val, j.val, l.val) with
      | true => simp only [ite_true]; exact evalDistEq_none_run P k j hdr hst
      | false =>
        simp only [Bool.false_eq_true, ite_false, stateT_run_bind, stateT_run_liftM, bind_assoc, pure_bind]
        rw [simulateQ_bind, simulateQ_bind, map_bind]; dsimp only [acceptKoskSenderSpec]
        rw [simulateQ_koskSenderOk P S hst.base.principals hst.base.advKeys hdr.ikAPk hPLen]
        refine EvalDistEq.bind (EvalDistEq.refl _) fun koskOk => ?_
        cases koskOk with
        | false => simp only [Bool.not_false, ite_true]; exact evalDistEq_none_run P k j hdr hst
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          cases hPF : hst.base.principals.find? (fun p => p.1 == k.val) with
          | none => dsimp only; exact evalDistEq_none_run P k j hdr hst
          | some kPair =>
            rcases kPair with ⟨kIdx, kEntry⟩; dsimp only
            cases hBF : hst.base.spkBundles.find? (fun p => p.1 == (k.val, j.val)) with
            | none => dsimp only; exact evalDistEq_none_run P k j hdr hst
            | some bPair =>
              rcases bPair with ⟨bIdx, bEntry⟩
              have hbIdx : bIdx = (k.val, j.val) := beq_iff_eq.mp (by simpa using List.find?_some hBF); subst hbIdx; dsimp only
              refine evalDistEq_rhs_eq (rhs2 := acceptFinishTargetPrim false k j l.val (.recvNoOPK k j l) kEntry bEntry none hdr hst) ?_
                (evalDistEq_seenTail P ⟨stripProvHst hst, roTree, chosenPk, paused?, chalSs, chalCt⟩ hSt hst rfl
                  false k j l.val (.recvNoOPK k j l) kEntry bEntry none hdr hBF ⟨hHdrUnp.1, hHdrUnp.2.1⟩
                  ⟨fun h => (by cases h), fun _ => ⟨rfl, hHdrUnp.2.2⟩⟩)
              dsimp only [acceptFinishTargetPrim]
              simp only [stateT_run_bind, stateT_run_liftM, bind_assoc, pure_bind, Bool.false_eq_true, ite_false]
              congr 1; funext x; cases x
              · simp only [stateT_run_pure, pure_bind, recordAcceptKem_none]
              · simp only [stateT_run_bind, stateT_run_liftM, bind_assoc, pure_bind]
                congr 1; funext ss?; cases ss?
                · simp only [stateT_run_pure, pure_bind, recordAcceptKem_none]
                · simp only [stateT_run_bind, stateT_run_liftM, stateT_run_set, bind_assoc, pure_bind]
                  congr 1; funext dh1; congr 1; funext dh2; congr 1; funext dh3
                  congr 1; funext p0; rcases p0 with ⟨dk, roCache'⟩
                  congr 1; funext p1; congr 1; funext p1'; rcases p1' with ⟨_, st2⟩
                  congr 1; funext p2; cases p2 <;> simp only [stateT_run_pure, pure_bind]

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleAcceptEval
