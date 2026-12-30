/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyIndGapDh -- proof-setup: allow-public-import

/-!
# Evaluation Infrastructure, State Invariants, and Lifted Helpers for `gdhFProg`

Provides the shared foundation for all `GdhEval*` and `GdhEquiv` modules:
1. Function-slot lookup lemmas `gdhFProg_get_*` for all `gdhFProg` helpers, handlers, and entries.
2. Runtime encodings (`fgPoSToFVal`, `fgPatchEntryToFVal`, `GdhVMState`, `gdhVMStateToFVal`)
   matching the 16-field layout of `gdhFProg` (with AVL `roTree` at field index `9`).
3. Resource/coupling invariants `GdhVMInv` and `maxB`-free `GdhVMStructInv`, Setup-bounded list
   lengths (delegated to `ShcrVMStructInv`), `roTree.height` bound, and `fitsW` preservation.
4. `SigDdhCostBounded`, `EmitShortSig`, `primCostBounded_lower`, and wrapper specs for
   `primSigDdhFnOf`, `sigSignOracleFn`, and `guardDdhOracleFn`.
5. Call-remapping transfer (`evalFStmt_remapCall_pure`) and unlifting transfer
   (`evalFStmt_gdh_unlift`) lifting all reused `ShcrPureHelpers`, `ShcrKoskHelpers`, and
   `ShcrPartnerRoHelpers` theorems directly to `gdhFProg` over `HandlesSigDdhOracle`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase

public section

open MainSecurity (Fits)
open _root_.SignalPqxdh (Bytes DdhQuery DRKey HandshakeHdr KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndState OpkEntry PreKeyBundleInput PrimQuery PrincipalEntry QueryBudget SessionId Setup
  SigQuery SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 primAnsBudget)
open _root_.SignalPqxdh.Security.FgGapDh (FgKeyIndSimState FgPatchEntry FgPoS)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (FgKeyInd1KeyActiveSimState)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FFunc FProg FStmt FVal FVar
  OracleHandler evalFStmt mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns avlFns avlGetId avlInsertId)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (CryptoInstalled HandlesPrimOracle
  bytesPairToFVal checkBundleSigsFn drKeyToFVal encodeECFn encodeKEMFn
  idCheckBundleSigs idEncodeEC idEncodeKEM idPow8Eq idSampleDRKey96 idSampleKemKeyGen optToFVal
  pow8EqFn pow8EqSpec primAnsCap primAnsToFVal primOverhead primQueryArgs primQueryCap primQueryTag
  sampleDRKey96Fn sampleKemKeyGenFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded
  HandlesSigDdhOracle NoOracleStmt PrimSigDdhInstalled SigCostBounded SigDdhW StmtCallsIn
  cryptoInstalled_unliftPrimCryptoProg ddhOracleFn evalFStmt_primSigDdh_eq_unlift
  eval_guardDdhOracle_ok eval_primSigDdhFn_ok eval_sigSignOracle_ok guardDdhOracleFn guardDdhSpec
  handlesPrimOracle_lower idDdhOracle idGuardDdhOracle idSigSignOracle lowerPrimHandler
  primSigDdhFnOf primSigDdhInstalled_lookup primSigDdhInstalled_primFn primSigDdhOverhead
  sigAnsCap sigQueryCap sigSignOracleFn unliftPrimCryptoProg)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId
  evalRoFn findHonestPrinFn findOpkByKeyFn findPartnerFn findPrinByIdFn findSessBySidFn
  findSpkByKeyFn hasSeenKyberFn hasTripleFn idRevList idSidEq isGameOpkFn isGameSpkFn
  mapConsumeOpkFn mapCorruptPrinFn mapMarkSessFn revListFn sessionPartnerFn sessionIdToFVal sidEqFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  ShcrVMInv ShcrVMState drKeyToFVal_fitsW evalPureBlock evalPurePrefix initSessToFVal
  opkEntryToFVal primCapBound prinEntryToFVal respSessToFVal seenKyberToFVal sessionIdToFVal_fitsW
  spkEntryToFVal tripleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (primCapBound_le_64)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (PartnerFields
  ShcrVMStructInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg computePosFn ddhEqFn
  effIdx effMode extractSlice32Fn fgEntryMatchesFn fgFindMatchFn findDdhCandFn findSkByPowFn
  gdhAcceptFinishFn gdhFProg gdhFProg_getElem_tail gdhFProg_hasAvlFns gdhFProg_primSigDdhInstalled
  gdhFindSessBySidFn gdhFinishFn gdhHandleAcceptFn gdhHandleCorruptIKFn gdhHandleFn
  gdhHandleGenOPKFn gdhHandleGenSPKFn gdhHandleInitPrinFn gdhHandleInitiateFn
  gdhHandleRegisterKeyFn gdhHandleRevealSessFn gdhHandleRevealSpkSkFn gdhHandleRoQueryFn
  gdhHandleTestSessFn gdhInitFinishFn gdhInitFn gdhKoskBundleOkFn gdhMapConsumeOpkFn
  gdhMapCorruptPrinFn gdhMapMarkSessFn idComputePos idDdhEq idExtractSlice32 idFgEntryMatches
  idFgFindMatch idFindDdhCand idFindSkByPow idGdhAcceptFinish idGdhDdh idGdhEvalRo
  idGdhFindHonestPrin idGdhFindOpkByKey idGdhFindPartner idGdhFindPrinById idGdhFindSessBySid
  idGdhFindSpkByKey idGdhFinish idGdhGuardDdh idGdhHandle idGdhHandleAccept idGdhHandleCorruptIK
  idGdhHandleGenOPK idGdhHandleGenSPK idGdhHandleInitPrin idGdhHandleInitiate
  idGdhHandleRegisterKey idGdhHandleRevealSess idGdhHandleRevealSpkSk idGdhHandleRoQuery
  idGdhHandleTestSess idGdhHasSeenKyber idGdhHasTriple idGdhInit idGdhInitFinish idGdhIsGameOpk
  idGdhIsGameSpk idGdhKoskBundleOk idGdhMapConsumeOpk idGdhMapCorruptPrin idGdhMapMarkSess
  idGdhRevList idGdhSessionPartner idGdhSidEq idGdhSigSign idLookupSpkSk idScanInitDh1
  idScanRespDh1 idSpkPows lookupSpkSkFn remapCallId remapCallStmt scanInitDh1Fn scanRespDh1Fn
  spkPowsFn)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)

/-! ## 1. `gdhFProg` Function-Slot Lookups -/

section Lookups

variable (cfg : GdhCfg) (S : Setup) (b : QueryBudget)

theorem gdhFProg_get_prim (q : PrimQuery) :
    (gdhFProg cfg S b)[cryptoBaseId + primQueryTag q]? = some (primSigDdhFnOf q) :=
  primSigDdhInstalled_primFn (gdhFProg_primSigDdhInstalled cfg S b) q

theorem gdhFProg_get_encodeEC : (gdhFProg cfg S b)[cryptoBaseId + idEncodeEC]? = some encodeECFn :=
  primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b) (i := idEncodeEC) (by decide)
theorem gdhFProg_get_encodeKEM : (gdhFProg cfg S b)[cryptoBaseId + idEncodeKEM]? = some encodeKEMFn :=
  primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b) (i := idEncodeKEM) (by decide)
theorem gdhFProg_get_pow8Eq : (gdhFProg cfg S b)[cryptoBaseId + idPow8Eq]? = some (pow8EqFn cryptoBaseId) :=
  primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b) (i := idPow8Eq) (by decide)
theorem gdhFProg_get_sampleDRKey96 :
    (gdhFProg cfg S b)[cryptoBaseId + idSampleDRKey96]? = some sampleDRKey96Fn :=
  primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b) (i := idSampleDRKey96) (by decide)
theorem gdhFProg_get_sampleKemKeyGen :
    (gdhFProg cfg S b)[cryptoBaseId + idSampleKemKeyGen]? = some (sampleKemKeyGenFn cryptoBaseId) :=
  primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b) (i := idSampleKemKeyGen) (by decide)
theorem gdhFProg_get_checkBundleSigs :
    (gdhFProg cfg S b)[cryptoBaseId + idCheckBundleSigs]? = some (checkBundleSigsFn cryptoBaseId) :=
  primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b) (i := idCheckBundleSigs) (by decide)
theorem gdhFProg_get_sigSign : (gdhFProg cfg S b)[idGdhSigSign]? = some sigSignOracleFn :=
  primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b) (i := idSigSignOracle) (by decide)
theorem gdhFProg_get_ddh : (gdhFProg cfg S b)[idGdhDdh]? = some ddhOracleFn :=
  primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b) (i := idDdhOracle) (by decide)
theorem gdhFProg_get_guardDdh : (gdhFProg cfg S b)[idGdhGuardDdh]? = some guardDdhOracleFn :=
  primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b) (i := idGuardDdhOracle) (by decide)

theorem gdhFProg_get_findSpkByKey : (gdhFProg cfg S b)[idGdhFindSpkByKey]? = some findSpkByKeyFn :=
  gdhFProg_getElem_tail cfg S b (k := 0) (by decide)
theorem gdhFProg_get_findOpkByKey : (gdhFProg cfg S b)[idGdhFindOpkByKey]? = some findOpkByKeyFn :=
  gdhFProg_getElem_tail cfg S b (k := 1) (by decide)
theorem gdhFProg_get_hasTriple : (gdhFProg cfg S b)[idGdhHasTriple]? = some hasTripleFn :=
  gdhFProg_getElem_tail cfg S b (k := 2) (by decide)
theorem gdhFProg_get_hasSeenKyber : (gdhFProg cfg S b)[idGdhHasSeenKyber]? = some hasSeenKyberFn :=
  gdhFProg_getElem_tail cfg S b (k := 3) (by decide)
theorem gdhFProg_get_findPrinById : (gdhFProg cfg S b)[idGdhFindPrinById]? = some findPrinByIdFn :=
  gdhFProg_getElem_tail cfg S b (k := 4) (by decide)
theorem gdhFProg_get_findHonestPrin : (gdhFProg cfg S b)[idGdhFindHonestPrin]? = some findHonestPrinFn :=
  gdhFProg_getElem_tail cfg S b (k := 5) (by decide)
theorem gdhFProg_get_isGameSpk : (gdhFProg cfg S b)[idGdhIsGameSpk]? = some isGameSpkFn :=
  gdhFProg_getElem_tail cfg S b (k := 6) (by decide)
theorem gdhFProg_get_isGameOpk : (gdhFProg cfg S b)[idGdhIsGameOpk]? = some isGameOpkFn :=
  gdhFProg_getElem_tail cfg S b (k := 7) (by decide)
theorem gdhFProg_get_revList : (gdhFProg cfg S b)[idGdhRevList]? = some revListFn :=
  gdhFProg_getElem_tail cfg S b (k := 8) (by decide)
theorem gdhFProg_get_sidEq : (gdhFProg cfg S b)[idGdhSidEq]? = some sidEqFn :=
  gdhFProg_getElem_tail cfg S b (k := 9) (by decide)
theorem gdhFProg_get_sessionPartner : (gdhFProg cfg S b)[idGdhSessionPartner]? = some sessionPartnerFn :=
  gdhFProg_getElem_tail cfg S b (k := 10) (by decide)
theorem gdhFProg_get_findPartner : (gdhFProg cfg S b)[idGdhFindPartner]? = some findPartnerFn :=
  gdhFProg_getElem_tail cfg S b (k := 11) (by decide)
theorem gdhFProg_get_findSessBySid : (gdhFProg cfg S b)[idGdhFindSessBySid]? = some gdhFindSessBySidFn :=
  gdhFProg_getElem_tail cfg S b (k := 12) (by decide)
theorem gdhFProg_get_mapCorruptPrin : (gdhFProg cfg S b)[idGdhMapCorruptPrin]? = some gdhMapCorruptPrinFn :=
  gdhFProg_getElem_tail cfg S b (k := 13) (by decide)
theorem gdhFProg_get_mapConsumeOpk : (gdhFProg cfg S b)[idGdhMapConsumeOpk]? = some gdhMapConsumeOpkFn :=
  gdhFProg_getElem_tail cfg S b (k := 14) (by decide)
theorem gdhFProg_get_mapMarkSess : (gdhFProg cfg S b)[idGdhMapMarkSess]? = some gdhMapMarkSessFn :=
  gdhFProg_getElem_tail cfg S b (k := 15) (by decide)
theorem gdhFProg_get_evalRo : (gdhFProg cfg S b)[idGdhEvalRo]? = some evalRoFn :=
  gdhFProg_getElem_tail cfg S b (k := 16) (by decide)
theorem gdhFProg_get_findSkByPow : (gdhFProg cfg S b)[idFindSkByPow]? = some findSkByPowFn :=
  gdhFProg_getElem_tail cfg S b (k := 17) (by decide)
theorem gdhFProg_get_koskBundleOk : (gdhFProg cfg S b)[idGdhKoskBundleOk]? = some gdhKoskBundleOkFn :=
  gdhFProg_getElem_tail cfg S b (k := 18) (by decide)
theorem gdhFProg_get_lookupSpkSk : (gdhFProg cfg S b)[idLookupSpkSk]? = some lookupSpkSkFn :=
  gdhFProg_getElem_tail cfg S b (k := 19) (by decide)
theorem gdhFProg_get_computePos : (gdhFProg cfg S b)[idComputePos]? = some computePosFn :=
  gdhFProg_getElem_tail cfg S b (k := 20) (by decide)
theorem gdhFProg_get_ddhEq : (gdhFProg cfg S b)[idDdhEq]? = some ddhEqFn :=
  gdhFProg_getElem_tail cfg S b (k := 21) (by decide)
theorem gdhFProg_get_fgEntryMatches : (gdhFProg cfg S b)[idFgEntryMatches]? = some fgEntryMatchesFn :=
  gdhFProg_getElem_tail cfg S b (k := 22) (by decide)
theorem gdhFProg_get_fgFindMatch : (gdhFProg cfg S b)[idFgFindMatch]? = some fgFindMatchFn :=
  gdhFProg_getElem_tail cfg S b (k := 23) (by decide)
theorem gdhFProg_get_extractSlice32 : (gdhFProg cfg S b)[idExtractSlice32]? = some extractSlice32Fn :=
  gdhFProg_getElem_tail cfg S b (k := 24) (by decide)
theorem gdhFProg_get_spkPows : (gdhFProg cfg S b)[idSpkPows]? = some spkPowsFn :=
  gdhFProg_getElem_tail cfg S b (k := 25) (by decide)
theorem gdhFProg_get_findDdhCand : (gdhFProg cfg S b)[idFindDdhCand]? = some findDdhCandFn :=
  gdhFProg_getElem_tail cfg S b (k := 26) (by decide)
theorem gdhFProg_get_scanInitDh1 : (gdhFProg cfg S b)[idScanInitDh1]? = some scanInitDh1Fn :=
  gdhFProg_getElem_tail cfg S b (k := 27) (by decide)
theorem gdhFProg_get_scanRespDh1 : (gdhFProg cfg S b)[idScanRespDh1]? = some scanRespDh1Fn :=
  gdhFProg_getElem_tail cfg S b (k := 28) (by decide)
theorem gdhFProg_get_handleInitPrin : (gdhFProg cfg S b)[idGdhHandleInitPrin]? = some (gdhHandleInitPrinFn cfg.prinFlag (effIdx cfg.prinIdx b)) :=
  gdhFProg_getElem_tail cfg S b (k := 29) (by decide)
theorem gdhFProg_get_handleCorruptIK : (gdhFProg cfg S b)[idGdhHandleCorruptIK]? = some gdhHandleCorruptIKFn :=
  gdhFProg_getElem_tail cfg S b (k := 30) (by decide)
theorem gdhFProg_get_handleGenSPK : (gdhFProg cfg S b)[idGdhHandleGenSPK]? = some (gdhHandleGenSPKFn (effIdx cfg.spkIdx b)) :=
  gdhFProg_getElem_tail cfg S b (k := 31) (by decide)
theorem gdhFProg_get_handleGenOPK : (gdhFProg cfg S b)[idGdhHandleGenOPK]? = some (gdhHandleGenOPKFn cfg.opkMode (effIdx cfg.opkIdx b)) :=
  gdhFProg_getElem_tail cfg S b (k := 32) (by decide)
theorem gdhFProg_get_initFinish : (gdhFProg cfg S b)[idGdhInitFinish]? = some gdhInitFinishFn :=
  gdhFProg_getElem_tail cfg S b (k := 33) (by decide)
theorem gdhFProg_get_handleInitiate : (gdhFProg cfg S b)[idGdhHandleInitiate]? = some (gdhHandleInitiateFn cfg.dhFlag cfg.opkMode (effIdx cfg.ephIdx b)) :=
  gdhFProg_getElem_tail cfg S b (k := 34) (by decide)
theorem gdhFProg_get_acceptFinish : (gdhFProg cfg S b)[idGdhAcceptFinish]? = some (gdhAcceptFinishFn cfg.opkMode) :=
  gdhFProg_getElem_tail cfg S b (k := 35) (by decide)
theorem gdhFProg_get_handleAccept : (gdhFProg cfg S b)[idGdhHandleAccept]? = some (gdhHandleAcceptFn cfg.opkMode) :=
  gdhFProg_getElem_tail cfg S b (k := 36) (by decide)
theorem gdhFProg_get_handleTestSess : (gdhFProg cfg S b)[idGdhHandleTestSess]? = some gdhHandleTestSessFn :=
  gdhFProg_getElem_tail cfg S b (k := 37) (by decide)
theorem gdhFProg_get_handleRevealSess : (gdhFProg cfg S b)[idGdhHandleRevealSess]? = some gdhHandleRevealSessFn :=
  gdhFProg_getElem_tail cfg S b (k := 38) (by decide)
theorem gdhFProg_get_handleRoQuery : (gdhFProg cfg S b)[idGdhHandleRoQuery]? = some (gdhHandleRoQueryFn (effMode cfg.mode)) :=
  gdhFProg_getElem_tail cfg S b (k := 39) (by decide)
theorem gdhFProg_get_handleRegisterKey : (gdhFProg cfg S b)[idGdhHandleRegisterKey]? = some gdhHandleRegisterKeyFn :=
  gdhFProg_getElem_tail cfg S b (k := 40) (by decide)
theorem gdhFProg_get_handleRevealSpkSk : (gdhFProg cfg S b)[idGdhHandleRevealSpkSk]? = some gdhHandleRevealSpkSkFn :=
  gdhFProg_getElem_tail cfg S b (k := 41) (by decide)
theorem gdhFProg_get_init : (gdhFProg cfg S b)[idGdhInit]? = some (gdhInitFn cfg.swapUV (activeSigBudget S b)) :=
  gdhFProg_getElem_tail cfg S b (k := 42) (by decide)
theorem gdhFProg_get_handle : (gdhFProg cfg S b)[idGdhHandle]? = some gdhHandleFn :=
  gdhFProg_getElem_tail cfg S b (k := 43) (by decide)
theorem gdhFProg_get_finish : (gdhFProg cfg S b)[idGdhFinish]? = some (gdhFinishFn (effMode cfg.mode)) :=
  gdhFProg_getElem_tail cfg S b (k := 44) (by decide)

end Lookups

/-! ## 2. Encodings and 16-Field Runtime State -/

/-- `FVal` encoding of `FgPoS` matching `computePosFn` and `ddhEqFn`. -/
@[expose] def fgPoSToFVal : FgPoS → FVal
  | .secret z c => .tagged 0 (.tuple [.bytes z, .bool c])
  | .pair pk1 pk2 w1 w2 => .tagged 1 (.tuple [.bytes pk1, .bytes pk2, .bytes w1, .bytes w2])

/-- `FVal` encoding of `FgPatchEntry` matching `fgEntryMatchesFn` and `fgFindMatchFn`. -/
@[expose] def fgPatchEntryToFVal (e : FgPatchEntry) : FVal :=
  .tuple [fgPoSToFVal e.pos1, fgPoSToFVal e.pos2, fgPoSToFVal e.pos3,
    optToFVal fgPoSToFVal e.pos4?, .bytes e.ss, drKeyToFVal e.dk]

/-- Byte-length bound on `FgPoS`. -/
@[expose] def fgPoSBytesLe (B : Nat) : FgPoS → Prop
  | .secret z _ => z.length ≤ B
  | .pair pk1 pk2 w1 w2 => pk1.length ≤ B ∧ pk2.length ≤ B ∧ w1.length ≤ B ∧ w2.length ≤ B

/-- Byte-length bound on `FgPatchEntry`. -/
@[expose] def fgEntryBytesLe (B : Nat) (e : FgPatchEntry) : Prop :=
  fgPoSBytesLe B e.pos1 ∧ fgPoSBytesLe B e.pos2 ∧ fgPoSBytesLe B e.pos3 ∧
  (∀ p, e.pos4? = some p → fgPoSBytesLe B p) ∧ e.ss.length ≤ B ∧
  e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32

/-- Pure runtime state corresponding 1-to-1 to the 16-field `FVal` state in `gdhFProg`. -/
structure GdhVMState (S : Setup) where
  stA      : FgKeyInd1KeyActiveSimState S
  roTree   : AvlTree
  roCache  : List (Bytes × DRKey)
  fgSessL  : List FgPatchEntry
  advCands : List Bytes
  U        : Bytes
  V        : Bytes
  Up       : Bytes

/-- Exact 16-field runtime `FVal` representation of `GdhVMState S` (AVL `roTree` at index `9`). -/
@[expose] def gdhVMStateToFVal {S : Setup} (vs : GdhVMState S) : FVal :=
  let sim := vs.stA.st1.sim
  let base := sim.base
  .tuple [
    .bool base.secb,
    .list (base.principals.map fun p => prinEntryToFVal p.1 p.2),
    .list (base.spkBundles.map fun p => spkEntryToFVal p.1 p.2),
    .list (base.opkEntries.map fun p => opkEntryToFVal p.1 p.2),
    .list (base.sessions.map initSessToFVal),
    .list (base.respSessions.map respSessToFVal),
    .list (base.usedRecvOPK.map tripleToFVal),
    .list (base.usedRecvNoOPK.map tripleToFVal),
    .list (base.seenKyberBaseKeys.map seenKyberToFVal),
    vs.roTree.toFVal,
    .list (sim.advKeyPows.map bytesPairToFVal),
    .list (sim.fgL.map fgPatchEntryToFVal),
    .list (vs.fgSessL.map fgPatchEntryToFVal),
    .list (vs.advCands.map FVal.bytes),
    .tuple [.nat base.principals.length, .nat base.spkBundles.length,
      .nat base.opkEntries.length, .nat base.sessions.length,
      .nat vs.stA.sendOpkCnt, .nat vs.stA.st1.sigBudget,
      optToFVal FVal.nat vs.stA.resolvedPrin?],
    .tuple [.bytes vs.U, .bytes vs.V, .bytes vs.Up] ]

/-! ## 3. Resource & Structural State Invariants (`GdhVMInv` / `GdhVMStructInv`) -/

/-- Coupling & resource invariant preserved across all `gdhFProg` transitions. -/
structure GdhVMInv (S : Setup) (mOn mOff maxB : Nat) (vs : GdhVMState S) : Prop where
  maxBGe      : 2 ^ 17 ≤ maxB
  roWf        : vs.roTree.wf
  roSync      : ∀ k, vs.roTree.lookup k =
    (vs.roCache.find? fun p => p.1 == k).map fun p => drKeyToFVal p.2
  roSize      : vs.roTree.size ≤ mOff
  roAllKV     : vs.roTree.AllKV fun k v => k.length ≤ maxB ∧
    ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32
  oneKey      : ∀ p ∈ vs.stA.st1.sim.base.principals,
    p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk
  prinKeys    : (vs.stA.st1.sim.base.principals.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.stA.st1.sim.base.principals, p.1 < S.N_id
  spkKeys     : (vs.stA.st1.sim.base.spkBundles.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.stA.st1.sim.base.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv
  opkKeys     : (vs.stA.st1.sim.base.opkEntries.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.stA.st1.sim.base.opkEntries, p.1.1 < S.N_id ∧ p.1.2.1 < S.N_recv ∧ p.1.2.2 < S.N_opk
  sessKeys    : (vs.stA.st1.sim.base.sessions.map fun x => x.sid).Nodup ∧
    ∀ s ∈ vs.stA.st1.sim.base.sessions,
      match s.sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False
  respKeys    : (vs.stA.st1.sim.base.respSessions.map fun x => x.sid).Nodup ∧
    ∀ r ∈ vs.stA.st1.sim.base.respSessions,
      match r.sid with | .recvOPK _ _ _ | .recvNoOPK _ _ _ => True | _ => False
  prinLen     : vs.stA.st1.sim.base.principals.length ≤ mOn
  spkLen      : vs.stA.st1.sim.base.spkBundles.length ≤ mOn
  opkLen      : vs.stA.st1.sim.base.opkEntries.length ≤ mOn
  sessSumLen  : vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length ≤ mOn
  usedOpkLen  : vs.stA.st1.sim.base.usedRecvOPK.length ≤ mOn
  usedNoLen   : vs.stA.st1.sim.base.usedRecvNoOPK.length ≤ mOn
  seenLen     : vs.stA.st1.sim.base.seenKyberBaseKeys.length ≤ mOn
  advPowsLen  : vs.stA.st1.sim.advKeyPows.length ≤ mOn
  fgSessLen   : vs.fgSessL.length ≤
    vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length
  fgLLen      : vs.stA.st1.sim.fgL.length ≤ mOff + vs.fgSessL.length
  advCandsLen : vs.advCands.length ≤ mOff
  sendOpkLe   : vs.stA.sendOpkCnt ≤ vs.stA.st1.sim.base.sessions.length
  sigBudgetLe : vs.stA.st1.sigBudget ≤ S.N_recv
  resolvedOk  : ∀ u, vs.stA.resolvedPrin? = some u → u < S.N_id
  usedOpkKeys : ∀ t ∈ vs.stA.st1.sim.base.usedRecvOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_opk
  usedNoKeys  : ∀ t ∈ vs.stA.st1.sim.base.usedRecvNoOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_no_opk
  seenKeys    : ∀ t ∈ vs.stA.st1.sim.base.seenKyberBaseKeys, t.1 < S.N_id
  prinBytes   : ∀ p ∈ vs.stA.st1.sim.base.principals, p.2.secIKA0.length ≤ maxB ∧ p.2.ikAPk.length ≤ maxB
  spkBytes    : ∀ p ∈ vs.stA.st1.sim.base.spkBundles,
    p.2.spkSk.length ≤ maxB ∧ p.2.spkPk.length ≤ maxB ∧
    p.2.pqspkSk.length ≤ maxB ∧ p.2.pqspkPk.length ≤ maxB
  opkBytes    : ∀ p ∈ vs.stA.st1.sim.base.opkEntries, p.2.opkSk.length ≤ maxB ∧ p.2.opkPk.length ≤ maxB
  sessBytes   : ∀ s ∈ vs.stA.st1.sim.base.sessions,
    s.peerIkPk.length ≤ maxB ∧ s.peerSpkPk.length ≤ maxB ∧
    (∀ pk, s.peerOpkPk? = some pk → pk.length ≤ maxB) ∧ s.peerPqspkPk.length ≤ maxB ∧
    s.hdr.ikAPk.length ≤ maxB ∧ s.hdr.ekAPk.length ≤ maxB ∧ s.hdr.kemCt.length ≤ maxB ∧
    s.drKeyReal.rootKey.length ≤ maxB ∧ s.drKeyReal.chainKey.length ≤ maxB ∧ s.drKeyReal.pqrKey.length ≤ maxB ∧
    s.drKeyRand.rootKey.length ≤ maxB ∧ s.drKeyRand.chainKey.length ≤ maxB ∧ s.drKeyRand.pqrKey.length ≤ maxB
  respBytes   : ∀ r ∈ vs.stA.st1.sim.base.respSessions,
    r.respIkPk.length ≤ maxB ∧ r.spkPk.length ≤ maxB ∧
    (∀ pk, r.opkPk? = some pk → pk.length ≤ maxB) ∧ r.pqspkPk.length ≤ maxB ∧
    r.hdr.ikAPk.length ≤ maxB ∧ r.hdr.ekAPk.length ≤ maxB ∧ r.hdr.kemCt.length ≤ maxB ∧
    r.drKeyReal.rootKey.length ≤ maxB ∧ r.drKeyReal.chainKey.length ≤ maxB ∧ r.drKeyReal.pqrKey.length ≤ maxB ∧
    r.drKeyRand.rootKey.length ≤ maxB ∧ r.drKeyRand.chainKey.length ≤ maxB ∧ r.drKeyRand.pqrKey.length ≤ maxB
  seenBytes   : ∀ t ∈ vs.stA.st1.sim.base.seenKyberBaseKeys, t.2.2.2.length ≤ maxB
  advPowsBytes : ∀ p ∈ vs.stA.st1.sim.advKeyPows, p.1.length ≤ maxB ∧ p.2.length ≤ maxB
  fgLBytes    : ∀ e ∈ vs.stA.st1.sim.fgL, fgEntryBytesLe maxB e
  fgSessBytes : ∀ e ∈ vs.fgSessL, fgEntryBytesLe maxB e
  advCandsBytes : ∀ z ∈ vs.advCands, z.length ≤ 32
  uvBytes     : vs.U.length ≤ maxB ∧ vs.V.length ≤ maxB ∧ vs.Up.length ≤ maxB

/-- `maxB`-free structural subset of `GdhVMInv`, preserved unconditionally (no `ShortAnsAt`). -/
structure GdhVMStructInv (S : Setup) (mOn mOff : Nat) (vs : GdhVMState S) : Prop where
  roWf        : vs.roTree.wf
  roSync      : ∀ k, vs.roTree.lookup k =
    (vs.roCache.find? fun p => p.1 == k).map fun p => drKeyToFVal p.2
  roSize      : vs.roTree.size ≤ mOff
  roAllDRKey  : vs.roTree.AllKV fun _ v =>
    ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32
  oneKey      : ∀ p ∈ vs.stA.st1.sim.base.principals,
    p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk
  prinKeys    : (vs.stA.st1.sim.base.principals.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.stA.st1.sim.base.principals, p.1 < S.N_id
  spkKeys     : (vs.stA.st1.sim.base.spkBundles.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.stA.st1.sim.base.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv
  opkKeys     : (vs.stA.st1.sim.base.opkEntries.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.stA.st1.sim.base.opkEntries, p.1.1 < S.N_id ∧ p.1.2.1 < S.N_recv ∧ p.1.2.2 < S.N_opk
  sessKeys    : (vs.stA.st1.sim.base.sessions.map fun x => x.sid).Nodup ∧
    ∀ s ∈ vs.stA.st1.sim.base.sessions,
      match s.sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False
  respKeys    : (vs.stA.st1.sim.base.respSessions.map fun x => x.sid).Nodup ∧
    ∀ r ∈ vs.stA.st1.sim.base.respSessions,
      match r.sid with | .recvOPK _ _ _ | .recvNoOPK _ _ _ => True | _ => False
  prinLen     : vs.stA.st1.sim.base.principals.length ≤ mOn
  spkLen      : vs.stA.st1.sim.base.spkBundles.length ≤ mOn
  opkLen      : vs.stA.st1.sim.base.opkEntries.length ≤ mOn
  sessSumLen  : vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length ≤ mOn
  usedOpkLen  : vs.stA.st1.sim.base.usedRecvOPK.length ≤ mOn
  usedNoLen   : vs.stA.st1.sim.base.usedRecvNoOPK.length ≤ mOn
  seenLen     : vs.stA.st1.sim.base.seenKyberBaseKeys.length ≤ mOn
  advPowsLen  : vs.stA.st1.sim.advKeyPows.length ≤ mOn
  fgSessLen   : vs.fgSessL.length ≤
    vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length
  fgLLen      : vs.stA.st1.sim.fgL.length ≤ mOff + vs.fgSessL.length
  advCandsLen : vs.advCands.length ≤ mOff
  sendOpkLe   : vs.stA.sendOpkCnt ≤ vs.stA.st1.sim.base.sessions.length
  sigBudgetLe : vs.stA.st1.sigBudget ≤ S.N_recv
  resolvedOk  : ∀ u, vs.stA.resolvedPrin? = some u → u < S.N_id
  usedOpkKeys : ∀ t ∈ vs.stA.st1.sim.base.usedRecvOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_opk
  usedNoKeys  : ∀ t ∈ vs.stA.st1.sim.base.usedRecvNoOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_no_opk
  seenKeys    : ∀ t ∈ vs.stA.st1.sim.base.seenKyberBaseKeys, t.1 < S.N_id
  fgLDkLen    : ∀ e ∈ vs.stA.st1.sim.fgL,
    e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32
  fgSessDkLen : ∀ e ∈ vs.fgSessL,
    e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32
  advCandsBytes : ∀ z ∈ vs.advCands, z.length ≤ 32

theorem GdhVMInv.toStruct {S : Setup} {mOn mOff maxB : Nat} {vs : GdhVMState S}
    (h : GdhVMInv S mOn mOff maxB vs) : GdhVMStructInv S mOn mOff vs :=
  ⟨h.roWf, h.roSync, h.roSize, h.roAllKV.mono fun _ _ hkv => hkv.2, h.oneKey,
   h.prinKeys, h.spkKeys, h.opkKeys, h.sessKeys, h.respKeys,
   h.prinLen, h.spkLen, h.opkLen, h.sessSumLen, h.usedOpkLen, h.usedNoLen,
   h.seenLen, h.advPowsLen, h.fgSessLen, h.fgLLen, h.advCandsLen,
   h.sendOpkLe, h.sigBudgetLe, h.resolvedOk, h.usedOpkKeys, h.usedNoKeys, h.seenKeys,
   fun e he => let ⟨_, _, _, _, _, h1, h2, h3⟩ := h.fgLBytes e he; ⟨h1, h2, h3⟩,
   fun e he => let ⟨_, _, _, _, _, h1, h2, h3⟩ := h.fgSessBytes e he; ⟨h1, h2, h3⟩,
   h.advCandsBytes⟩

theorem GdhVMStructInv.mono {S : Setup} {mOn mOn' mOff mOff' : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) (hOn : mOn ≤ mOn') (hOff : mOff ≤ mOff') :
    GdhVMStructInv S mOn' mOff' vs :=
  { h with
    roSize := Nat.le_trans h.roSize hOff, prinLen := Nat.le_trans h.prinLen hOn,
    spkLen := Nat.le_trans h.spkLen hOn, opkLen := Nat.le_trans h.opkLen hOn,
    sessSumLen := Nat.le_trans h.sessSumLen hOn, usedOpkLen := Nat.le_trans h.usedOpkLen hOn,
    usedNoLen := Nat.le_trans h.usedNoLen hOn, seenLen := Nat.le_trans h.seenLen hOn,
    advPowsLen := Nat.le_trans h.advPowsLen hOn,
    fgLLen := Nat.le_trans h.fgLLen (Nat.add_le_add_right hOff _),
    advCandsLen := Nat.le_trans h.advCandsLen hOff }

theorem GdhVMInv.mono {S : Setup} {mOn mOn' mOff mOff' maxB : Nat} {vs : GdhVMState S}
    (h : GdhVMInv S mOn mOff maxB vs) (hOn : mOn ≤ mOn') (hOff : mOff ≤ mOff') :
    GdhVMInv S mOn' mOff' maxB vs :=
  { h with
    roSize := Nat.le_trans h.roSize hOff, prinLen := Nat.le_trans h.prinLen hOn,
    spkLen := Nat.le_trans h.spkLen hOn, opkLen := Nat.le_trans h.opkLen hOn,
    sessSumLen := Nat.le_trans h.sessSumLen hOn, usedOpkLen := Nat.le_trans h.usedOpkLen hOn,
    usedNoLen := Nat.le_trans h.usedNoLen hOn, seenLen := Nat.le_trans h.seenLen hOn,
    advPowsLen := Nat.le_trans h.advPowsLen hOn,
    fgLLen := Nat.le_trans h.fgLLen (Nat.add_le_add_right hOff _),
    advCandsLen := Nat.le_trans h.advCandsLen hOff }

theorem GdhVMStructInv.sessLen {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.sessions.length ≤ mOn :=
  Nat.le_trans (Nat.le_add_right _ _) h.sessSumLen

theorem GdhVMStructInv.respLen {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.respSessions.length ≤ mOn :=
  Nat.le_trans (Nat.le_add_left _ _) h.sessSumLen

private def dummyShcrState {S : Setup} (vs : GdhVMState S) : ShcrVMState S :=
  { hst := { base := { vs.stA.st1.sim.base with roCache := [], advKeys := [] },
             targetPk := [], targetSk := [], recvKemRecs := [], sendCount := 0 },
    roTree := .empty, chosenPk := [], paused? := none, chalSs := [], chalCt := [] }

private theorem GdhVMStructInv.toDummyShcr {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : ShcrVMStructInv S mOn mOff (dummyShcrState vs) :=
  ⟨AvlTree.empty_wf, fun _ => rfl, Nat.zero_le _, trivial,
   h.oneKey, h.prinKeys, h.spkKeys, h.opkKeys, h.sessKeys, h.respKeys,
   h.prinLen, h.spkLen, h.opkLen, h.sessLen, h.respLen, h.usedOpkLen, h.usedNoLen,
   h.seenLen, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   h.usedOpkKeys, h.usedNoKeys, h.seenKeys, fun _ hp => nomatch hp⟩

theorem GdhVMStructInv.prin_len_le_N_id {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.principals.length ≤ S.N_id :=
  let ⟨_, hInv⟩ := h.toDummyShcr.exists_inv; hInv.prin_len_le_N_id
theorem GdhVMStructInv.spk_len_le_N_spk_tot {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.spkBundles.length ≤ S.N_spk_tot :=
  let ⟨_, hInv⟩ := h.toDummyShcr.exists_inv; hInv.spk_len_le_N_spk_tot
theorem GdhVMStructInv.opk_len_le_N_opk_tot {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.opkEntries.length ≤ S.N_opk_tot :=
  let ⟨_, hInv⟩ := h.toDummyShcr.exists_inv; hInv.opk_len_le_N_opk_tot
theorem GdhVMStructInv.sess_len_le_N_send_tot {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.sessions.length ≤ S.N_send_tot :=
  let ⟨_, hInv⟩ := h.toDummyShcr.exists_inv; hInv.sess_len_le_N_send_tot
theorem GdhVMStructInv.resp_len_le_N_recv_tot {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.respSessions.length ≤ S.N_recv_tot :=
  let ⟨_, hInv⟩ := h.toDummyShcr.exists_inv; hInv.resp_len_le_N_recv_tot
theorem GdhVMStructInv.prin_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.principals.length ≤ S.N_dh :=
  h.toDummyShcr.prin_len_le_N_dh
theorem GdhVMStructInv.spk_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.spkBundles.length ≤ S.N_dh :=
  h.toDummyShcr.spk_len_le_N_dh
theorem GdhVMStructInv.opk_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.opkEntries.length ≤ S.N_dh :=
  h.toDummyShcr.opk_len_le_N_dh
theorem GdhVMStructInv.sess_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.sessions.length ≤ S.N_dh :=
  h.toDummyShcr.sess_len_le_N_dh
theorem GdhVMStructInv.resp_len_le_N_sess_tot {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.stA.st1.sim.base.respSessions.length ≤ S.N_sess_tot :=
  h.toDummyShcr.resp_len_le_N_sess_tot
theorem GdhVMStructInv.sessSum_le_N_sess_tot {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) :
    vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length ≤ S.N_sess_tot :=
  Nat.add_le_add h.sess_len_le_N_send_tot h.resp_len_le_N_recv_tot
theorem GdhVMStructInv.fgSess_len_le_N_sess_tot {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.fgSessL.length ≤ S.N_sess_tot :=
  Nat.le_trans h.fgSessLen h.sessSum_le_N_sess_tot
theorem GdhVMStructInv.fgSess_len_le_mOn {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.fgSessL.length ≤ mOn :=
  Nat.le_trans h.fgSessLen h.sessSumLen

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases hb : b = 0
  · subst hb; rw [Nat.le_zero.mp h]
  · by_cases ha : a = 0
    · subst ha; exact Nat.zero_le _
    · exact (Nat.le_log2 hb).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

theorem GdhVMStructInv.roHeight_le {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : vs.roTree.height ≤ 2 * Nat.log2 (mOff + 1) + 1 := by
  have h1 := AvlTree.height_bound h.roWf
  have h2 := nat_log2_mono (Nat.add_le_add_right h.roSize 1)
  exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 1)

theorem GdhVMInv.roHeight_le {S : Setup} {mOn mOff maxB : Nat} {vs : GdhVMState S}
    (h : GdhVMInv S mOn mOff maxB vs) : vs.roTree.height ≤ 2 * Nat.log2 (mOff + 1) + 1 :=
  h.toStruct.roHeight_le

theorem PartnerFields.ofInit_bytesLe_gdh {S : Setup} {mOn mOff maxB : Nat} {vs : GdhVMState S}
    (hInv : GdhVMInv S mOn mOff maxB vs) {s : KeyIndInitiatorEntry S}
    (hs : s ∈ vs.stA.st1.sim.base.sessions) : (PartnerFields.ofInit s).bytesLe maxB := by
  rcases hInv.sessBytes s hs with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem PartnerFields.ofResp_bytesLe_gdh {S : Setup} {mOn mOff maxB : Nat} {vs : GdhVMState S}
    (hInv : GdhVMInv S mOn mOff maxB vs) {r : KeyIndRespEntry S}
    (hr : r ∈ vs.stA.st1.sim.base.respSessions) : (PartnerFields.ofResp r).bytesLe maxB := by
  rcases hInv.respBytes r hr with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem allKV_and {P Q : Bytes → FVal → Prop} :
    ∀ {t : AvlTree}, t.AllKV P → t.AllKV Q → t.AllKV (fun k v => P k v ∧ Q k v)
  | .empty, _, _ => trivial
  | .node _ _ _ _ _, ⟨hp, hl, hr⟩, ⟨hq, hl2, hr2⟩ => ⟨⟨hp, hq⟩, allKV_and hl hl2, allKV_and hr hr2⟩

private def treeMaxKeyLen : AvlTree → Nat
  | .empty => 0
  | .node k _ _ l r => max k.length (max (treeMaxKeyLen l) (treeMaxKeyLen r))

private theorem tree_allKV_key_le : ∀ t : AvlTree, t.AllKV fun k _ => k.length ≤ treeMaxKeyLen t
  | .empty => trivial
  | .node _ _ _ l r =>
      ⟨Nat.le_max_left _ _,
       (tree_allKV_key_le l).mono fun _ _ h =>
         Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
       (tree_allKV_key_le r).mono fun _ _ h =>
         Nat.le_trans h (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩

private def listMax {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (f x) (listMax f xs)

private theorem listMax_ge {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x ≤ listMax f xs
  | [], _, h => nomatch h
  | y :: ys, x, h => by
      cases h with
      | head => exact Nat.le_max_left _ _
      | tail _ hm => exact Nat.le_trans (listMax_ge f ys x hm) (Nat.le_max_right _ _)

private def posMaxLen : FgPoS → Nat
  | .secret z _ => z.length
  | .pair a b c d => max (max a.length b.length) (max c.length d.length)

private theorem fgPoSBytesLe_of_ge {B : Nat} : ∀ p : FgPoS, posMaxLen p ≤ B → fgPoSBytesLe B p
  | .secret _ _, h => h
  | .pair _ _ _ _, h =>
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) h),
       Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) h),
       Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) h),
       Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h)⟩

private def entryMaxLen (e : FgPatchEntry) : Nat :=
  max (max (posMaxLen e.pos1) (posMaxLen e.pos2))
    (max (posMaxLen e.pos3) (max (match e.pos4? with | none => 0 | some p => posMaxLen p) e.ss.length))

private theorem fgEntryBytesLe_of_ge {B : Nat} {e : FgPatchEntry} (hB : entryMaxLen e ≤ B)
    (hDk : e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32) :
    fgEntryBytesLe B e := by
  have h12 : max (posMaxLen e.pos1) (posMaxLen e.pos2) ≤ B := Nat.le_trans (Nat.le_max_left _ _) hB
  have h34s : max (posMaxLen e.pos3) (max (match e.pos4? with | none => 0 | some p => posMaxLen p) e.ss.length) ≤ B :=
    Nat.le_trans (Nat.le_max_right _ _) hB
  have h4s : max (match e.pos4? with | none => 0 | some p => posMaxLen p) e.ss.length ≤ B :=
    Nat.le_trans (Nat.le_max_right _ _) h34s
  refine ⟨fgPoSBytesLe_of_ge _ (Nat.le_trans (Nat.le_max_left _ _) h12),
    fgPoSBytesLe_of_ge _ (Nat.le_trans (Nat.le_max_right _ _) h12),
    fgPoSBytesLe_of_ge _ (Nat.le_trans (Nat.le_max_left _ _) h34s),
    fun p hp => fgPoSBytesLe_of_ge p (by
      have h4 := Nat.le_trans (Nat.le_max_left _ _) h4s; rw [hp] at h4; exact h4),
    Nat.le_trans (Nat.le_max_right _ _) h4s, hDk.1, hDk.2.1, hDk.2.2⟩

private def initMaxLen {S : Setup} (s : KeyIndInitiatorEntry S) : Nat :=
  max (max (max s.peerIkPk.length s.peerSpkPk.length)
           (max (match s.peerOpkPk? with | none => 0 | some pk => pk.length) s.peerPqspkPk.length))
      (max (max s.hdr.ikAPk.length (max s.hdr.ekAPk.length s.hdr.kemCt.length))
           (max (max s.drKeyReal.rootKey.length (max s.drKeyReal.chainKey.length s.drKeyReal.pqrKey.length))
                (max s.drKeyRand.rootKey.length (max s.drKeyRand.chainKey.length s.drKeyRand.pqrKey.length))))

private def respMaxLen {S : Setup} (r : KeyIndRespEntry S) : Nat :=
  max (max (max r.respIkPk.length r.spkPk.length)
           (max (match r.opkPk? with | none => 0 | some pk => pk.length) r.pqspkPk.length))
      (max (max r.hdr.ikAPk.length (max r.hdr.ekAPk.length r.hdr.kemCt.length))
           (max (max r.drKeyReal.rootKey.length (max r.drKeyReal.chainKey.length r.drKeyReal.pqrKey.length))
                (max r.drKeyRand.rootKey.length (max r.drKeyRand.chainKey.length r.drKeyRand.pqrKey.length))))

private theorem max_13_le {a1 a2 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 B : Nat} {opk? : Option Bytes}
    (hM : max (max (max a1 a2) (max (match opk? with | none => 0 | some pk => pk.length) a4))
              (max (max a5 (max a6 a7)) (max (max a8 (max a9 a10)) (max a11 (max a12 a13)))) ≤ B) :
    a1 ≤ B ∧ a2 ≤ B ∧ (∀ pk, opk? = some pk → pk.length ≤ B) ∧ a4 ≤ B ∧
    a5 ≤ B ∧ a6 ≤ B ∧ a7 ≤ B ∧ a8 ≤ B ∧ a9 ≤ B ∧ a10 ≤ B ∧ a11 ≤ B ∧ a12 ≤ B ∧ a13 ≤ B := by
  have hL := Nat.le_trans (Nat.le_max_left _ _) hM
  have hR := Nat.le_trans (Nat.le_max_right _ _) hM
  have hLL := Nat.le_trans (Nat.le_max_left _ _) hL
  have hLR := Nat.le_trans (Nat.le_max_right _ _) hL
  have hRL := Nat.le_trans (Nat.le_max_left _ _) hR
  have hRR := Nat.le_trans (Nat.le_max_right _ _) hR
  have hRRL := Nat.le_trans (Nat.le_max_left _ _) hRR
  have hRRR := Nat.le_trans (Nat.le_max_right _ _) hRR
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) hLL, Nat.le_trans (Nat.le_max_right _ _) hLL,
    fun pk hpk => by have h0 := Nat.le_trans (Nat.le_max_left _ _) hLR; rw [hpk] at h0; exact h0,
    Nat.le_trans (Nat.le_max_right _ _) hLR,
    Nat.le_trans (Nat.le_max_left _ _) hRL,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hRL),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hRL),
    Nat.le_trans (Nat.le_max_left _ _) hRRL,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hRRL),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hRRL),
    Nat.le_trans (Nat.le_max_left _ _) hRRR,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hRRR),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hRRR)⟩

theorem GdhVMStructInv.exists_inv {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (h : GdhVMStructInv S mOn mOff vs) : ∃ maxB, GdhVMInv S mOn mOff maxB vs := by
  let sim := vs.stA.st1.sim
  let base := sim.base
  let b1 := max (2 ^ 17) (max (treeMaxKeyLen vs.roTree)
    (max (listMax (fun p => max p.2.secIKA0.length p.2.ikAPk.length) base.principals)
         (listMax (fun p => max (max p.2.spkSk.length p.2.spkPk.length)
                                (max p.2.pqspkSk.length p.2.pqspkPk.length)) base.spkBundles)))
  let b2 := max (listMax (fun p => max p.2.opkSk.length p.2.opkPk.length) base.opkEntries)
    (max (listMax initMaxLen base.sessions)
         (max (listMax respMaxLen base.respSessions)
              (listMax (fun t => t.2.2.2.length) base.seenKyberBaseKeys)))
  let b3 := max (listMax (fun p => max p.1.length p.2.length) sim.advKeyPows)
    (max (listMax entryMaxLen sim.fgL)
         (max (listMax entryMaxLen vs.fgSessL)
              (max vs.U.length (max vs.V.length vs.Up.length))))
  let maxB := max b1 (max b2 b3)
  have hb1 : b1 ≤ maxB := Nat.le_max_left _ _
  have hb2 : b2 ≤ maxB := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hb3 : b3 ≤ maxB := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hRoK := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hb1)
  have hPrinM := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hb1))
  have hSpkM := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hb1))
  have hOpkM := Nat.le_trans (Nat.le_max_left _ _) hb2
  have hSessM := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hb2)
  have hRespM := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hb2))
  have hSeenM := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hb2))
  have hAdvM := Nat.le_trans (Nat.le_max_left _ _) hb3
  have hFgLM := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hb3)
  have hFgSM := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hb3))
  have hUVM := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hb3))
  refine ⟨maxB, Nat.le_trans (Nat.le_max_left _ _) hb1, h.roWf, h.roSync, h.roSize,
    allKV_and ((tree_allKV_key_le vs.roTree).mono fun _ _ hk => Nat.le_trans hk hRoK) h.roAllDRKey,
    h.oneKey, h.prinKeys, h.spkKeys, h.opkKeys, h.sessKeys, h.respKeys,
    h.prinLen, h.spkLen, h.opkLen, h.sessSumLen, h.usedOpkLen, h.usedNoLen,
    h.seenLen, h.advPowsLen, h.fgSessLen, h.fgLLen, h.advCandsLen,
    h.sendOpkLe, h.sigBudgetLe, h.resolvedOk, h.usedOpkKeys, h.usedNoKeys, h.seenKeys,
    fun p hp => let hM := Nat.le_trans (listMax_ge _ base.principals p hp) hPrinM
      ⟨Nat.le_trans (Nat.le_max_left _ _) hM, Nat.le_trans (Nat.le_max_right _ _) hM⟩,
    fun p hp => let hM := Nat.le_trans (listMax_ge _ base.spkBundles p hp) hSpkM
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hM),
       Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hM),
       Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hM),
       Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hM)⟩,
    fun p hp => let hM := Nat.le_trans (listMax_ge _ base.opkEntries p hp) hOpkM
      ⟨Nat.le_trans (Nat.le_max_left _ _) hM, Nat.le_trans (Nat.le_max_right _ _) hM⟩,
    fun s hs => max_13_le (Nat.le_trans (listMax_ge initMaxLen base.sessions s hs) hSessM),
    fun r hr => max_13_le (Nat.le_trans (listMax_ge respMaxLen base.respSessions r hr) hRespM),
    fun t ht => Nat.le_trans (listMax_ge (fun t => t.2.2.2.length) base.seenKyberBaseKeys t ht) hSeenM,
    fun p hp => let hM := Nat.le_trans (listMax_ge _ sim.advKeyPows p hp) hAdvM
      ⟨Nat.le_trans (Nat.le_max_left _ _) hM, Nat.le_trans (Nat.le_max_right _ _) hM⟩,
    fun e he => fgEntryBytesLe_of_ge (Nat.le_trans (listMax_ge entryMaxLen sim.fgL e he) hFgLM) (h.fgLDkLen e he),
    fun e he => fgEntryBytesLe_of_ge (Nat.le_trans (listMax_ge entryMaxLen vs.fgSessL e he) hFgSM) (h.fgSessDkLen e he),
    h.advCandsBytes,
    ⟨Nat.le_trans (Nat.le_max_left _ _) hUVM,
     Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hUVM),
     Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hUVM)⟩⟩

/-! ## 4. Word-Width (`fitsW`) Preservation for `GdhVMState` -/

private theorem fits_of_le {w a b : Nat} (hle : a ≤ b) (hb : Fits w b) : Fits w a :=
  Nat.lt_of_le_of_lt hle hb

private theorem fits_of_le32 {w n : Nat} (hw : 64 ≤ w) (hn : n ≤ 2 ^ 32) : Fits w n :=
  Nat.lt_of_le_of_lt hn
    (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right Nat.one_lt_two (by decide))
      (Nat.pow_le_pow_right Nat.zero_lt_two hw))

private theorem fits_small {w n : Nat} (hw : 64 ≤ w) (hn : n ≤ 256) : Fits w n :=
  fits_of_le32 hw (Nat.le_trans hn (Nat.le_of_ble_eq_true rfl))

theorem fgPoSToFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB) :
    ∀ {p : FgPoS}, fgPoSBytesLe maxB p → (fgPoSToFVal p).fitsW w
  | .secret _ _, hz =>
      ⟨fits_small hw (n := 0) (by decide), fits_small hw (n := 2) (by decide),
       fits_of_le hz hB, trivial, trivial⟩
  | .pair _ _ _ _, ⟨ha, hb, hc, hd⟩ =>
      ⟨fits_small hw (n := 1) (by decide), fits_small hw (n := 4) (by decide),
       fits_of_le ha hB, fits_of_le hb hB, fits_of_le hc hB, fits_of_le hd hB, trivial⟩

theorem fgPatchEntryToFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB) (h32 : 32 ≤ maxB)
    {e : FgPatchEntry} (he : fgEntryBytesLe maxB e) :
    (fgPatchEntryToFVal e).fitsW w := by
  rcases he with ⟨h1, h2, h3, h4, hss, hd1, hd2, hd3⟩
  refine ⟨fits_small hw (n := 6) (by decide), fgPoSToFVal_fitsW hw hB h1, fgPoSToFVal_fitsW hw hB h2,
    fgPoSToFVal_fitsW hw hB h3, ?_, fits_of_le hss hB,
    drKeyToFVal_fitsW hw hB (by rw [hd1]; exact h32) (by rw [hd2]; exact h32) (by rw [hd3]; exact h32),
    trivial⟩
  cases h4e : e.pos4? with
  | none => exact ⟨fits_small hw (n := 0) (by decide), trivial⟩
  | some p => exact ⟨fits_small hw (n := 1) (by decide), fgPoSToFVal_fitsW hw hB (h4 p h4e)⟩

private theorem tree_height_le_size : ∀ {t : AvlTree}, t.wf → t.height ≤ t.size
  | .empty, _ => Nat.le_refl 0
  | .node _ _ _ l r, ⟨hl, hr, _, _, hh, _, _⟩ => by
      rw [hh]; simp only [AvlTree.size]
      have hM : max l.height r.height ≤ l.size + r.size :=
        Nat.max_le.mpr ⟨Nat.le_trans (tree_height_le_size hl) (Nat.le_add_right _ _),
          Nat.le_trans (tree_height_le_size hr) (Nat.le_add_left _ _)⟩
      rw [Nat.add_assoc]; exact Nat.add_le_add_left hM 1

theorem gdhVMStateToFVal_fitsW {S : Setup} {mOn mOff maxB w : Nat} {vs : GdhVMState S}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hB : Fits w maxB) (hM : Fits w (mOn + mOff + 1))
    (hInv : GdhVMInv S mOn mOff maxB vs) : (gdhVMStateToFVal vs).fitsW w := by
  have h32B : 32 ≤ maxB := Nat.le_trans (Nat.le_of_ble_eq_true rfl : 32 ≤ 2 ^ 17) hInv.maxBGe
  have hOn : Fits w mOn := fits_of_le (Nat.le_trans (Nat.le_add_right mOn mOff) (Nat.le_succ _)) hM
  have hOff : Fits w mOff := fits_of_le (Nat.le_trans (Nat.le_add_left mOff mOn) (Nat.le_succ _)) hM
  have hList : ∀ {α : Type} {xs : List α} {f : α → FVal},
      (∀ x ∈ xs, (f x).fitsW w) → (FVal.list (xs.map f)).fitsW w := fun h =>
    (FVal.fitsWList_iff w _).mpr fun v hv => by
      rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; exact h x hx
  have hSm : ∀ n, n ≤ 256 → Fits w n := fun _ hn => fits_small hw hn
  have hAvlHt : vs.roTree.height ≤ mOff := Nat.le_trans (tree_height_le_size hInv.roWf) hInv.roSize
  refine ⟨hSm 16 (by decide), trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact hList fun p hp =>
      ⟨hSm 4 (by decide), fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.prinKeys.2 p hp) hS.1)),
       fits_of_le (hInv.prinBytes p hp).1 hB, fits_of_le (hInv.prinBytes p hp).2 hB, trivial, trivial⟩
  · exact hList fun p hp =>
      ⟨hSm 6 (by decide), fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.spkKeys.2 p hp).1 hS.1)),
       fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.spkKeys.2 p hp).2 hS.2.1)),
       fits_of_le (hInv.spkBytes p hp).1 hB, fits_of_le (hInv.spkBytes p hp).2.1 hB,
       fits_of_le (hInv.spkBytes p hp).2.2.1 hB, fits_of_le (hInv.spkBytes p hp).2.2.2 hB, trivial⟩
  · exact hList fun p hp =>
      ⟨hSm 6 (by decide), fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.opkKeys.2 p hp).1 hS.1)),
       fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.opkKeys.2 p hp).2.1 hS.2.1)),
       fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.opkKeys.2 p hp).2.2 hS.2.2.1)),
       fits_of_le (hInv.opkBytes p hp).1 hB, fits_of_le (hInv.opkBytes p hp).2 hB, trivial, trivial⟩
  · exact hList fun s hs => by
      rcases hInv.sessBytes s hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      refine ⟨hSm 13 (by decide), sessionIdToFVal_fitsW hw hS s.sid, fits_of_le h1 hB,
        fits_of_le h2 hB, ?_, fits_of_le h4 hB, fits_of_le h5 hB, fits_of_le h6 hB,
        fits_of_le h7 hB, trivial, drKeyToFVal_fitsW hw hB h8 h9 h10,
        drKeyToFVal_fitsW hw hB h11 h12 h13, trivial, trivial, trivial⟩
      cases hop : s.peerOpkPk? with
      | none => exact ⟨hSm 0 (by decide), trivial⟩
      | some pk => exact ⟨hSm 1 (by decide), fits_of_le (h3 pk hop) hB⟩
  · exact hList fun r hr => by
      rcases hInv.respBytes r hr with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      refine ⟨hSm 13 (by decide), sessionIdToFVal_fitsW hw hS r.sid, fits_of_le h1 hB,
        fits_of_le h2 hB, ?_, fits_of_le h4 hB, fits_of_le h5 hB, fits_of_le h6 hB,
        fits_of_le h7 hB, trivial, drKeyToFVal_fitsW hw hB h8 h9 h10,
        drKeyToFVal_fitsW hw hB h11 h12 h13, trivial, trivial, trivial⟩
      cases hop : r.opkPk? with
      | none => exact ⟨hSm 0 (by decide), trivial⟩
      | some pk => exact ⟨hSm 1 (by decide), fits_of_le (h3 pk hop) hB⟩
  · exact hList fun t ht =>
      ⟨hSm 3 (by decide), fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.usedOpkKeys t ht).1 hS.1)),
       fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.usedOpkKeys t ht).2.1 hS.2.1)),
       fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.usedOpkKeys t ht).2.2 hS.2.2.1)), trivial⟩
  · exact hList fun t ht =>
      ⟨hSm 3 (by decide), fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.usedNoKeys t ht).1 hS.1)),
       fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.usedNoKeys t ht).2.1 hS.2.1)),
       fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.usedNoKeys t ht).2.2 hS.2.2.2.1)), trivial⟩
  · exact hList fun t ht =>
      ⟨hSm 4 (by decide), fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.seenKeys t ht) hS.1)),
       fits_of_le32 hw (Nat.le_of_lt t.2.1.toNat_lt), fits_of_le32 hw (Nat.le_of_lt t.2.2.1.toNat_lt),
       fits_of_le (hInv.seenBytes t ht) hB, trivial⟩
  · exact AvlTree.toFVal_fitsW (hSm 5 (by decide)) hInv.roWf (fits_of_le hAvlHt hOff)
      (hInv.roAllKV.mono fun _ _ ⟨hk, dk, hdk, h1, h2, h3⟩ =>
        ⟨fits_of_le hk hB, by
          rw [hdk]
          exact drKeyToFVal_fitsW hw hB (by rw [h1]; exact h32B) (by rw [h2]; exact h32B)
            (by rw [h3]; exact h32B)⟩)
  · exact hList fun p hp =>
      ⟨hSm 2 (by decide), fits_of_le (hInv.advPowsBytes p hp).1 hB,
       fits_of_le (hInv.advPowsBytes p hp).2 hB, trivial⟩
  · exact hList fun e he => fgPatchEntryToFVal_fitsW hw hB h32B (hInv.fgLBytes e he)
  · exact hList fun e he => fgPatchEntryToFVal_fitsW hw hB h32B (hInv.fgSessBytes e he)
  · exact hList fun z hz => fits_of_le (Nat.le_trans (hInv.advCandsBytes z hz) h32B) hB
  · refine ⟨hSm 7 (by decide), fits_of_le hInv.prinLen hOn, fits_of_le hInv.spkLen hOn,
      fits_of_le hInv.opkLen hOn, fits_of_le hInv.toStruct.sessLen hOn,
      fits_of_le (Nat.le_trans hInv.sendOpkLe hInv.toStruct.sessLen) hOn,
      fits_of_le32 hw (Nat.le_trans hInv.sigBudgetLe hS.2.1), ?_, trivial⟩
    cases hrp : vs.stA.resolvedPrin? with
    | none => exact ⟨hSm 0 (by decide), trivial⟩
    | some uid =>
      exact ⟨hSm 1 (by decide), fits_of_le32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.resolvedOk uid hrp) hS.1))⟩
  · exact ⟨hSm 3 (by decide), fits_of_le hInv.uvBytes.1 hB, fits_of_le hInv.uvBytes.2.1 hB,
      fits_of_le hInv.uvBytes.2.2 hB, trivial⟩

/-! ## 5. `SigDdh` Cost Context & Oracle Wrapper Specs -/

/-- Bundled linear cost bounds for all three oracle families in `SigDdhW`. -/
structure SigDdhCostBounded
    (qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost)
    (qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost)
    (qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost)
    (cS cB cH : Nat) : Prop where
  prim : PrimCostBounded qCostPrim cS cB cH
  sig  : SigCostBounded qCostSig cS cB cH
  ddh  : DdhCostBounded qCostDdh cS cB cH

/-- Every signing-oracle answer in `support (emitSig q)` has length `≤ 2 ^ 14`. -/
@[expose] def EmitShortSig {ι : Type} {W : OracleSpec ι}
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes) : Prop :=
  ∀ (q : SigQuery) (a : Bytes), a ∈ support (emitSig q) → a.length ≤ 2 ^ 14

theorem primCostBounded_lower
    {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hC : PrimCostBounded qCostPrim cS cB cH) :
    PrimCostBounded (fun q a qc ac => { steps := 2, heap := 3 } + qCostPrim q a qc ac)
      (cS + 2) cB (cH + 3) := by
  intro q a qc ac
  rcases hC q a qc ac with ⟨hS, hB, hQ, hH⟩
  have h1 : 1 ≤ qc + ac + 1 := Nat.le_add_left 1 (qc + ac)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 2 + (qCostPrim q a qc ac).steps ≤ (cS + 2) * (qc + ac + 1)
    rw [Nat.add_mul, Nat.add_comm (cS * (qc + ac + 1))]
    exact Nat.add_le_add (Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul_left 2 h1)) hS
  · change 0 + (qCostPrim q a qc ac).bulk ≤ cB * (qc + ac + 1)
    rw [Nat.zero_add]; exact hB
  · change 0 + (qCostPrim q a qc ac).q ≤ 1
    rw [Nat.zero_add]; exact hQ
  · change 3 + (qCostPrim q a qc ac).heap ≤ (cH + 3) * (qc + ac + 1)
    rw [Nat.add_mul, Nat.add_comm (cH * (qc + ac + 1))]
    exact Nat.add_le_add (Nat.le_trans (by decide : 3 ≤ 3 * 1) (Nat.mul_le_mul_left 3 h1)) hH

theorem primSigDdhOverhead_le (q : PrimQuery) :
    (primSigDdhOverhead q).steps ≤ 32 ∧ (primSigDdhOverhead q).bulk = 0 ∧
    (primSigDdhOverhead q).q = 0 ∧ (primSigDdhOverhead q).heap ≤ 48 := by
  cases q with
  | deriveMsgKeys _ sp =>
    cases sp <;> (simp only [primSigDdhOverhead, primOverhead, FunVM.Lib.Crypto.primDeriveMsgKeysOverhead]; decide)
  | _ => simp only [primSigDdhOverhead, primOverhead]; decide

theorem sigCap_le_64 {msg : Bytes} {maxB : Nat} (hB : 2 ^ 17 ≤ maxB) (hm : msg.length ≤ maxB + 1) :
    sigQueryCap (.sign msg) + sigAnsCap (.sign msg) + 1 ≤ 64 * maxB := by
  change (9 * msg.length + 3) + ((9 * msg.length + 3) + 131072) + 1 ≤ 64 * maxB
  have h1 := Nat.add_le_add (Nat.mul_le_mul_left 18 hm)
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 131079 ≤ 2 * 2 ^ 17) (Nat.mul_le_mul_left 2 hB))
  have hL : (9 * msg.length + 3) + ((9 * msg.length + 3) + 131072) + 1 =
      18 * msg.length + 131079 := by
    rw [Nat.add_assoc (9 * msg.length) 3 131072, ← Nat.add_assoc (9 * msg.length + 3),
      Nat.add_assoc (9 * msg.length) 3 (9 * msg.length), Nat.add_comm 3 (9 * msg.length),
      ← Nat.add_assoc (9 * msg.length), ← Nat.add_mul, Nat.add_assoc (18 * msg.length),
      Nat.add_assoc (18 * msg.length)]
  rw [hL]
  refine Nat.le_trans h1 ?_
  rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm, ← Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (by decide : 18 ≤ 2 ^ 17) hB) _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right maxB (by decide))

theorem eval_primSigDdh_ok_in {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {oracleSem : OracleHandler W} {qCostPrim qCostSig qCostDdh} {cS cB cH : Nat}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (p : FProg) (fuel : Nat) (q : PrimQuery) :
    EvalOk oracleSem p fuel (primSigDdhFnOf q).body (mkCalleeEnv (primQueryArgs q)) (emitPrim q)
      (fun a e' c => e' 0 = primAnsToFVal q a ∧ a ∈ support (emitPrim q) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          primQueryCap q + primAnsCap q + 1 ≤ primCapBound maxB →
          c.steps ≤ 64 * cS * maxB + 32 ∧ c.bulk ≤ 64 * cB * maxB ∧
          c.heap ≤ 64 * cH * maxB + 48)) := by
  refine (eval_primSigDdhFn_ok hO hC.prim p fuel q).conseq rfl fun a e c h => ?_
  rcases h with ⟨h0, hSup, hq, hS, hB, hH⟩
  rcases primSigDdhOverhead_le q with ⟨hOS, _, _, hOH⟩
  refine ⟨h0, hSup, hq, fun hM hCap => ?_⟩
  have h64 : primQueryCap q + primAnsCap q + 1 ≤ 64 * _ :=
    Nat.le_trans hCap (primCapBound_le_64 hM)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Nat.le_trans hS (Nat.add_le_add hOS (Nat.mul_le_mul_left cS h64))
    rw [Nat.add_comm 32, ← Nat.mul_assoc, Nat.mul_comm cS 64] at h1; exact h1
  · have h2 := Nat.le_trans hB (Nat.mul_le_mul_left cB h64)
    rw [← Nat.mul_assoc, Nat.mul_comm cB 64] at h2; exact h2
  · have h3 := Nat.le_trans hH (Nat.add_le_add hOH (Nat.mul_le_mul_left cH h64))
    rw [Nat.add_comm 48, ← Nat.mul_assoc, Nat.mul_comm cH 64] at h3; exact h3

theorem eval_sigSign_ok_in {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {oracleSem : OracleHandler W} {qCostPrim qCostSig qCostDdh} {cS cB cH : Nat}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (p : FProg) (fuel : Nat) (msg : Bytes) :
    EvalOk oracleSem p fuel sigSignOracleFn.body (mkCalleeEnv [.bytes msg]) (emitSig (.sign msg))
      (fun sig e' c => e' 0 = .bytes sig ∧ sig ∈ support (emitSig (.sign msg)) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → msg.length ≤ maxB + 1 →
          c.steps ≤ 64 * cS * maxB + 12 ∧ c.bulk ≤ 64 * cB * maxB ∧
          c.heap ≤ 64 * cH * maxB + 20)) := by
  refine (eval_sigSignOracle_ok hO hC.sig p fuel msg).conseq rfl fun sig e c h => ?_
  rcases h with ⟨h0, hSup, hq, hS, hB, hH⟩
  refine ⟨h0, hSup, hq, fun hM hm => ?_⟩
  have h64 := sigCap_le_64 hM hm
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Nat.le_trans hS (Nat.add_le_add_left (Nat.mul_le_mul_left cS h64) 12)
    rw [Nat.add_comm 12, ← Nat.mul_assoc, Nat.mul_comm cS 64] at h1; exact h1
  · have h2 := Nat.le_trans hB (Nat.mul_le_mul_left cB h64)
    rw [← Nat.mul_assoc, Nat.mul_comm cB 64] at h2; exact h2
  · have h3 := Nat.le_trans hH (Nat.add_le_add_left (Nat.mul_le_mul_left cH h64) 20)
    rw [Nat.add_comm 20, ← Nat.mul_assoc, Nat.mul_comm cH 64] at h3; exact h3

/-! ## 6. Compact Proof Combinators (Polynomial Bounds & `EvalOk` Chaining) -/

/-- Reflected `Nat` polynomial expressions for `rfl`-checked inequalities. -/
inductive NExpr where
  | c : Nat → NExpr
  | v : Nat → NExpr
  | add : NExpr → NExpr → NExpr
  | mul : NExpr → NExpr → NExpr

instance : Add NExpr := ⟨.add⟩
instance : Mul NExpr := ⟨.mul⟩
instance {n : Nat} : OfNat NExpr n := ⟨.c n⟩
abbrev nv (i : Nat) : NExpr := .v i

@[expose] def natAt : List Nat → Nat → Nat
  | [], _ => 0 | x :: _, 0 => x | _ :: xs, i + 1 => natAt xs i

@[expose] def NExpr.eval (vs : List Nat) : NExpr → Nat
  | .c n => n | .v i => natAt vs i
  | .add a b => a.eval vs + b.eval vs | .mul a b => a.eval vs * b.eval vs

@[expose] def nmonEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && nmonEq xs ys
  | _, _ => false

@[expose] def nmonInsert (x : Nat) : List Nat → List Nat
  | [] => [x] | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: nmonInsert x ys
@[expose] def nmonMul : List Nat → List Nat → List Nat
  | [], ys => ys | x :: xs, ys => nmonInsert x (nmonMul xs ys)
@[expose] def npolyAddTerm (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => match Nat.beq c 0 with | true => [] | false => [(m, c)]
  | (m', c') :: rest => match nmonEq m m' with | true => (m', c + c') :: rest | false => (m', c') :: npolyAddTerm m c rest
@[expose] def npolyAdd : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [], q => q | (m, c) :: p, q => npolyAddTerm m c (npolyAdd p q)
@[expose] def npolyMulTerm (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => [] | (m', c') :: q => npolyAddTerm (nmonMul m m') (c * c') (npolyMulTerm m c q)
@[expose] def npolyMul : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [], _ => [] | (m, c) :: p, q => npolyAdd (npolyMulTerm m c q) (npolyMul p q)
@[expose] def NExpr.norm : NExpr → List (List Nat × Nat)
  | .c n => match Nat.beq n 0 with | true => [] | false => [([], n)]
  | .v i => [([i], 1)]
  | .add a b => npolyAdd a.norm b.norm
  | .mul a b => npolyMul a.norm b.norm
@[expose] def npolySubTerm (m : List Nat) (c : Nat) : List (List Nat × Nat) → Option (List (List Nat × Nat))
  | [] => match Nat.beq c 0 with | true => some [] | false => none
  | (m', c') :: rest =>
    match nmonEq m m' with
    | true => match Nat.ble c c' with | true => some ((m', c' - c) :: rest) | false => none
    | false => match npolySubTerm m c rest with | some r' => some ((m', c') :: r') | none => none
@[expose] def npolySubAll : List (List Nat × Nat) → List (List Nat × Nat) → Option (List (List Nat × Nat))
  | [], q => some q
  | (m, c) :: p, q => match npolySubTerm m c q with | some q' => npolySubAll p q' | none => none
@[expose] def nexprLeCheck (lhs rhs : NExpr) : Bool :=
  match npolySubAll lhs.norm rhs.norm with | some _ => true | none => false

private def nmonEval (vs : List Nat) : List Nat → Nat
  | [] => 1 | i :: is => natAt vs i * nmonEval vs is

private def npolyEval (vs : List Nat) : List (List Nat × Nat) → Nat
  | [] => 0 | (m, c) :: rest => c * nmonEval vs m + npolyEval vs rest

private theorem nmonEq_true : ∀ {a b : List Nat}, nmonEq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [nmonEq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, nmonEq_true h.2]

private theorem nmonEval_insert (vs : List Nat) (x : Nat) :
    ∀ ys, nmonEval vs (nmonInsert x ys) = natAt vs x * nmonEval vs ys
  | [] => by simp only [nmonInsert, nmonEval]
  | y :: ys => by
    unfold nmonInsert; cases Nat.ble x y
    · simp only [nmonEval, nmonEval_insert vs x ys, Nat.mul_left_comm]
    · simp only [nmonEval]

private theorem nmonEval_mul (vs : List Nat) :
    ∀ xs ys, nmonEval vs (nmonMul xs ys) = nmonEval vs xs * nmonEval vs ys
  | [], ys => by simp only [nmonMul, nmonEval, Nat.one_mul]
  | x :: xs, ys => by
    simp only [nmonMul, nmonEval_insert, nmonEval_mul vs xs ys, nmonEval, Nat.mul_assoc]

private theorem npolyEval_addTerm (vs : List Nat) (m : List Nat) (c : Nat) :
    ∀ p, npolyEval vs (npolyAddTerm m c p) = c * nmonEval vs m + npolyEval vs p
  | [] => by
    unfold npolyAddTerm; cases hc : Nat.beq c 0 with
    | true => simp only [Nat.eq_of_beq_eq_true hc, npolyEval, Nat.zero_mul, Nat.zero_add]
    | false => simp only [npolyEval, Nat.add_zero]
  | (m', c') :: rest => by
    unfold npolyAddTerm; cases hm : nmonEq m m' with
    | true => simp only [nmonEq_true hm, npolyEval, Nat.add_mul, Nat.add_assoc]
    | false => simp only [npolyEval, npolyEval_addTerm vs m c rest, Nat.add_left_comm]

private theorem npolyEval_add (vs : List Nat) :
    ∀ p q, npolyEval vs (npolyAdd p q) = npolyEval vs p + npolyEval vs q
  | [], q => by simp only [npolyAdd, npolyEval, Nat.zero_add]
  | (m, c) :: p, q => by simp only [npolyAdd, npolyEval_addTerm, npolyEval_add vs p q, npolyEval, Nat.add_assoc]

private theorem npolyEval_mulTerm (vs : List Nat) (m : List Nat) (c : Nat) :
    ∀ q, npolyEval vs (npolyMulTerm m c q) = c * nmonEval vs m * npolyEval vs q
  | [] => by simp only [npolyMulTerm, npolyEval, Nat.mul_zero]
  | (m', c') :: q => by
    simp only [npolyMulTerm, npolyEval_addTerm, npolyEval_mulTerm vs m c q, npolyEval, nmonEval_mul, Nat.mul_add]
    rw [Nat.mul_assoc c c', ← Nat.mul_assoc c' (nmonEval vs m), Nat.mul_comm c' (nmonEval vs m),
      Nat.mul_assoc (nmonEval vs m), ← Nat.mul_assoc]

private theorem npolyEval_mul (vs : List Nat) :
    ∀ p q, npolyEval vs (npolyMul p q) = npolyEval vs p * npolyEval vs q
  | [], _ => by simp only [npolyMul, npolyEval, Nat.zero_mul]
  | (m, c) :: p, q => by simp only [npolyMul, npolyEval_add, npolyEval_mulTerm, npolyEval_mul vs p q, npolyEval, Nat.add_mul]

private theorem npolyEval_norm (vs : List Nat) : ∀ e : NExpr, npolyEval vs e.norm = e.eval vs
  | .c n => by
    unfold NExpr.norm; cases hn : Nat.beq n 0 with
    | true => simp only [Nat.eq_of_beq_eq_true hn, npolyEval, NExpr.eval]
    | false => simp only [npolyEval, nmonEval, NExpr.eval, Nat.mul_one, Nat.add_zero]
  | .v i => by simp only [NExpr.norm, npolyEval, nmonEval, NExpr.eval, Nat.one_mul, Nat.mul_one, Nat.add_zero]
  | .add a b => by simp only [NExpr.norm, npolyEval_add, npolyEval_norm vs a, npolyEval_norm vs b, NExpr.eval]
  | .mul a b => by simp only [NExpr.norm, npolyEval_mul, npolyEval_norm vs a, npolyEval_norm vs b, NExpr.eval]

private theorem npolyEval_subTerm (vs : List Nat) (m : List Nat) (c : Nat) :
    ∀ {q q'}, npolySubTerm m c q = some q' → c * nmonEval vs m + npolyEval vs q' = npolyEval vs q
  | [], q', h => by
    unfold npolySubTerm at h; cases hc : Nat.beq c 0 with
    | true =>
      rw [hc] at h; cases h
      simp only [Nat.eq_of_beq_eq_true hc, npolyEval, Nat.zero_mul, Nat.zero_add]
    | false => rw [hc] at h; cases h
  | (m', c') :: rest, q', h => by
    unfold npolySubTerm at h; cases hm : nmonEq m m' with
    | true =>
      rw [hm] at h; cases hle : Nat.ble c c' with
      | true =>
        rw [hle] at h; cases h
        simp only [nmonEq_true hm, npolyEval, ← Nat.add_assoc, ← Nat.add_mul,
          Nat.add_sub_cancel' (Nat.le_of_ble_eq_true hle)]
      | false => rw [hle] at h; cases h
    | false =>
      rw [hm] at h; cases hSub : npolySubTerm m c rest with
      | none => rw [hSub] at h; cases h
      | some r' =>
        rw [hSub] at h; cases h
        simp only [npolyEval, Nat.add_left_comm (c * nmonEval vs m), npolyEval_subTerm vs m c hSub]

private theorem npolyEval_subAll (vs : List Nat) :
    ∀ {p q r}, npolySubAll p q = some r → npolyEval vs p + npolyEval vs r = npolyEval vs q
  | [], _, _, h => by cases h; simp only [npolyEval, Nat.zero_add]
  | (m, c) :: p, q, r, h => by
    unfold npolySubAll at h; cases hSub : npolySubTerm m c q with
    | none => rw [hSub] at h; cases h
    | some q' =>
      rw [hSub] at h
      simp only [npolyEval, Nat.add_assoc, npolyEval_subAll vs h, npolyEval_subTerm vs m c hSub]

theorem NExpr.le_of_check (vs : List Nat) (lhs rhs : NExpr)
    (h : nexprLeCheck lhs rhs = true := by rfl) : lhs.eval vs ≤ rhs.eval vs := by
  unfold nexprLeCheck at h; cases hSub : npolySubAll lhs.norm rhs.norm with
  | none => rw [hSub] at h; cases h
  | some r =>
    rw [← npolyEval_norm vs lhs, ← npolyEval_norm vs rhs, ← npolyEval_subAll vs hSub]
    exact Nat.le_add_right _ _

theorem NExpr.eq_of_check (vs : List Nat) (lhs rhs : NExpr)
    (h1 : nexprLeCheck lhs rhs = true := by rfl)
    (h2 : nexprLeCheck rhs lhs = true := by rfl) : lhs.eval vs = rhs.eval vs :=
  Nat.le_antisymm (NExpr.le_of_check vs lhs rhs h1) (NExpr.le_of_check vs rhs lhs h2)

theorem evalPureBlock_seq {s1 s2 : FStmt} {e0 e1 e2 : FEnv} {c1 c2 : FCost}
    (h1 : evalPureBlock s1 e0 = some (e1, c1)) (h2 : evalPureBlock s2 e1 = some (e2, c2)) :
    evalPureBlock (.seq s1 s2) e0 = some (e2, c1 + c2) := by simp only [evalPureBlock, h1, h2]
theorem evalPureBlock_bytesEq {dst a b : FVar} {ba bb : Bytes} {e : FEnv}
    (ha : e a = .bytes ba) (hb : e b = .bytes bb) :
    evalPureBlock (.bytesEq dst a b) e =
      some (Function.update e dst (.bool (decide (ba = bb))),
        { steps := 1, bulk := min ba.length bb.length, heap := 2 }) := by
  simp only [evalPureBlock, FunVM.Syntax.evalPureAtom, ha, hb]
theorem evalPureBlock_ifTrue_true {c : FVar} {sT sE : FStmt} {e e' : FEnv} {k : FCost}
    (hc : e c = .bool true) (hT : evalPureBlock sT e = some (e', k)) :
    evalPureBlock (.ifTrue c sT sE) e = some (e', { steps := 1 } + k) := by simp only [evalPureBlock, hc, hT]
theorem evalPureBlock_ifTrue_false {c : FVar} {sT sE : FStmt} {e e' : FEnv} {k : FCost}
    (hc : e c = .bool false) (hE : evalPureBlock sE e = some (e', k)) :
    evalPureBlock (.ifTrue c sT sE) e = some (e', { steps := 1 } + k) := by simp only [evalPureBlock, hc, hE]

theorem env_eq_update {e : FEnv} {v : FVar} {x : FVal} (h : e v = x) :
    e = Function.update e v x := by rw [← h, Function.update_eq_self]
theorem env_patch {e e' : FEnv} {v : FVar} {x : FVal} (he : e = e') (hv : e v = x) :
    e = Function.update e' v x := by subst he; exact env_eq_update hv

section EvalOkCombinators

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}

theorem evalOk_seq_k {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv} {α β : Type}
    {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 env comp1 post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 →
      EvalOk oracleSem p fuel s2 e1 (comp2 a) (fun b e2 c2 => post b e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env (comp1 >>= comp2) post :=
  (h1.seq h2).conseq rfl fun _ _ _ ⟨_, _, _, _, _, hp2, hc⟩ => hc ▸ hp2

theorem evalOk_seq_pure {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env env1 : FEnv} {c1 : FCost}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h1 : evalFStmt oracleSem p fuel s1 env = pure (some (env1, c1)))
    (h2 : EvalOk oracleSem p fuel s2 env1 comp (fun a e c2 => post a e (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env comp post :=
  ((EvalOk.of_evalFStmt_pure (a := ()) (post := fun _ e c => e = env1 ∧ c = c1) h1 ⟨rfl, rfl⟩).seq
    (comp2 := fun _ => comp) (post2 := fun _ _ _ a e c2 => post a e (c1 + c2))
    fun _ _ _ ⟨he, _⟩ => he ▸ h2).conseq (by simp only [pure_bind])
    fun _ _ _ ⟨_, _, _, _, ⟨_, hc1⟩, hp2, hc⟩ => hc ▸ hc1 ▸ hp2

theorem evalOk_seq_randBytes {p : FProg} {fuel : Nat} {dst n : Nat} {s2 : FStmt} {env : FEnv}
    {β : Type} {comp2 : Bytes → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (h2 : ∀ bs, bs.length = n →
      EvalOk oracleSem p fuel s2 (Function.update env dst (.bytes bs))
        (comp2 bs) (fun b e c => post b e ({ steps := n + 1, heap := 2 + n } + c))) :
    EvalOk oracleSem p fuel (.seq (.randBytes dst n) s2) env (sampleBytes n >>= comp2) post :=
  evalOk_seq_k (EvalOk.randBytes (post := fun bs e c =>
    bs.length = n ∧ e = Function.update env dst (.bytes bs) ∧ c = { steps := n + 1, heap := 2 + n })
    (fun _ hbs => ⟨hbs, rfl, rfl⟩))
    fun bs _ _ ⟨hbs, he, hc⟩ => he ▸ hc ▸ h2 bs hbs

theorem evalOk_seq_call_pure {p : FProg} {fuel fnId : Nat} {dst : FVar} {args : List FVar}
    {s2 : FStmt} {env : FEnv} {fn : FFunc} {e0 : FEnv} {c0 : FCost}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (har : args.length = fn.arity)
    (hEv : evalFStmt oracleSem p fuel fn.body (mkCalleeEnv (args.map env)) = pure (some (e0, c0)))
    (hRest : EvalOk oracleSem p (fuel + 1) s2 (Function.update env dst (e0 0)) comp
      (fun a e c => post a e (({ steps := args.length + 2 } + c0) + c))) :
    EvalOk oracleSem p (fuel + 1) (.seq (.call dst fnId args) s2) env comp post :=
  evalOk_seq_pure (by
    simp only [evalFStmt, FunVM.Syntax.evalFStmtStep, hfn, har, ↓reduceIte, hEv,
      FunVM.Syntax.fOptMap, pure_bind]) hRest

theorem evalOk_whileTrue_k {p : FProg} {fuel : Nat} {cond : FVar} {body : FStmt} {env : FEnv}
    {α β : Type} {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (hc : env cond = .bool true)
    (h1 : EvalOk oracleSem p fuel body env comp1 post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 →
      EvalOk oracleSem p fuel (.whileTrue cond body) e1 (comp2 a)
        (fun b e2 c2 => post b e2 ({ steps := 1 } + c1 + c2))) :
    EvalOk oracleSem p (fuel + 1) (.whileTrue cond body) env (comp1 >>= comp2) post :=
  (EvalOk.whileTrue_step hc h1 h2).conseq rfl fun _ _ _ ⟨_, _, _, _, _, hp2, hcEq⟩ => hcEq ▸ hp2

theorem evalOk_call_k {p : FProg} {fuel fnId : Nat} {dst : FVar} {args : List FVar}
    {env : FEnv} {fn : FFunc} {α : Type} {argVals : List FVal}
    {comp : OracleComp (unifSpec + W) α} {post0 post : α → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (har : args.length = fn.arity) (hArgs : args.map env = argVals)
    (hBody : EvalOk oracleSem p fuel fn.body (mkCalleeEnv argVals) comp post0)
    (hp : ∀ a e0 c0, post0 a e0 c0 → post a (Function.update env dst (e0 0)) ({ steps := args.length + 2 } + c0)) :
    EvalOk oracleSem p (fuel + 1) (.call dst fnId args) env comp post :=
  EvalOk.call hfn har ((hArgs ▸ hBody).conseq rfl hp)

theorem evalOk_seq_call {p : FProg} {fuel fnId : Nat} {dst : FVar} {args : List FVar}
    {s2 : FStmt} {env : FEnv} {fn : FFunc} {α β : Type} {argVals : List FVal}
    {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (har : args.length = fn.arity) (hArgs : args.map env = argVals)
    (hBody : EvalOk oracleSem p fuel fn.body (mkCalleeEnv argVals) comp1 post1)
    (hRest : ∀ a e0 c0, post1 a e0 c0 →
      EvalOk oracleSem p (fuel + 1) s2 (Function.update env dst (e0 0)) (comp2 a)
        (fun b e2 c2 => post b e2 (({ steps := args.length + 2 } + c0) + c2))) :
    EvalOk oracleSem p (fuel + 1) (.seq (.call dst fnId args) s2) env (comp1 >>= comp2) post :=
  evalOk_seq_k (post1 := fun a e c => ∃ e0 c0, e = Function.update env dst (e0 0) ∧
      c = { steps := args.length + 2 } + c0 ∧ post1 a e0 c0)
    (evalOk_call_k hfn har hArgs hBody fun _ e0 c0 h => ⟨e0, c0, rfl, rfl, h⟩)
    fun a _ _ ⟨e0, c0, he, hc, h⟩ => he ▸ hc ▸ hRest a e0 c0 h

theorem evalOk_conseq_support {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post post' : α → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel s env comp post)
    (hp : ∀ a e c, a ∈ support comp → post a e c → post' a e c) :
    EvalOk oracleSem p fuel s env comp post' := by
  rcases h with ⟨m, h1, h2, h3⟩
  refine ⟨m, h1, fun t ht => hp t.1 t.2.1 t.2.2 ?_ (h2 t ht), h3⟩
  rw [← h1, map_eq_bind_pure_comp, mem_support_bind_iff]
  exact ⟨t, ht, by simp only [Function.comp, mem_support_pure_iff]⟩

end EvalOkCombinators

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase
