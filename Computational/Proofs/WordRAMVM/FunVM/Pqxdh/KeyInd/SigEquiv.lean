/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Compile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigQueryBounds -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Specifications.Assumptions.KemCorrect -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.Stdlib.Transducer
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDispatchEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoShadow
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigExtractForgeryEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigGenSpkEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigSessHandlersEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigMiscHandlersEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# FunVM KeyInd `Sig` Compile Bounds, Advantage Equivalence & Averaging

Closes the pure `FunVM` `KeyInd` `GapSigEufCma` reduction by connecting `SigProg` +
`SigListEval` + `SigDispatchEval` + `SigQueryBounds` to `sigReductionKeyInd1KeyActive`
(`KeyInd1KeyActiveShallow`):

1. **§1 Compile bounds (`sigFProg_*`)**: exact `progMaxLocals`, `progStepMult`, `progMaxOwnRegs`,
   `progSumLocals`, and `sigFProg_codeFit` for `Driver1.drv1Prog_fitsW` / `drv1TotalInstrsBound`.
2. **§2 Advantage equivalence (`gapSigEufCma_sigFunVMAdv_eq`)**:
   `GapSigEufCma P P.isValidDhTriple (sigFunVMAdv targetOrd S b A) = GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt targetOrd S b A)`.
3. **§3 Averaging (`exists_best_targetOrd`, `exists_best_sigFunVMAdv`)**:
   finite pigeonhole over `activeIdCount S b.q_on` linking `sigReductionKeyInd1KeyActive`
   directly to a fixed-`targetOrd` `sigFunVMAdv`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEquiv

open scoped ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh
  (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput HandshakeHdr
   SessionId KeyIndQuery KeyIndResponse KeyIndInitiatorEntry KeyIndRespEntry KeyIndState
   keyIndSpec KeyIndAdversary QueryBudget BoundedAdv isGameQuery isKeyIndRoQuery
   isKeyIndSendQuery isKeyIndRecvQuery isKeyIndOnlineQuery PrimQuery SigQuery DdhQuery
   primSpec sigOracleSpec gapDhOracleSpec sigAndDdhSpec Primitives PrimBaseSpec primImpl primBaseImpl
   CryptoWellFormedPrimitivesδ GapSigEufCmaAdv gapSigEufCmaExp GapSigEufCma
   gdhQueryBudget gdhPrimQueryBudget sampleScalar32 sampleCoins32 sampleRandom64 sampleDRKey96
   encodeEC encodeKEM checkAndMarkKyberBaseKeySeen isKeyIndSessionTestable activeIdCount)
open _root_.SignalPqxdh.Security.FgGapDh
  (GdhSimSpec FgPoS FgPatchEntry FgKeyIndSimState embedPrim unifGdh primGdhQ ddhGdhQ findMGdh primQ
   findMPrim anyMPrim mkSecretPos mkPairPos computeTwoSideOrPairPos computeOptPos ddhEqGdh ddhEqOptGdh
   fgEntryMatches fgPatch findHonestPrincipalPrim resolveSigPkPrim isHonestUncorruptedPeerPrim
   checkBundleProvenancePrim isGameSpkPrim isGameOpkPrim isAdvRegisteredPows koskSenderOkPrim
   koskBundleOkPrim lookupSpkSkPrim keyIndPartnerPrim choosePartnerDrKeyRandGdh
   chooseInitPartnerDrKeyRandGdh spkBundleFlatIdx initSessionSlotIdx parseRoSecrets fgRoQueryGdh
   fgRunInitiateGdh fgRunAcceptOPKGdh fgRunAcceptNoOPKGdh fgKeyIndStep sampleIndexRange)
open _root_.SignalPqxdh.Security.Sig1Key
  (SigDdhSimSpec unifSigDdh primSigDdhQ sigChalQ embedGdhSigDdh Sig1KeySimState runWithSigDdhStep)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow
  (optNatMatches Sig1KeyActiveSimState extractBundleForgeryActivePrim sig1KeyTargetGenSpk
   sig1KeyActiveStep sigReductionKeyInd1KeyActiveRunAt sigReductionKeyInd1KeyActiveAt
   sigReductionKeyInd1KeyActive)
open MainSecurity (Fits routeUnifAssoc)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (runTransducer1 transducer1Impl)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FFunc FProg FStmt sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Compile
  (stmtOracleRegs funcOwnRegs progMaxLocals progMaxOwnRegs progSumLocals progStepMult)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (avlFns AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (primQueryOp sampleDRKey96VM pow8EqSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
  (SigDdhW primSigDdhOp sigSignOp ddhOp guardDdhSpec primSigDdhCryptoFns
   isValidDhTriple_eq_false_of_gt32_xy
   simulateQ_routeUnifAssoc_primSigDdhOp simulateQ_routeUnifAssoc_sigSignOp
   simulateQ_routeUnifAssoc_ddhOp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
  (sampleBoolVM evalDistEq_simulateQ_sampleBytes_32 evalDistEq_simulateQ_sampleBytes_64
   evalDistEq_simulateQ_sampleDRKey96VM evalDistEq_simulateQ_sampleBoolVM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
  (sampleKemKeyGenSpec checkBundleSigsSpec findHonestPrinSpec isGameSpkSpec isGameOpkSpec
   isAdvRegSpec koskBundleOkSpec anyPow8Spec evalDistEq_simulateQ_sampleKemKeyGenSpec
   simulateQ_checkBundleSigsSpec simulateQ_findHonestPrinSpec simulateQ_findHonestPrincipalPrim
   simulateQ_koskBundleOkSpec simulateQ_koskSenderOk simulateQ_findMPrim simulateQ_anyMPrim)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
  (PartnerFields sessionPartnerSpec findPartnerSpec simulateQ_findPartnerSpec_init
   simulateQ_findPartnerSpec_resp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval
  (stripProv stripProv_idem PartnerFields_ofInit_stripProv keyIndPartnerPrim_stripProv
   isKeyIndSessionTestable_stripProv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval (mkAcceptRespEntry)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg
  (effTargetOrd sigHandleInitPrinFn sigInitFn sigTailFns sigFProg sigFProg_array_size
   sigFProg_nLocals_le sigFProg_body_size_le)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase
  (SigVMState IsParsedEntry ParsedRoBelow FgListRelAt SigShadowInv SigVMStructInv
   roTreeValToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval
  (sigLookupSpkSkSpkLoop sigLookupSpkSkSpec sigInitSpec sigFinishSpec sigInitSpec_inv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval
  (sigMkSecretPosSpec sigMkPairPosSpec sigComputePosSpec sigDdhEqSpec sigDdhEqOptSpec
   sigFgEntryMatchesSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval
  (sigShadowInv_consSess sigFgFindMatchSpec sigFgPatchOnlineSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoShadow
  (decodeRoTreeHit decodeRoTreeHit_some_roTreeVal sigShadowInv_insertParsed
   sigShadowInv_insertUnparsed sigRoLookupShadowSpec sigRoLookupShadow_eq_findM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (sigHandleRoQuerySpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigExtractForgeryEval
  (sigExtractForgeryTailVal sigExtractForgerySpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval
  (not_mem_map_fst_of_find?_none sigHandleInitPrinSpec sigHandleCorruptIKSpec sigHandleGenOPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigGenSpkEval (sigHandleGenSPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigSessHandlersEval
  (sigHandleTestSessSpec sigHandleRevealSessSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigMiscHandlersEval
  (sigHandleRegisterKeySpec sigHandleRevealSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval
  (allKV_mono sigInitFinishPos4Spec initHonestPeer initFresh initResp sigInitiateFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateEval
  (sigSetForgery sigSetForgery_struct sigInitSigPkB sigHandleInitiatePostKoskSpec
   sigHandleInitiateSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval
  (SigRespUsedInv sigAcceptPos4Spec mkSigAcceptState sigAcceptFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptEval
  (sigAcceptHdrOk sigAcceptOpkLookup sigHandleAcceptPostLookupSpec sigHandleAcceptSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDispatchEval (sigHandleSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigQueryBounds
  (runSigFunVM sigFunVMAdv isSessQuery SigStepInv sigInitSpec_stepInv
   sigFgPatchOnlineSpec_support sigHandleSpec_stepInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
  (isRoStep_le isRoStepSum isQB_queryBind_game_inl isQB_queryBind_game_inr
   list_isSome_find?_eq_any list_find?_map_stripProv
   list_map_stripProv_tested list_map_stripProv_revealed array_foldl_append3
   sampleScalar32_len parseRoSecrets_len32 FgPosLen32 FgPosLen32Opt FgEntryLen32 FgListLen32
   isValidDhTriple_guarded_eq evalDist_unifFin_bind_le_max bind_map_eq
   evalDistEq_bind_of_proj evalDistEq_bind_support mem_support_of_simulateQ_stateT
   supp_pure_eq supp_pure_snd supp_bind_elim simQ_query stateT_run_liftM
   run_pure_mem_eq run_pure_mem_fst run_bind_mem_elim run_bind_val_elim mem_support_run_ite_bool
   sim_primBase_primQ sim_primBase_primQ_val sim_primBase_sec_val
   sim_primBase_findMPrim sim_primBase_anyMPrim sim_primBase_findHonestPrincipal
   sim_primBase_koskSenderOk sim_primBase_checkBundleProvenance
   sim_primBase_secIsHonestUncorruptedPeer sim_primBase_partner_sec_eq_fg
   sim_primBase_findMPrim_sec_eq_fg sim_primBase_findPartner_map_stripProv
   liftPrimToSigDdh lift_findPartnerSpec sim_primBase_koskBundleOk
   simM_findHonestPrinSpec simM_isAdvRegSpec simM_koskBundleOkSpec
   simM_checkBundleSigsSpec simM_guardDdhSpec)

public section

/-! ## §1. `sigFProg` Compile Bounds -/

private theorem list_foldl_map_comp {α β γ : Type} (op : β → γ → β) (g : α → γ) :
    ∀ (xs : List α) (init : β), xs.foldl (fun acc x => op acc (g x)) init = (xs.map g).foldl op init
  | [], _ => rfl
  | x :: xs, init => list_foldl_map_comp op g xs (op init (g x))

private theorem sigFProg_foldl_eq {β : Type} (g : FFunc → Nat) (op : β → Nat → β)
    (h1 : ∀ n, g (sigHandleInitPrinFn n) = g (sigHandleInitPrinFn 0))
    (h2 : ∀ n, g (sigInitFn n) = g (sigInitFn 0))
    (init : β) (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigFProg targetOrd S b).foldl (fun acc f => op acc (g f)) init =
      (sigFProg 0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩).foldl (fun acc f => op acc (g f)) init := by
  unfold sigFProg
  rw [array_foldl_append3, array_foldl_append3,
    ← Array.foldl_toList (xs := sigTailFns targetOrd S b),
    ← Array.foldl_toList (xs := sigTailFns 0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩)]
  unfold sigTailFns
  simp only [List.foldl_cons, List.foldl_nil, h1, h2]

private theorem list_foldl_max_init : ∀ (xs : List Nat) (init : Nat),
    xs.foldl max init = max init (xs.foldl max 0)
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, Nat.zero_max]
      rw [list_foldl_max_init xs (max init x), list_foldl_max_init xs x, Nat.max_assoc]

theorem sigFProg_progMaxLocals (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    progMaxLocals (sigFProg targetOrd S b) = 29 := by
  unfold progMaxLocals
  rw [sigFProg_foldl_eq FFunc.nLocals max (fun _ => rfl) (fun _ => rfl) 0 targetOrd S b]
  unfold sigFProg
  rw [array_foldl_append3, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    list_foldl_map_comp max FFunc.nLocals, list_foldl_map_comp max FFunc.nLocals,
    list_foldl_map_comp max FFunc.nLocals, list_foldl_max_init, list_foldl_max_init]
  have h1 : (List.map FFunc.nLocals (avlFns avlBaseId).toList).foldl max 0 ≤ 29 := by decide
  have h2 : (List.map FFunc.nLocals (primSigDdhCryptoFns cryptoBaseId).toList).foldl max 0 ≤ 29 := by decide
  have h3 : (List.map FFunc.nLocals
      (sigTailFns 0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩).toList).foldl max 0 = 29 := by decide
  rw [h3, Nat.max_eq_right (Nat.max_le.mpr ⟨h1, h2⟩)]

theorem sigFProg_progMaxLocals_le (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    progMaxLocals (sigFProg targetOrd S b) ≤ 29 :=
  Nat.le_of_eq (sigFProg_progMaxLocals targetOrd S b)

theorem sigFProg_progStepMult (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    progStepMult (sigFProg targetOrd S b) = 32 := by
  unfold progStepMult; rw [sigFProg_progMaxLocals]; rfl

set_option maxRecDepth 4096 in
theorem sigFProg_progMaxOwnRegs (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    progMaxOwnRegs (sigFProg targetOrd S b) = 57 := by
  unfold progMaxOwnRegs
  rw [sigFProg_foldl_eq funcOwnRegs max (fun _ => rfl) (fun _ => rfl) 0 targetOrd S b]
  unfold sigFProg
  rw [array_foldl_append3, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    list_foldl_map_comp max funcOwnRegs, list_foldl_map_comp max funcOwnRegs,
    list_foldl_map_comp max funcOwnRegs, list_foldl_max_init, list_foldl_max_init]
  have h1 : (List.map funcOwnRegs (avlFns avlBaseId).toList).foldl max 0 ≤ 57 := by decide
  have h2 : (List.map funcOwnRegs (primSigDdhCryptoFns cryptoBaseId).toList).foldl max 0 = 57 := by decide
  have h3 : (List.map funcOwnRegs
      (sigTailFns 0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩).toList).foldl max 0 ≤ 57 := by decide
  rw [h2, Nat.max_eq_right h1, Nat.max_eq_left h3]

theorem sigFProg_progMaxOwnRegs_le (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    progMaxOwnRegs (sigFProg targetOrd S b) ≤ 57 :=
  Nat.le_of_eq (sigFProg_progMaxOwnRegs targetOrd S b)

theorem sigFProg_progSumLocals (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    progSumLocals (sigFProg targetOrd S b) = 823 := by
  unfold progSumLocals
  rw [sigFProg_foldl_eq FFunc.nLocals (· + ·) (fun _ => rfl) (fun _ => rfl) 0 targetOrd S b]
  unfold sigFProg
  rw [array_foldl_append3, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    list_foldl_map_comp (· + ·) FFunc.nLocals, list_foldl_map_comp (· + ·) FFunc.nLocals,
    list_foldl_map_comp (· + ·) FFunc.nLocals]
  decide

theorem sigFProg_codeFit {w : Nat} (hw : 64 ≤ w) (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    ∀ i (hi : i < Array.size (sigFProg targetOrd S b)),
      Fits w ((sigFProg targetOrd S b)[i].nLocals + 50 * (sigFProg targetOrd S b)[i].body.size + 1) :=
  fun i hi =>
    Common.KeyIndEquivLib.codeFit_of_bounds hw (sigFProg_nLocals_le targetOrd S b i hi)
      (Nat.le_trans (sigFProg_body_size_le targetOrd S b i hi) (by decide))

/-! ## §2. Simulation Lifting, `FgList32` Invariant & Advantage Equivalence (`gapSigEufCma_sigFunVMAdv_eq`) -/

private def sigFullImpl (P : Primitives) (sk : Bytes) :
    QueryImpl SigDdhSimSpec (StateT (List Bytes) ProbComp) :=
  let sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := QueryImpl.mk fun (.sign m) => do
    let r ← liftM sampleRandom64
    let sig := P.sigSign sk m r
    modify (m :: ·)
    return sig
  let ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := QueryImpl.mk fun (X, Y, Z) =>
    pure (P.isValidDhTriple X Y Z)
  (primBaseImpl P).liftTarget (StateT (List Bytes) ProbComp) + (sigImpl + ddhImpl)

private def sigVmImpl (P : Primitives) (sk : Bytes) :
    QueryImpl (unifSpec + SigDdhW) (StateT (List Bytes) ProbComp) :=
  QueryImpl.mk fun q => simulateQ (sigFullImpl P sk) (routeUnifAssoc primSpec sigAndDdhSpec q)

private theorem sigVmImpl_apply (P : Primitives) (sk : Bytes) (q) :
    sigVmImpl P sk q = simulateQ (sigFullImpl P sk) (routeUnifAssoc primSpec sigAndDdhSpec q) := rfl

private theorem liftPrimToSigDdh_apply_inl (u) :
    liftPrimToSigDdh (.inl u) = query (spec := unifSpec + SigDdhW) (.inl u) := rfl

private theorem liftPrimToSigDdh_apply_inr (p) :
    liftPrimToSigDdh (.inr p) = primSigDdhOp p := rfl

private theorem sim_vm_route {α : Type} (P : Primitives) (sk : Bytes)
    (mx : OracleComp (unifSpec + SigDdhW) α) :
    simulateQ (sigFullImpl P sk) (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx) =
      simulateQ (sigVmImpl P sk) mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, sigVmImpl_apply]
      exact congrArg _ (funext ih)

private theorem sim_vm_liftPrim {α : Type} (P : Primitives) (sk : Bytes)
    (mx : OracleComp PrimBaseSpec α) (msgs : List Bytes) :
    (simulateQ (sigVmImpl P sk) (simulateQ liftPrimToSigDdh mx)).run msgs =
      (·, msgs) <$> simulateQ (primBaseImpl P) mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
      cases q with
      | inl u =>
          simp only [simulateQ_bind, simulateQ_spec_query, simQ_query, liftPrimToSigDdh_apply_inl, sigVmImpl_apply,
            routeUnifAssoc, sigFullImpl, QueryImpl.mk_apply, QueryImpl.add_apply, QueryImpl.liftTarget_apply,
            StateT.run_bind, stateT_run_liftM, map_bind, bind_assoc, pure_bind]
          exact congrArg _ (funext ih)
      | inr p =>
          simp only [simulateQ_bind, simulateQ_spec_query, simQ_query, liftPrimToSigDdh_apply_inr, primSigDdhOp,
            sigVmImpl_apply, routeUnifAssoc, sigFullImpl, QueryImpl.mk_apply, QueryImpl.add_apply,
            QueryImpl.liftTarget_apply, StateT.run_bind, stateT_run_liftM, map_bind, bind_assoc, pure_bind]
          exact congrArg _ (funext ih)

private theorem sim_full_embedPrim_sec {α : Type} (P : Primitives) (sk : Bytes)
    (mx : OracleComp PrimBaseSpec α) (msgs : List Bytes) :
    (simulateQ (sigFullImpl P sk) (_root_.SignalPqxdh.Security.embedPrim (spec := sigAndDdhSpec) mx)).run msgs =
      (·, msgs) <$> simulateQ (primBaseImpl P) mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [_root_.SignalPqxdh.Security.embedPrim]
  | query_bind q k ih =>
      simp only [_root_.SignalPqxdh.Security.embedPrim, OracleComp.construct_query_bind,
        simulateQ_bind, simulateQ_spec_query, sigFullImpl, QueryImpl.add_apply, QueryImpl.liftTarget_apply,
        StateT.run_bind, stateT_run_liftM, map_bind, bind_assoc, pure_bind]
      exact congrArg _ (funext fun r => by
        simpa only [_root_.SignalPqxdh.Security.embedPrim, sigFullImpl] using ih r)

private theorem sim_full_embedGdh_prim {α : Type} (P : Primitives) (sk : Bytes)
    (mx : OracleComp PrimBaseSpec α) (msgs : List Bytes) :
    (simulateQ (sigFullImpl P sk) (embedGdhSigDdh (embedPrim (spec := gapDhOracleSpec) mx))).run msgs =
      (·, msgs) <$> simulateQ (primBaseImpl P) mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [embedGdhSigDdh, embedPrim]
  | query_bind q k ih =>
      simp only [embedGdhSigDdh, embedPrim, OracleComp.construct_query_bind, simulateQ_bind,
        simulateQ_spec_query, sigFullImpl, QueryImpl.add_apply, QueryImpl.liftTarget_apply,
        StateT.run_bind, stateT_run_liftM, map_bind, bind_assoc, pure_bind]
      exact congrArg _ (funext fun r => by
        simpa only [embedGdhSigDdh, embedPrim, sigFullImpl] using ih r)

private theorem sim_full_embedGdh_unif {α : Type} (P : Primitives) (sk : Bytes)
    (mx : ProbComp α) (msgs : List Bytes) :
    (simulateQ (sigFullImpl P sk) (embedGdhSigDdh (unifGdh mx))).run msgs =
      (·, msgs) <$> mx := by
  rw [unifGdh, sim_full_embedGdh_prim]
  exact congrArg _ (ShcrKoskHelpers.simulateQ_primBaseImpl_embedUnif P mx)

private theorem sim_full_unifSigDdh {α : Type} (P : Primitives) (sk : Bytes)
    (mx : ProbComp α) (msgs : List Bytes) :
    (simulateQ (sigFullImpl P sk) (unifSigDdh mx)).run msgs = (·, msgs) <$> mx := by
  rw [unifSigDdh, sim_full_embedPrim_sec, ShcrKoskHelpers.simulateQ_primBaseImpl_embedUnif]

private theorem sim_vm_prim_val (P : Primitives) (sk : Bytes) {q : PrimQuery}
    {v : primSpec.Range q} (hv : primImpl P q = pure v) :
    simulateQ (sigVmImpl P sk) (primSigDdhOp q) = pure v := by
  have h : simulateQ (sigVmImpl P sk) (primSigDdhOp q) = liftM (primImpl P q) := by
    simp [primSigDdhOp, sigVmImpl, routeUnifAssoc, sigFullImpl, primBaseImpl]
  rw [h, hv]; rfl

private theorem sim_vm_ddhOp (P : Primitives) (sk X Y Z : Bytes) :
    simulateQ (sigVmImpl P sk) (ddhOp (X, Y, Z)) = pure (P.isValidDhTriple X Y Z) := by
  simp [ddhOp, sigVmImpl, routeUnifAssoc, sigFullImpl]

private theorem sim_vm_sigSignOp (P : Primitives) (sk m : Bytes) :
    simulateQ (sigVmImpl P sk) (sigSignOp (.sign m)) =
      simulateQ (sigFullImpl P sk) (sigChalQ m) := by
  simp [sigSignOp, sigChalQ, sigVmImpl, routeUnifAssoc, sigFullImpl]

private theorem sim_full_primSigDdhQ_val (P : Primitives) (sk : Bytes) {q : PrimQuery}
    {v : primSpec.Range q} (hv : primImpl P q = pure v) :
    simulateQ (sigFullImpl P sk) (primSigDdhQ q) = pure v := by
  have h : simulateQ (sigFullImpl P sk) (primSigDdhQ q) = liftM (primImpl P q) := by
    simp [primSigDdhQ, sigFullImpl, primBaseImpl]
  rw [h, hv]; rfl

private theorem sim_full_gdhDdhQ (P : Primitives) (sk X Y Z : Bytes) :
    simulateQ (sigFullImpl P sk) (embedGdhSigDdh (ddhGdhQ X Y Z)) =
      pure (P.isValidDhTriple X Y Z) := by
  have h : ddhGdhQ X Y Z = liftM (OracleSpec.query (spec := GdhSimSpec) (.inr (X, Y, Z))) >>= pure := by
    simp [ddhGdhQ]
  rw [h, embedGdhSigDdh, OracleComp.construct_query_bind]; simp [sigFullImpl]

private theorem sim_full_gdhPrimQ_val (P : Primitives) (sk : Bytes) {q : PrimQuery}
    {v : primSpec.Range q} (hv : primImpl P q = pure v) :
    simulateQ (sigFullImpl P sk) (embedGdhSigDdh (primGdhQ q)) = pure v := by
  have h0 : primGdhQ q = liftM (OracleSpec.query (spec := GdhSimSpec) (.inl (.inr q))) >>= pure := by
    simp [primGdhQ]
  have h : simulateQ (sigFullImpl P sk) (embedGdhSigDdh (primGdhQ q)) = liftM (primImpl P q) := by
    rw [h0, embedGdhSigDdh, OracleComp.construct_query_bind]; simp [sigFullImpl, primBaseImpl]
  rw [h, hv]; rfl

private theorem lift_sampleBytes : ∀ n : Nat,
    simulateQ liftPrimToSigDdh (sampleBytes (W := primSpec) n) = sampleBytes (W := SigDdhW) n
  | 0 => by simp [sampleBytes]
  | n + 1 => by
      simp only [sampleBytes, simulateQ_bind, simQ_query, liftPrimToSigDdh_apply_inl, simulateQ_pure,
        lift_sampleBytes n]; rfl

private theorem evalDistEq_vm_sampleBytes_32 (P : Primitives) (sk : Bytes) (msgs : List Bytes) :
    EvalDistEq ((simulateQ (sigVmImpl P sk) (sampleBytes (W := SigDdhW) 32)).run msgs)
      ((·, msgs) <$> sampleScalar32) := by
  rw [← lift_sampleBytes 32, sim_vm_liftPrim]
  exact (evalDistEq_simulateQ_sampleBytes_32 P).map (·, msgs)

private theorem evalDistEq_vm_sampleBytes_64 (P : Primitives) (sk : Bytes) (msgs : List Bytes) :
    EvalDistEq ((simulateQ (sigVmImpl P sk) (sampleBytes (W := SigDdhW) 64)).run msgs)
      ((·, msgs) <$> sampleRandom64) := by
  rw [← lift_sampleBytes 64, sim_vm_liftPrim]
  exact (evalDistEq_simulateQ_sampleBytes_64 P).map (·, msgs)

private theorem evalDistEq_vm_sampleDRKey96VM (P : Primitives) (sk : Bytes) (msgs : List Bytes) :
    EvalDistEq ((simulateQ (sigVmImpl P sk) (sampleDRKey96VM (W := SigDdhW))).run msgs)
      ((·, msgs) <$> sampleDRKey96) := by
  have h : sampleDRKey96VM (W := SigDdhW) = simulateQ liftPrimToSigDdh (sampleDRKey96VM (W := primSpec)) := by
    simp only [sampleDRKey96VM, simulateQ_bind, simulateQ_pure, lift_sampleBytes]
  rw [h, sim_vm_liftPrim]
  exact (evalDistEq_simulateQ_sampleDRKey96VM P).map (·, msgs)

private theorem evalDistEq_vm_sampleBoolVM (P : Primitives) (sk : Bytes) (msgs : List Bytes) :
    EvalDistEq ((simulateQ (sigVmImpl P sk) (sampleBoolVM (W := SigDdhW))).run msgs)
      ((·, msgs) <$> ($ᵗ Bool : ProbComp Bool)) := by
  have h : sampleBoolVM (W := SigDdhW) = simulateQ liftPrimToSigDdh (sampleBoolVM (W := primSpec)) := by
    simp only [sampleBoolVM, simulateQ_map, lift_sampleBytes]
  rw [h, sim_vm_liftPrim]
  exact (evalDistEq_simulateQ_sampleBoolVM P).map (·, msgs)

private theorem evalDistEq_vm_sampleKemKeyGen (P : Primitives) (sk : Bytes) (msgs : List Bytes) :
    EvalDistEq ((simulateQ (sigVmImpl P sk) (sampleKemKeyGenSpec primSigDdhOp)).run msgs)
      ((·, msgs) <$> (sampleRandom64 >>= fun seed => pure (P.kemKeyGen seed))) := by
  simp only [sampleKemKeyGenSpec, simulateQ_bind, StateT.run_bind]
  have hR : ((·, msgs) <$> (sampleRandom64 >>= fun seed => pure (P.kemKeyGen seed))) =
      ((·, msgs) <$> sampleRandom64) >>= fun p => pure (P.kemKeyGen p.1, p.2) := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  rw [hR]
  refine EvalDistEq.bind (evalDistEq_vm_sampleBytes_64 P sk msgs) fun p => ?_
  rw [sim_vm_prim_val P sk (q := .kemKeyGen p.1) rfl]; exact EvalDistEq.refl _

private theorem sim_vm_koskBundleOk (P : Primitives) (sk : Bytes) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeyPows : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) (msgs : List Bytes)
    (hP : ps.length ≤ S.N_dh) (hS : spks.length ≤ S.N_dh) (hO : opks.length ≤ S.N_dh) :
    (simulateQ (sigVmImpl P sk)
        (koskBundleOkSpec primSigDdhOp ps spks opks (advKeyPows.map fun p => (p.2, p.1)) bundle)).run msgs =
      (simulateQ (sigFullImpl P sk)
        (embedGdhSigDdh (embedPrim (koskBundleOkPrim S ps spks opks advKeyPows bundle)))).run msgs := by
  rw [sim_full_embedGdh_prim, sim_primBase_koskBundleOk P S ps spks opks advKeyPows bundle hP hS hO,
    simM_koskBundleOkSpec P (sigVmImpl P sk) (fun _ _ => sim_vm_prim_val P sk) ps spks opks advKeyPows bundle,
    StateT.run_pure, map_pure]

private theorem sim_vm_lookupSpkSk (P : Primitives) (sk : Bytes) (S : Setup)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (advKeyPows : List (Bytes × Bytes))
    (spkPk : Bytes) (msgs : List Bytes) (hS : spks.length ≤ S.N_dh) :
    (simulateQ (sigVmImpl P sk) (sigLookupSpkSkSpec primSigDdhOp spks advKeyPows spkPk)).run msgs =
      (simulateQ (sigFullImpl P sk)
        (embedGdhSigDdh (embedPrim (lookupSpkSkPrim S spks advKeyPows spkPk)))).run msgs := by
  rw [sim_full_embedGdh_prim]
  have hLoop : ∀ (xs : List ((Nat × Nat) × SpkBundleEntry)) (wSpk : Bytes),
      simulateQ (sigVmImpl P sk) (sigLookupSpkSkSpkLoop primSigDdhOp wSpk xs) =
        pure ((xs.find? (fun e => P.pow8 e.2.spkPk == wSpk)).map (fun e => e.2.spkSk)) := by
    intro xs wSpk; induction xs with
    | nil => simp [sigLookupSpkSkSpkLoop]
    | cons hd tl ih =>
        simp only [sigLookupSpkSkSpkLoop, simulateQ_bind, sim_vm_prim_val P sk (q := .pow8 _) rfl,
          pure_bind, List.find?_cons]
        cases P.pow8 hd.2.spkPk == wSpk
        · exact ih
        · simp
  have hFM := sim_primBase_findMPrim P (fun e : (Nat × Nat) × SpkBundleEntry => do
      let w ← primQ (.pow8 e.2.spkPk); pure (w == P.pow8 spkPk))
    (fun e => P.pow8 e.2.spkPk == P.pow8 spkPk)
    (fun e => by simp only [simulateQ_bind, sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]) spks
  simp only [sigLookupSpkSkSpec, lookupSpkSkPrim, List.take_of_length_le hS, simulateQ_bind,
    sim_vm_prim_val P sk (q := .pow8 _) rfl, sim_primBase_primQ_val P (q := .pow8 _) rfl,
    pure_bind, hLoop, hFM]
  cases spks.find? (fun e => P.pow8 e.2.spkPk == P.pow8 spkPk) with
  | some p => simp
  | none =>
      cases advKeyPows.find? (fun p => p.2 == P.pow8 spkPk) <;> simp

private theorem sim_vm_extractForgery (P : Primitives) (sk : Bytes) (S : Setup)
    (resolvedPrin? : Option Nat) (targetPk : Bytes)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) (msgs : List Bytes) (hP : ps.length ≤ S.N_dh) :
    (simulateQ (sigVmImpl P sk)
        (sigExtractForgerySpec primSigDdhOp resolvedPrin? targetPk ps spks bundle)).run msgs =
      (simulateQ (sigFullImpl P sk)
        (_root_.SignalPqxdh.Security.embedPrim
          (extractBundleForgeryActivePrim S resolvedPrin? targetPk ps spks bundle none))).run msgs := by
  rw [sim_full_embedPrim_sec]
  simp only [sigExtractForgerySpec, extractBundleForgeryActivePrim]
  split
  · simp only [simulateQ_bind,
      simM_findHonestPrinSpec P (sigVmImpl P sk) (fun _ _ => sim_vm_prim_val P sk),
      sim_vm_prim_val P sk (q := .sigVerify ..) rfl,
      sim_primBase_sec_val P (q := .sigVerify ..) rfl, pure_bind,
      sim_primBase_secIsHonestUncorruptedPeer P S ps bundle.ikB hP,
      sigExtractForgeryTailVal, simulateQ_pure, StateT.run_pure, map_pure]
    cases ps.find? (fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) with
    | none => simp
    | some p => cases p with | mk k entry => cases hc : entry.corrupted <;> simp [hc]
  · simp

private theorem sim_vm_findPartner_init {S : Setup} (P : Primitives) (sk : Bytes)
    (sessions : List (KeyIndInitiatorEntry S)) (r : KeyIndRespEntry S) (msgs : List Bytes)
    (hLen : sessions.length ≤ S.N_dh) :
    (simulateQ (sigVmImpl P sk)
        (findPartnerSpec primSigDdhOp PartnerFields.ofInit (sessions.map stripProv) (.ofResp r))).run msgs =
      (fun o => (o.map stripProv, msgs)) <$>
        simulateQ (primBaseImpl P) (findMPrim (fun s => keyIndPartnerPrim s r) (sessions.take S.N_dh)) := by
  rw [← lift_findPartnerSpec, sim_vm_liftPrim, simulateQ_findPartnerSpec_init P (sessions.map stripProv) r
    (by rw [List.length_map]; exact hLen), List.take_of_length_le hLen,
    List.take_of_length_le (by rw [List.length_map]; exact hLen),
    sim_primBase_findPartner_map_stripProv, Functor.map_map]

private theorem sim_vm_findPartner_resp {S : Setup} (P : Primitives) (sk : Bytes)
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S) (msgs : List Bytes)
    (hLen : respSessions.length ≤ S.N_sess_tot) :
    (simulateQ (sigVmImpl P sk)
        (findPartnerSpec primSigDdhOp PartnerFields.ofResp respSessions (.ofInit (stripProv s)))).run msgs =
      (·, msgs) <$>
        simulateQ (primBaseImpl P) (findMPrim (fun r => keyIndPartnerPrim s r) (respSessions.take S.N_sess_tot)) := by
  rw [PartnerFields_ofInit_stripProv, ← lift_findPartnerSpec, sim_vm_liftPrim,
    simulateQ_findPartnerSpec_resp P respSessions s hLen,
    sim_primBase_findMPrim_sec_eq_fg P _ _ (fun r => sim_primBase_partner_sec_eq_fg P s r)]

private theorem embedGdhSigDdh_pure {α : Type} (a : α) :
    embedGdhSigDdh (pure a) = pure a := rfl

private theorem embedGdhSigDdh_bind {α β : Type} (mx : OracleComp GdhSimSpec α)
    (k : α → OracleComp GdhSimSpec β) :
    embedGdhSigDdh (mx >>= k) = embedGdhSigDdh mx >>= fun a => embedGdhSigDdh (k a) := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [embedGdhSigDdh]
  | query_bind q r ih =>
      cases q with
      | inl pq =>
          simp only [embedGdhSigDdh, bind_assoc, OracleComp.construct_query_bind]
          exact congrArg _ (funext fun u => by simpa only [embedGdhSigDdh] using ih u)
      | inr dq =>
          simp only [embedGdhSigDdh, bind_assoc, OracleComp.construct_query_bind]
          exact congrArg _ (funext fun b => by simpa only [embedGdhSigDdh] using ih b)

private theorem embedGdhSigDdh_map {α β : Type} (f : α → β) (mx : OracleComp GdhSimSpec α) :
    embedGdhSigDdh (f <$> mx) = f <$> embedGdhSigDdh mx := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, embedGdhSigDdh_bind]
  refine congrArg (embedGdhSigDdh mx >>= ·) (funext fun a => ?_)
  exact embedGdhSigDdh_pure (f a)

private theorem sim_vm_sigMkSecretPos (P : Primitives) (sk : Bytes) (z : Bytes) :
    simulateQ (sigVmImpl P sk) (sigMkSecretPosSpec primSigDdhOp z) =
      pure (.secret z (P.isCanonical z)) ∧
    simulateQ (sigFullImpl P sk) (embedGdhSigDdh (mkSecretPos z)) =
      pure (.secret z (P.isCanonical z)) := by
  refine ⟨?_, ?_⟩
  · simp only [sigMkSecretPosSpec, simulateQ_bind, sim_vm_prim_val P sk (q := .isCanonical z) rfl,
      pure_bind, simulateQ_pure]
  · simp only [mkSecretPos, embedGdhSigDdh_bind, embedGdhSigDdh_pure, simulateQ_bind,
      simulateQ_pure]
    rfl

private theorem sim_vm_sigComputePos (P : Primitives) (sk sk1 sk2 pk1 pk2 : Bytes) :
    simulateQ (sigVmImpl P sk) (sigComputePosSpec primSigDdhOp sk1 sk2 pk1 pk2) =
      simulateQ (sigFullImpl P sk) (embedGdhSigDdh (computeTwoSideOrPairPos sk1 sk2 pk1 pk2)) := by
  simp only [sigComputePosSpec, computeTwoSideOrPairPos]
  split
  · simp only [embedGdhSigDdh_bind, simulateQ_bind, sim_vm_prim_val P sk (q := .x25519 ..) rfl,
      sim_full_gdhPrimQ_val P sk (q := .x25519 ..) rfl, pure_bind,
      (sim_vm_sigMkSecretPos P sk _).1, (sim_vm_sigMkSecretPos P sk _).2]
  · split
    · simp only [embedGdhSigDdh_bind, simulateQ_bind, sim_vm_prim_val P sk (q := .x25519 ..) rfl,
        sim_full_gdhPrimQ_val P sk (q := .x25519 ..) rfl, pure_bind,
        (sim_vm_sigMkSecretPos P sk _).1, (sim_vm_sigMkSecretPos P sk _).2]
    · simp only [sigMkPairPosSpec, mkPairPos, embedGdhSigDdh_bind, embedGdhSigDdh_pure,
        simulateQ_bind, sim_vm_prim_val P sk (q := .pow8 _) rfl,
        sim_full_gdhPrimQ_val P sk (q := .pow8 _) rfl, pure_bind, simulateQ_pure]

private theorem sigComputePos_val_fg32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk sk1 sk2 pk1 pk2 : Bytes) :
    ∃ pos : FgPoS, FgPosLen32 pos ∧
      simulateQ (sigVmImpl P sk) (sigComputePosSpec primSigDdhOp sk1 sk2 pk1 pk2) = pure pos := by
  simp only [sigComputePosSpec]
  split
  · refine ⟨.secret (P.x25519 sk1 pk2) (P.isCanonical (P.x25519 sk1 pk2)),
      Nat.le_of_eq (hP.x25519_len sk1 pk2), ?_⟩
    simp only [simulateQ_bind, sim_vm_prim_val P sk (q := .x25519 ..) rfl, pure_bind,
      (sim_vm_sigMkSecretPos P sk _).1]
  · split
    · refine ⟨.secret (P.x25519 sk2 pk1) (P.isCanonical (P.x25519 sk2 pk1)),
        Nat.le_of_eq (hP.x25519_len sk2 pk1), ?_⟩
      simp only [simulateQ_bind, sim_vm_prim_val P sk (q := .x25519 ..) rfl, pure_bind,
        (sim_vm_sigMkSecretPos P sk _).1]
    · refine ⟨.pair pk1 pk2 (P.pow8 pk1) (P.pow8 pk2), trivial, ?_⟩
      simp only [sigMkPairPosSpec, simulateQ_bind, sim_vm_prim_val P sk (q := .pow8 _) rfl,
        pure_bind, simulateQ_pure]

private theorem sim_vm_sigDdhEq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (sk : Bytes)
    {p1 p2 : FgPoS} (h1 : FgPosLen32 p1) (h2 : FgPosLen32 p2) :
    simulateQ (sigVmImpl P sk) (sigDdhEqSpec ddhOp p1 p2) =
      simulateQ (sigFullImpl P sk) (embedGdhSigDdh (ddhEqGdh p1 p2)) := by
  cases p1 <;> cases p2
  · simp [sigDdhEqSpec, ddhEqGdh, embedGdhSigDdh_pure]
  · rename_i z1 c1 _ _ _ _; cases c1
    · simp [sigDdhEqSpec, ddhEqGdh, embedGdhSigDdh_pure]
    · simp only [sigDdhEqSpec, ddhEqGdh, ↓reduceIte,
        simM_guardDdhSpec P (sigVmImpl P sk) (sim_vm_ddhOp P sk),
        isValidDhTriple_guarded_eq hP _ _ z1 h1, sim_full_gdhDdhQ]
  · rename_i _ _ _ _ z2 c2; cases c2
    · simp [sigDdhEqSpec, ddhEqGdh, embedGdhSigDdh_pure]
    · simp only [sigDdhEqSpec, ddhEqGdh, ↓reduceIte,
        simM_guardDdhSpec P (sigVmImpl P sk) (sim_vm_ddhOp P sk),
        isValidDhTriple_guarded_eq hP _ _ z2 h2, sim_full_gdhDdhQ]
  · simp [sigDdhEqSpec, ddhEqGdh, embedGdhSigDdh_pure]

private theorem sim_vm_sigFgEntryMatches {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} (ss : Bytes) {e : FgPatchEntry}
    (h1 : FgPosLen32 pos1) (h2 : FgPosLen32 pos2) (h3 : FgPosLen32 pos3)
    (h4 : FgPosLen32Opt pos4?) (he : FgEntryLen32 e) :
    simulateQ (sigVmImpl P sk) (sigFgEntryMatchesSpec ddhOp pos1 pos2 pos3 pos4? ss e) =
      simulateQ (sigFullImpl P sk)
        (embedGdhSigDdh (fgEntryMatches pos1 pos2 pos3 pos4? ss e)) := by
  have hOpt : simulateQ (sigVmImpl P sk) (sigDdhEqOptSpec ddhOp pos4? e.pos4?) =
      simulateQ (sigFullImpl P sk) (embedGdhSigDdh (ddhEqOptGdh pos4? e.pos4?)) := by
    cases pos4? <;> cases hE4 : e.pos4?
    · simp [sigDdhEqOptSpec, ddhEqOptGdh, embedGdhSigDdh_pure]
    · simp [sigDdhEqOptSpec, ddhEqOptGdh, embedGdhSigDdh_pure]
    · simp [sigDdhEqOptSpec, ddhEqOptGdh, embedGdhSigDdh_pure]
    · exact sim_vm_sigDdhEq hP sk (h4 _ rfl) (he.2.2.2 _ hE4)
  simp only [sigFgEntryMatchesSpec, fgEntryMatches]
  cases ss != e.ss
  · simp only [Bool.false_eq_true, ↓reduceIte, embedGdhSigDdh_bind, embedGdhSigDdh_pure,
      simulateQ_bind, simulateQ_pure, sim_vm_sigDdhEq hP sk h1 he.1,
      sim_vm_sigDdhEq hP sk h2 he.2.1, sim_vm_sigDdhEq hP sk h3 he.2.2.1, hOpt]
  · simp [embedGdhSigDdh_pure]

private theorem sim_vm_sigFgFindMatch {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} (ss : Bytes)
    (h1 : FgPosLen32 pos1) (h2 : FgPosLen32 pos2) (h3 : FgPosLen32 pos3)
    (h4 : FgPosLen32Opt pos4?) :
    ∀ (fgL : List FgPatchEntry) (_ : FgListLen32 fgL),
      simulateQ (sigVmImpl P sk) (sigFgFindMatchSpec ddhOp pos1 pos2 pos3 pos4? ss fgL) =
        Option.map (·.dk) <$>
          simulateQ (sigFullImpl P sk)
            (embedGdhSigDdh (findMGdh (fgEntryMatches pos1 pos2 pos3 pos4? ss) fgL))
  | [], _ => by simp [sigFgFindMatchSpec, findMGdh, embedGdhSigDdh_pure]
  | e :: rest, hL => by
      simp only [sigFgFindMatchSpec, findMGdh, embedGdhSigDdh_bind, simulateQ_bind, map_bind,
        sim_vm_sigFgEntryMatches hP sk ss h1 h2 h3 h4 (hL e (List.mem_cons_self ..))]
      refine congrArg _ (funext fun b => ?_)
      cases b
      · exact sim_vm_sigFgFindMatch hP sk ss h1 h2 h3 h4 rest
          (fun x hx => hL x (List.mem_cons_of_mem e hx))
      · simp [embedGdhSigDdh_pure]

/-! ### §3.3 State Relation, Step Equivalence, Loop Induction, & `gapSigEufCma_sigFunVMAdv_eq` -/

private def stripSigState {S : Setup} (b : QueryBudget) (st : Sig1KeyActiveSimState S) :
    Sig1KeyActiveSimState S :=
  { st with
    inner :=
      { st.inner with
        targetParty := effTargetOrd st.inner.targetParty b
        fg :=
          { st.inner.fg with
            base :=
              { st.inner.fg.base with
                sessions := st.inner.fg.base.sessions.map stripProv }
            advRoLog := [] } } }

private structure SigRel {S : Setup} (b : QueryBudget) (targetOrd mOn mOff rRo sSess : Nat)
    (vs : SigVMState S) (st : Sig1KeyActiveSimState S) : Prop where
  stEq     : vs.st = stripSigState b st
  targetEq : st.inner.targetParty = targetOrd
  stepInv  : SigStepInv S mOn mOff rRo sSess vs
  fg32     : FgListLen32 vs.st.inner.fg.fgL

private def projVm {S : Setup} (p : (KeyIndResponse × SigVMState S) × List Bytes) :
    KeyIndResponse × Sig1KeyActiveSimState S × List Bytes :=
  (p.1.1, p.1.2.st, p.2)

private def projRef {S : Setup} (b : QueryBudget)
    (p : (KeyIndResponse × Sig1KeyActiveSimState S) × List Bytes) :
    KeyIndResponse × Sig1KeyActiveSimState S × List Bytes :=
  (p.1.1, stripSigState b p.1.2, p.2)

private theorem beq_effTargetOrd_eq (n targetOrd : Nat) (b : QueryBudget)
    (hn : n < b.q_total + 1) :
    (n == effTargetOrd targetOrd b) = (n == targetOrd) := by
  unfold effTargetOrd
  by_cases hle : targetOrd ≤ b.q_total + 1
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
    have h1 : n ≠ b.q_total + 1 := Nat.ne_of_lt hn
    have h2 : n ≠ targetOrd := Nat.ne_of_lt (Nat.lt_trans hn (Nat.lt_of_not_le hle))
    simp [h1, h2]

private theorem spkBundleFlatIdx_ne (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) :
    (spkBundleFlatIdx S u j == S.N_spk_tot) = false := by
  have hLt : spkBundleFlatIdx S u j < S.N_spk_tot := by
    unfold spkBundleFlatIdx Setup.N_spk_tot
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right S.N_recv u.isLt
  exact beq_false_of_ne (Nat.ne_of_lt hLt)

private theorem initSessionSlotIdx_sendOPK_ne (S : Setup) (u : Fin S.N_id)
    (i : Fin S.N_send_opk) :
    (initSessionSlotIdx (.sendOPK u i) == S.N_send_tot) = false := by
  have hLt : initSessionSlotIdx (.sendOPK u i) < S.N_send_tot := by
    unfold initSessionSlotIdx Setup.N_send_tot Setup.N_send_opk_tot
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) ?_
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right S.N_send_opk u.isLt) (Nat.le_add_right _ _)
  exact beq_false_of_ne (Nat.ne_of_lt hLt)

private theorem initSessionSlotIdx_sendNoOPK_ne (S : Setup) (u : Fin S.N_id)
    (i : Fin S.N_send_no_opk) :
    (initSessionSlotIdx (.sendNoOPK u i) == S.N_send_tot) = false := by
  have hLt : initSessionSlotIdx (.sendNoOPK u i) < S.N_send_tot := by
    unfold initSessionSlotIdx Setup.N_send_tot Setup.N_send_no_opk_tot
    refine Nat.add_lt_add_left ?_ S.N_send_opk_tot
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right S.N_send_no_opk u.isLt
  exact beq_false_of_ne (Nat.ne_of_lt hLt)

private theorem supp_bind_pure_target {S : Setup}
    {mx : OracleComp SigDdhSimSpec (KeyIndResponse × FgKeyIndSimState S)}
    {st : Sig1KeyActiveSimState S} {p : KeyIndResponse × Sig1KeyActiveSimState S}
    (h : p ∈ support (mx >>= fun x => pure (x.1, { st with inner := { st.inner with fg := x.2 } }))) :
    p.2.inner.targetParty = st.inner.targetParty := by
  rw [mem_support_bind_iff] at h
  rcases h with ⟨_, _, hp⟩
  rw [supp_pure_eq hp]

private theorem sig1KeyActiveStep_targetParty {S : Setup} (maxLen : Nat) (gq : KeyIndQuery S)
    (st : Sig1KeyActiveSimState S) :
    ∀ p ∈ support (sig1KeyActiveStep S maxLen gq st),
      p.2.inner.targetParty = st.inner.targetParty := by
  intro p hMem
  unfold sig1KeyActiveStep at hMem
  split at hMem
  · rw [supp_pure_eq hMem]
  · cases gq with
    | initPrin _ =>
        dsimp only at hMem
        repeat' (first | split at hMem | refine supp_bind_elim hMem fun _ hMem => ?_)
        all_goals rw [supp_pure_eq hMem]
    | genSPK _ _ =>
        dsimp only at hMem
        split at hMem
        · rw [mem_support_bind_iff] at hMem
          rcases hMem with ⟨⟨_, _⟩, hT, hp⟩
          rw [supp_pure_eq hp]; dsimp only
          unfold sig1KeyTargetGenSpk at hT
          repeat' (first | split at hT | refine supp_bind_elim hT fun _ hT => ?_)
          all_goals rw [supp_pure_snd hT]
        · exact supp_bind_pure_target hMem
    | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
        dsimp only at hMem
        refine supp_bind_elim hMem fun fg' hRest => ?_
        cases fg' with
        | some _ => rw [supp_pure_eq hRest]
        | none => exact supp_bind_pure_target hRest
    | corruptIK _ | genOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
    | testSession _ | revealSessionKey _ | roQuery _ | revealDhSecrets
    | registerKey _ | revealSpkSk _ _ =>
        exact supp_bind_pure_target hMem

private theorem sigFgPatchOnline_fg32 {P : Primitives} (sk : Bytes)
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes}
    {fgL : List FgPatchEntry} {fgSess : List (Nat × FgPatchEntry)} {fgCtr : Nat}
    (h1 : FgPosLen32 pos1) (h2 : FgPosLen32 pos2) (h3 : FgPosLen32 pos3)
    (h4 : FgPosLen32Opt pos4?)
    (hL : FgListLen32 fgL) (msgs : List Bytes) :
    ∀ p ∈ support ((simulateQ (sigVmImpl P sk)
        (sigFgPatchOnlineSpec ddhOp pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr)).run msgs),
      FgListLen32 p.1.2.1 := by
  intro p hMem
  have hSup := mem_support_of_simulateQ_stateT (sigVmImpl P sk) _ msgs p.1 p.2 hMem
  rcases sigFgPatchOnlineSpec_support hSup with ⟨hEq, _, _⟩ | ⟨e, he1, he2, he3, he4, _, _, hEq, _, _⟩
  · rw [hEq]; exact hL
  · rw [hEq]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨he1 ▸ h1, he2 ▸ h2, he3 ▸ h3, he4 ▸ h4⟩
    · exact hL x hx'

private theorem evalDistEq_sigFgPatchOnline {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {maxLen : Nat} {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes}
    {fgL : List FgPatchEntry} {fgSess : List (Nat × FgPatchEntry)} {fgCtr : Nat}
    (h1 : FgPosLen32 pos1) (h2 : FgPosLen32 pos2) (h3 : FgPosLen32 pos3)
    (h4 : FgPosLen32Opt pos4?)
    (hL : FgListLen32 fgL) (hLen : fgL.length ≤ maxLen) (msgs : List Bytes) :
    EvalDistEq
      ((fun p => ((p.1.1, p.1.2.1), p.2)) <$>
        (simulateQ (sigVmImpl P sk)
          (sigFgPatchOnlineSpec ddhOp pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr)).run msgs)
      ((simulateQ (sigFullImpl P sk)
        (embedGdhSigDdh (fgPatch maxLen pos1 pos2 pos3 pos4? ss fgL))).run msgs) := by
  simp only [sigFgPatchOnlineSpec, fgPatch, List.take_of_length_le hLen, embedGdhSigDdh_bind,
    simulateQ_bind, sim_vm_sigFgFindMatch hP sk ss h1 h2 h3 h4 fgL hL,
    StateT.run_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
    pure_bind]
  refine EvalDistEq.bind_right _ fun p => ?_
  cases p.1 with
  | some e =>
      simp only [Option.map_some, simulateQ_pure, embedGdhSigDdh_pure, StateT.run_pure, pure_bind]
      exact EvalDistEq.rfl
  | none =>
      simp only [Option.map_none, simulateQ_bind, embedGdhSigDdh_bind, sim_full_embedGdh_unif,
        StateT.run_bind, simulateQ_pure, embedGdhSigDdh_pure, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      exact (evalDistEq_vm_sampleDRKey96VM P sk p.2).bind_left _ |>.trans (by
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
        exact EvalDistEq.rfl)

private theorem sigInitiateFinishSpec_fgList32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} (vs : SigVMState S) (sid : SessionId S) (uEntry : PrincipalEntry)
    (bundle : PreKeyBundleInput) (peer? : Option (Nat × PrincipalEntry)) (ekASk ss kemCt : Bytes)
    (hL : FgListLen32 vs.st.inner.fg.fgL) (msgs : List Bytes) :
    ∀ vs' r m',
      ((vs', r), m') ∈ support ((simulateQ (sigVmImpl P sk)
        (sigInitiateFinishSpec primSigDdhOp ddhOp vs sid uEntry bundle peer? ekASk ss kemCt)).run msgs) →
      FgListLen32 vs'.st.inner.fg.fgL := by
  intro vs' r m' hRun
  unfold sigInitiateFinishSpec at hRun
  refine run_bind_mem_elim hRun fun ekAPk m8 _ hRun => ?_
  refine run_bind_mem_elim hRun fun spkSk m9 _ hRun => ?_
  rcases sigComputePos_val_fg32 hP sk uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB with ⟨q1, hq1, hEq1⟩
  refine run_bind_val_elim hEq1 hRun fun hRun => ?_
  refine run_bind_val_elim (sim_vm_prim_val P sk (q := .x25519 ..) rfl) hRun fun hRun => ?_
  refine run_bind_val_elim (sim_vm_sigMkSecretPos P sk _).1 hRun fun hRun => ?_
  refine run_bind_val_elim (sim_vm_prim_val P sk (q := .x25519 ..) rfl) hRun fun hRun => ?_
  refine run_bind_val_elim (sim_vm_sigMkSecretPos P sk _).1 hRun fun hRun => ?_
  refine run_bind_mem_elim hRun fun pos4? m15 hP4 hRun => ?_
  refine run_bind_mem_elim hRun fun patchRes m16 hPatch hRun => ?_
  refine run_bind_mem_elim hRun fun partner? m17 _ hFin => ?_
  have h4 : FgPosLen32Opt pos4? := by
    cases hO : bundle.opkB? with
    | none =>
        unfold sigInitFinishPos4Spec at hP4; rw [hO] at hP4
        rw [run_pure_mem_eq hP4]; exact fun _ h => nomatch h
    | some op =>
        unfold sigInitFinishPos4Spec at hP4; rw [hO] at hP4
        refine run_bind_val_elim (sim_vm_prim_val P sk (q := .x25519 ..) rfl) hP4 fun hP4 => ?_
        refine run_bind_val_elim (sim_vm_sigMkSecretPos P sk _).1 hP4 fun hP4 => ?_
        rw [run_pure_mem_eq hP4]
        exact fun _ h => by cases h; exact Nat.le_of_eq (hP.x25519_len _ _)
  have hFg' := sigFgPatchOnline_fg32 (P := P) sk hq1
    (pos2 := .secret _ _) (pos3 := .secret _ _)
    (Nat.le_of_eq (hP.x25519_len _ _)) (Nat.le_of_eq (hP.x25519_len _ _))
    h4 hL m15 (patchRes, m16) hPatch
  cases partner? <;>
    exact run_bind_mem_elim hFin fun _ _ _ hEnd => by
      rw [run_pure_mem_fst hEnd]; exact hFg'

private theorem sigHandleInitiateSpec_fgList32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} (vs : SigVMState S) (isOpk : Bool) (sid : SessionId S)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (hL : FgListLen32 vs.st.inner.fg.fgL) (msgs : List Bytes) :
    ∀ vs' r m',
      ((vs', r), m') ∈ support ((simulateQ (sigVmImpl P sk)
        (sigHandleInitiateSpec primSigDdhOp ddhOp vs isOpk sid u bundle)).run msgs) →
      FgListLen32 vs'.st.inner.fg.fgL := by
  intro vs' r m' hRun
  unfold sigHandleInitiateSpec sigHandleInitiatePostKoskSpec at hRun
  refine run_bind_mem_elim hRun fun fg? m1 _ hRun => ?_
  cases fg? with
  | some _ => rw [run_pure_mem_fst hRun]; exact hL
  | none =>
      rcases mem_support_run_ite_bool hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
      · cases hSF : vs.st.inner.fg.base.sessions.find? fun s => s.sid == sid with
        | some _ => rw [hSF] at hRun; rw [run_pure_mem_fst hRun]; exact hL
        | none =>
        rw [hSF] at hRun
        cases hUF : vs.st.inner.fg.base.principals.find? fun e => e.1 == u.val with
        | none => rw [hUF] at hRun; rw [run_pure_mem_fst hRun]; exact hL
        | some uPair =>
        rw [hUF] at hRun
        refine run_bind_mem_elim hRun fun koskOk _ _ hRun => ?_
        rcases mem_support_run_ite_bool hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
        · refine run_bind_mem_elim hRun fun ekASk _ _ hRun => ?_
          refine run_bind_mem_elim hRun fun _ _ _ hRun => ?_
          refine run_bind_mem_elim hRun fun peer? _ _ hRun => ?_
          refine run_bind_mem_elim hRun fun sigOk _ _ hRun => ?_
          rcases mem_support_run_ite_bool hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
          · refine run_bind_mem_elim hRun fun enc? m7 _ hRun => ?_
            cases enc? with
            | none => rw [run_pure_mem_fst hRun]; exact hL
            | some enc =>
                exact sigInitiateFinishSpec_fgList32 hP sk vs sid uPair.2 bundle peer? ekASk enc.1 enc.2 hL m7 vs' r m' hRun
          · rw [run_pure_mem_fst hRun]; exact hL
        · rw [run_pure_mem_fst hRun]; exact hL
      · rw [run_pure_mem_fst hRun]; exact hL

private theorem sigAcceptFinishSpec_fgList32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (oEntry? : Option OpkEntry) (hdr : HandshakeHdr) (senderHonest : Bool) (dh4Check ss : Bytes)
    (hDh4 : isOpk = true → dh4Check.length ≤ 32)
    (hL : FgListLen32 vs.st.inner.fg.fgL) (msgs : List Bytes) :
    ∀ vs' r m',
      ((vs', r), m') ∈ support ((simulateQ (sigVmImpl P sk)
        (sigAcceptFinishSpec primSigDdhOp ddhOp vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr senderHonest dh4Check ss)).run msgs) →
      FgListLen32 vs'.st.inner.fg.fgL := by
  intro vs' r m' hRun
  unfold sigAcceptFinishSpec at hRun
  rcases sigComputePos_val_fg32 hP sk [] bEntry.spkSk hdr.ikAPk bEntry.spkPk with ⟨q1, hq1, hEq1⟩
  rcases sigComputePos_val_fg32 hP sk [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk with ⟨q2, hq2, hEq2⟩
  rcases sigComputePos_val_fg32 hP sk [] bEntry.spkSk hdr.ekAPk bEntry.spkPk with ⟨q3, hq3, hEq3⟩
  refine run_bind_val_elim hEq1 hRun fun hRun => ?_
  refine run_bind_val_elim hEq2 hRun fun hRun => ?_
  refine run_bind_val_elim hEq3 hRun fun hRun => ?_
  refine run_bind_mem_elim hRun fun pos4? m11 hP4 hRun => ?_
  refine run_bind_mem_elim hRun fun patchRes m12 hPatch hRun => ?_
  refine run_bind_mem_elim hRun fun partner? m13 _ hRun => ?_
  refine run_bind_mem_elim hRun fun _ _ _ hEnd => ?_
  have h4 : FgPosLen32Opt pos4? := by
    cases isOpk with
    | false =>
        unfold sigAcceptPos4Spec at hP4; simp only [Bool.false_eq_true, ↓reduceIte] at hP4
        rw [run_pure_mem_eq hP4]; exact fun _ h => nomatch h
    | true =>
        unfold sigAcceptPos4Spec at hP4; simp only [↓reduceIte] at hP4
        rw [simulateQ_map, (sim_vm_sigMkSecretPos P sk _).1, map_pure, StateT.run_pure,
          mem_support_pure_iff, Prod.mk.injEq] at hP4
        rw [hP4.1]; exact fun _ h => by cases h; exact hDh4 rfl
  have hFg' := sigFgPatchOnline_fg32 (P := P) sk hq1 hq2 hq3 h4 hL m11 (patchRes, m12) hPatch
  rw [run_pure_mem_fst hEnd]; exact hFg'

private theorem sigHandleAcceptSpec_fgList32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (sid : SessionId S) (hdr : HandshakeHdr)
    (hL : FgListLen32 vs.st.inner.fg.fgL) (msgs : List Bytes) :
    ∀ vs' r m',
      ((vs', r), m') ∈ support ((simulateQ (sigVmImpl P sk)
        (sigHandleAcceptSpec primSigDdhOp ddhOp vs isOpk k j thirdVal sid hdr)).run msgs) →
      FgListLen32 vs'.st.inner.fg.fgL := by
  intro vs' r m' hRun
  unfold sigHandleAcceptSpec sigHandleAcceptPostLookupSpec at hRun
  rcases mem_support_run_ite_bool hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
  · rw [run_pure_mem_fst hRun]; exact hL
  · rcases mem_support_run_ite_bool hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
    · rw [run_pure_mem_fst hRun]; exact hL
    · refine run_bind_mem_elim hRun fun p? _ _ hRun => ?_
      refine run_bind_mem_elim hRun fun _ _ _ hRun => ?_
      rcases mem_support_run_ite_bool hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
      · rw [run_pure_mem_fst hRun]; exact hL
      · cases hK : vs.st.inner.fg.base.principals.find? fun e => e.1 == k.val with
        | none => rw [hK] at hRun; rw [run_pure_mem_fst hRun]; exact hL
        | some kPair =>
        rw [hK] at hRun
        cases hB : vs.st.inner.fg.base.spkBundles.find? fun e => e.1 == (k.val, j.val) with
        | none => rw [hB] at hRun; rw [run_pure_mem_fst hRun]; exact hL
        | some bPair =>
        rw [hB] at hRun
        cases hOpkLk : sigAcceptOpkLookup vs isOpk k.val j.val thirdVal with
        | none => rw [hOpkLk] at hRun; rw [run_pure_mem_fst hRun]; exact hL
        | some oEntry? =>
        rw [hOpkLk] at hRun
        refine run_bind_mem_elim hRun fun _ _ _ hRun => ?_
        refine run_bind_mem_elim hRun fun _ _ _ hRun => ?_
        refine run_bind_mem_elim hRun fun _ _ _ hRun => ?_
        refine run_bind_mem_elim hRun fun dh4 _ hDh4 hRun => ?_
        refine run_bind_mem_elim hRun fun ss? m7 _ hRun => ?_
        rcases mem_support_run_ite_bool hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
        · cases ss? with
          | none => rw [run_pure_mem_fst hRun]; exact hL
          | some ss =>
              have hDh4Le : isOpk = true → dh4.length ≤ 32 := fun hT => by
                cases oEntry? with
                | none =>
                    simp only [sigAcceptOpkLookup, hT, ↓reduceIte] at hOpkLk
                    split at hOpkLk
                    · exact nomatch hOpkLk
                    · split at hOpkLk <;> exact nomatch hOpkLk
                | some _ =>
                    rw [sim_vm_prim_val P sk (q := .x25519 ..) rfl, StateT.run_pure,
                      mem_support_pure_iff, Prod.mk.injEq] at hDh4
                    rw [hDh4.1]; exact Nat.le_of_eq (hP.x25519_len _ _)
              exact sigAcceptFinishSpec_fgList32 hP sk vs isOpk k j thirdVal sid kPair.2 bPair.2 oEntry?
                hdr p?.isSome dh4 ss hDh4Le hL m7 vs' r m' hRun
        · rw [run_pure_mem_fst hRun]; exact hL

private theorem sigHandleRoQuerySpec_fgList32 {P : Primitives}
    (sk : Bytes) {S : Setup} (vs : SigVMState S) (secrets : Bytes)
    (hL : FgListLen32 vs.st.inner.fg.fgL) (msgs : List Bytes) :
    ∀ vs' r m',
      ((vs', r), m') ∈ support ((simulateQ (sigVmImpl P sk)
        (sigHandleRoQuerySpec primSigDdhOp ddhOp vs secrets)).run msgs) →
      FgListLen32 vs'.st.inner.fg.fgL := by
  intro vs' r m' hRun
  unfold sigHandleRoQuerySpec at hRun
  cases hPse : parseRoSecrets secrets with
  | none =>
      rw [hPse] at hRun
      cases hLk : decodeRoTreeHit (vs.roTree.lookup secrets) with
      | some _ => rw [hLk] at hRun; rw [run_pure_mem_fst hRun]; exact hL
      | none =>
          rw [hLk] at hRun
          refine run_bind_mem_elim hRun fun _ _ _ hEnd => ?_
          rw [run_pure_mem_fst hEnd]; exact hL
  | some t =>
      rcases t with ⟨d1, d2, d3, d4?, ss⟩
      rw [hPse] at hRun
      have hLens := parseRoSecrets_len32 hPse
      refine run_bind_val_elim (sim_vm_sigMkSecretPos P sk d1).1 hRun fun hRun => ?_
      refine run_bind_val_elim (sim_vm_sigMkSecretPos P sk d2).1 hRun fun hRun => ?_
      refine run_bind_val_elim (sim_vm_sigMkSecretPos P sk d3).1 hRun fun hRun => ?_
      have hFinish : ∀ {pos4? : Option FgPoS} {m0 : List Bytes}, FgPosLen32Opt pos4? →
          ((vs', r), m') ∈ support ((simulateQ (sigVmImpl P sk) (do
            match ← sigRoLookupShadowSpec ddhOp (.secret d1 (P.isCanonical d1))
              (.secret d2 (P.isCanonical d2)) (.secret d3 (P.isCanonical d3)) pos4? ss
              (decodeRoTreeHit (vs.roTree.lookup secrets)) vs.fgSess with
            | some dk => pure (vs, KeyIndResponse.drKeyResp dk)
            | none => do
                let dk ← sampleDRKey96VM
                let e : FgPatchEntry := ⟨.secret d1 (P.isCanonical d1), .secret d2 (P.isCanonical d2),
                  .secret d3 (P.isCanonical d3), pos4?, ss, dk⟩
                pure ({ st := { vs.st with inner := { vs.st.inner with fg :=
                          { vs.st.inner.fg with fgL := e :: vs.st.inner.fg.fgL } } },
                        roTree := vs.roTree.insert secrets (roTreeValToFVal (vs.fgCtr, dk)),
                        fgSess := vs.fgSess, fgCtr := vs.fgCtr + 1 }, .drKeyResp dk))).run m0) →
          FgListLen32 vs'.st.inner.fg.fgL := fun h4 hT =>
        run_bind_mem_elim hT fun hit? _ _ hT =>
          match hit? with
          | some _ => by rw [run_pure_mem_fst hT]; exact hL
          | none => run_bind_mem_elim hT fun _ _ _ hEnd => by
              rw [run_pure_mem_fst hEnd]
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hLens.1, hLens.2.1, hLens.2.2.1, h4⟩
              · exact hL x hx'
      cases d4? with
      | none =>
          dsimp only at hRun
          exact run_bind_val_elim (simulateQ_pure ..) hRun (hFinish fun _ h => nomatch h)
      | some d4 =>
          dsimp only at hRun
          exact run_bind_val_elim (by rw [simulateQ_map, (sim_vm_sigMkSecretPos P sk d4).1, map_pure])
            hRun (hFinish fun _ h => by cases h; exact hLens.2.2.2 d4 rfl)

private theorem sigHandleSpec_fgList32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} (targetOrdEff : Nat) (vs : SigVMState S) (gq : KeyIndQuery S)
    (hL : FgListLen32 vs.st.inner.fg.fgL) (msgs : List Bytes) :
    ∀ vs' r m',
      ((vs', r), m') ∈ support ((simulateQ (sigVmImpl P sk)
        (sigHandleSpec primSigDdhOp sigSignOp ddhOp targetOrdEff vs gq)).run msgs) →
      FgListLen32 vs'.st.inner.fg.fgL := by
  intro vs' r m' hRun
  unfold sigHandleSpec at hRun
  rcases mem_support_run_ite_bool hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
  · rw [run_pure_mem_fst hRun]; exact hL
  · have hUnch : ∀ {m : OracleComp (unifSpec + SigDdhW) (SigVMState S × KeyIndResponse)},
        (∀ q ∈ support m, q.1.st.inner.fg.fgL = vs.st.inner.fg.fgL) →
        ((vs', r), m') ∈ support ((simulateQ (sigVmImpl P sk) m).run msgs) →
        FgListLen32 vs'.st.inner.fg.fgL := fun hF hR => by
      rw [hF (vs', r) (mem_support_of_simulateQ_stateT (sigVmImpl P sk) _ msgs (vs', r) m' hR)]
      exact hL
    cases gq with
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _
    | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
        dsimp only at hRun
        refine hUnch (fun q hq => ?_) hRun
        dsimp only [sigHandleInitPrinSpec, sigHandleCorruptIKSpec, sigHandleGenSPKSpec,
          sigHandleGenOPKSpec, sigHandleTestSessSpec, sigHandleRevealSessSpec,
          sigHandleRegisterKeySpec, sigHandleRevealSpkSkSpec] at hq
        repeat' (first | split at hq | refine supp_bind_elim hq fun _ hq => ?_)
        all_goals rw [supp_pure_eq hq]
    | revealDhSecrets =>
        dsimp only at hRun; rw [run_pure_mem_fst hRun]; exact hL
    | initiateOPK u i bundle =>
        exact sigHandleInitiateSpec_fgList32 hP sk vs true (.sendOPK u i) u bundle hL msgs vs' r m' hRun
    | initiateNoOPK u i bundle =>
        exact sigHandleInitiateSpec_fgList32 hP sk vs false (.sendNoOPK u i) u bundle hL msgs vs' r m' hRun
    | acceptOPK k j o hdr =>
        exact sigHandleAcceptSpec_fgList32 hP sk vs true k j o.val (.recvOPK k j o) hdr hL msgs vs' r m' hRun
    | acceptNoOPK k j l hdr =>
        exact sigHandleAcceptSpec_fgList32 hP sk vs false k j l.val (.recvNoOPK k j l) hdr hL msgs vs' r m' hRun
    | roQuery secrets =>
        exact sigHandleRoQuerySpec_fgList32 sk vs secrets hL msgs vs' r m' hRun

private theorem sim_primBase_resolveSigPk (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) (hLen : ps.length ≤ S.N_dh)
    (hSigEq : ∀ e ∈ ps, e.2.ikSignPk = e.2.ikAPk) :
    simulateQ (primBaseImpl P) (resolveSigPkPrim S ps ikB) =
      pure (sigInitSigPkB ⟨ikB, 0, [], [], none, 0, [], []⟩
        (ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk)) := by
  rw [Common.KeyIndEquivLib.sim_primBase_resolveSigPk P S ps ikB hLen]
  cases hF : ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk with
  | none => rfl
  | some p => simp only [sigInitSigPkB, hSigEq p (List.mem_of_find?_eq_some hF)]

private theorem sim_primBase_isHonestUncorruptedPeer (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) (hLen : ps.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (isHonestUncorruptedPeerPrim S ps ikB) =
      pure (initHonestPeer (ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk)) := by
  rw [Common.KeyIndEquivLib.sim_primBase_isHonestUncorruptedPeer P S ps ikB hLen]
  cases ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk with
  | none => rfl
  | some p => cases hc : p.2.corrupted <;> simp [hc, initHonestPeer]

/-- O(1) pure-leaf equivalence for VM vs GDH-embedded RHS. -/
private theorem evalDistEq_vm_gdh_pure {P : Primitives} {sk : Bytes} {S : Setup}
    {b : QueryBudget} {vs' : SigVMState S} {st : Sig1KeyActiveSimState S}
    {fg' : FgKeyIndSimState S} {r1 r2 : KeyIndResponse} {msgs : List Bytes}
    (hr : r1 = r2)
    (hst : vs'.st = stripSigState b { st with inner := { st.inner with fg := fg' } }) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> (pure (vs', r1) : OracleComp (unifSpec + SigDdhW) _))).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg'') ← embedGdhSigDdh (pure (r2, fg'))
        pure (out, { st with inner := { st.inner with fg := fg'' } }))).run msgs) := by
  simp only [embedGdhSigDdh_pure, simulateQ_pure, StateT.run_pure, pure_bind, map_pure,
    Prod.swap_prod_mk, projVm, projRef, hr, hst]
  exact EvalDistEq.rfl

/-- O(1) pure-leaf equivalence for VM vs direct `SigDdhSimSpec` RHS. -/
private theorem evalDistEq_vm_direct_pure {P : Primitives} {sk : Bytes} {S : Setup}
    {b : QueryBudget} {vs' : SigVMState S} {st' : Sig1KeyActiveSimState S}
    {r1 r2 : KeyIndResponse} {msgs : List Bytes}
    (hr : r1 = r2) (hst : vs'.st = stripSigState b st') :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> (pure (vs', r1) : OracleComp (unifSpec + SigDdhW) _))).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (pure (r2, st'))).run msgs) := by
  simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.swap_prod_mk,
    projVm, projRef, hr, hst]
  exact EvalDistEq.rfl

/-- O(1) pure-unchanged leaf for VM vs GDH-embedded step equivalence. -/
private theorem evalDistEq_vm_gdh_pure_same {P : Primitives} {sk : Bytes} {S : Setup}
    {b : QueryBudget} {targetOrd mOn mOff rRo sSess : Nat}
    {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st) (resp : KeyIndResponse) (msgs : List Bytes) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> (pure (vs, resp) : OracleComp (unifSpec + SigDdhW) _))).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (pure (resp, st.inner.fg))
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) :=
  evalDistEq_vm_gdh_pure rfl hRel.stEq

/-- O(1) pure-unchanged leaf for VM vs direct `SigDdhSimSpec` step equivalence. -/
private theorem evalDistEq_vm_direct_pure_same {P : Primitives} {sk : Bytes} {S : Setup}
    {b : QueryBudget} {targetOrd mOn mOff rRo sSess : Nat}
    {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st) (resp : KeyIndResponse) (msgs : List Bytes) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> (pure (vs, resp) : OracleComp (unifSpec + SigDdhW) _))).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (pure (resp, st))).run msgs) :=
  evalDistEq_vm_direct_pure rfl hRel.stEq

/-- O(1) bind peel on VM (`Prod.swap <$> (mx >>= k)`). -/
private theorem vm_swap_bind {P : Primitives} {sk : Bytes} {α β γ δ : Type}
    (f : (γ × β) × List Bytes → δ)
    (mx : OracleComp (unifSpec + SigDdhW) α)
    (k : α → OracleComp (unifSpec + SigDdhW) (β × γ)) (msgs : List Bytes) :
    f <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> (mx >>= k))).run msgs =
      (simulateQ (sigVmImpl P sk) mx).run msgs >>= fun p =>
        f <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> k p.1)).run p.2 := by
  rw [map_bind, simulateQ_bind, StateT.run_bind, map_bind]

/-- O(1) bind peel on GDH-embedded RHS. -/
private theorem gdh_wrap_bind {P : Primitives} {sk : Bytes} {S : Setup} {α δ : Type}
    (f : (KeyIndResponse × Sig1KeyActiveSimState S) × List Bytes → δ)
    (st : Sig1KeyActiveSimState S)
    (mx : OracleComp GdhSimSpec α)
    (k : α → OracleComp GdhSimSpec (KeyIndResponse × FgKeyIndSimState S)) (msgs : List Bytes) :
    f <$> (simulateQ (sigFullImpl P sk) (do
      let (out, fg') ← embedGdhSigDdh (mx >>= k)
      pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs =
    (simulateQ (sigFullImpl P sk) (embedGdhSigDdh mx)).run msgs >>= fun p =>
      f <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (k p.1)
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run p.2 := by
  rw [embedGdhSigDdh_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]

/-- Zero-motive deterministic bind peel on VM LHS. -/
private theorem vm_swap_peel {P : Primitives} {sk : Bytes} {α β γ δ : Type}
    {f : (γ × β) × List Bytes → δ} {mx : OracleComp (unifSpec + SigDdhW) α} {v : α}
    {k : α → OracleComp (unifSpec + SigDdhW) (β × γ)} {msgs : List Bytes} {rhs : ProbComp δ}
    (hMx : simulateQ (sigVmImpl P sk) mx = pure v)
    (h : EvalDistEq (f <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> k v)).run msgs) rhs) :
    EvalDistEq (f <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> (mx >>= k))).run msgs) rhs := by
  rw [map_bind, simulateQ_bind, hMx, pure_bind]; exact h

/-- Zero-motive deterministic bind peel on GDH-embedded RHS. -/
private theorem gdh_wrap_peel {P : Primitives} {sk : Bytes} {S : Setup} {α δ : Type}
    {f : (KeyIndResponse × Sig1KeyActiveSimState S) × List Bytes → δ}
    {st : Sig1KeyActiveSimState S} {mx : OracleComp GdhSimSpec α} {v : α}
    {k : α → OracleComp GdhSimSpec (KeyIndResponse × FgKeyIndSimState S)}
    {msgs : List Bytes} {lhs : ProbComp δ}
    (hMx : simulateQ (sigFullImpl P sk) (embedGdhSigDdh mx) = pure v)
    (h : EvalDistEq lhs (f <$> (simulateQ (sigFullImpl P sk) (do
      let (out, fg') ← embedGdhSigDdh (k v)
      pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs)) :
    EvalDistEq lhs (f <$> (simulateQ (sigFullImpl P sk) (do
      let (out, fg') ← embedGdhSigDdh (mx >>= k)
      pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  rw [embedGdhSigDdh_bind, bind_assoc, simulateQ_bind, hMx, pure_bind]; exact h

/-- Zero-motive deterministic `embedPrim` bind peel on GDH-embedded RHS. -/
private theorem gdh_wrap_peel_prim {P : Primitives} {sk : Bytes} {S : Setup} {α δ : Type}
    {f : (KeyIndResponse × Sig1KeyActiveSimState S) × List Bytes → δ}
    {st : Sig1KeyActiveSimState S} {mx : OracleComp PrimBaseSpec α} {v : α}
    {k : α → OracleComp GdhSimSpec (KeyIndResponse × FgKeyIndSimState S)}
    {msgs : List Bytes} {lhs : ProbComp δ}
    (hMx : simulateQ (primBaseImpl P) mx = pure v)
    (h : EvalDistEq lhs (f <$> (simulateQ (sigFullImpl P sk) (do
      let (out, fg') ← embedGdhSigDdh (k v)
      pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs)) :
    EvalDistEq lhs (f <$> (simulateQ (sigFullImpl P sk) (do
      let (out, fg') ← embedGdhSigDdh (embedPrim (spec := gapDhOracleSpec) mx >>= k)
      pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  rw [embedGdhSigDdh_bind, bind_assoc, simulateQ_bind, StateT.run_bind,
    sim_full_embedGdh_prim, hMx, map_pure, pure_bind]
  exact h

/-- Zero-motive coupled bind peel on VM LHS + GDH-embedded RHS. -/
private theorem vm_gdh_bind_elim {P : Primitives} {sk : Bytes} {S : Setup} {b : QueryBudget}
    {α₁ α₂ : Type}
    {mx₁ : OracleComp (unifSpec + SigDdhW) α₁} {mx₂ : OracleComp GdhSimSpec α₂}
    {k₁ : α₁ → OracleComp (unifSpec + SigDdhW) (SigVMState S × KeyIndResponse)}
    {k₂ : α₂ → OracleComp GdhSimSpec (KeyIndResponse × FgKeyIndSimState S)}
    {st : Sig1KeyActiveSimState S} {msgs : List Bytes}
    (h : EvalDistEq
      ((simulateQ (sigVmImpl P sk) mx₁).run msgs >>= fun p =>
        projVm <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> k₁ p.1)).run p.2)
      ((simulateQ (sigFullImpl P sk) (embedGdhSigDdh mx₂)).run msgs >>= fun p =>
        projRef b <$> (simulateQ (sigFullImpl P sk) (do
          let (out, fg') ← embedGdhSigDdh (k₂ p.1)
          pure (out, { st with inner := { st.inner with fg := fg' } }))).run p.2)) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> (mx₁ >>= k₁))).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (mx₂ >>= k₂)
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  rw [vm_swap_bind, gdh_wrap_bind]; exact h

/-- Zero-motive guard eliminator: VM `if c then k1 else noneResp`, Ref `if !c then noneResp else k2`. -/
private theorem vm_gdh_guard_not {P : Primitives} {sk : Bytes} {S : Setup} {b : QueryBudget}
    {targetOrd mOn mOff rRo sSess : Nat} {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st) (c : Bool)
    {k1 : OracleComp (unifSpec + SigDdhW) (SigVMState S × KeyIndResponse)}
    {k2 : OracleComp GdhSimSpec (KeyIndResponse × FgKeyIndSimState S)} {msgs : List Bytes}
    (hk : c = true → EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> k1)).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh k2
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs)) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> (if c = true then k1 else pure (vs, .noneResp)))).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (if (!c) = true then pure (.noneResp, st.inner.fg) else k2)
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  cases c with
  | false => exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  | true => exact hk rfl

/-- Zero-motive guard eliminator: VM `if c then noneResp else k1`, Ref `if c then noneResp else k2`. -/
private theorem vm_gdh_guard_pos {P : Primitives} {sk : Bytes} {S : Setup} {b : QueryBudget}
    {targetOrd mOn mOff rRo sSess : Nat} {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st) (c : Bool)
    {k1 : OracleComp (unifSpec + SigDdhW) (SigVMState S × KeyIndResponse)}
    {k2 : OracleComp GdhSimSpec (KeyIndResponse × FgKeyIndSimState S)} {msgs : List Bytes}
    (hk : c = false → EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> k1)).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh k2
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs)) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> (if c = true then pure (vs, .noneResp) else k1))).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (if c = true then pure (.noneResp, st.inner.fg) else k2)
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  cases c with
  | true => exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  | false => exact hk rfl

private theorem evalDistEq_sigHandleRoQuery {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} {b : QueryBudget} {targetOrd mOn mOff rRo sSess : Nat}
    {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st)
    (hFgLen : vs.st.inner.fg.fgL.length ≤ b.q_total)
    (secrets : Bytes) (msgs : List Bytes) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> sigHandleRoQuerySpec primSigDdhOp ddhOp vs secrets)).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (fgRoQueryGdh b.q_total secrets st.inner.fg)
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  rcases vs with ⟨_, roTree, fgSess, fgCtr⟩
  rcases hRel with ⟨rfl, hTargetEq, hStepInv, hFg32⟩
  dsimp only [stripSigState] at hFg32 hFgLen
  unfold sigHandleRoQuerySpec fgRoQueryGdh
  dsimp only [stripSigState]
  cases hPse : parseRoSecrets secrets with
  | none =>
      have hLk := hStepInv.stInv.shadow.unparsed_ro secrets hPse
      dsimp only [stripSigState] at hLk
      cases hFind : st.inner.fg.rawRoCache.find? (fun p => p.1 == secrets) with
      | some p =>
          rw [hFind, Option.map_some] at hLk
          rw [hLk, decodeRoTreeHit_some_roTreeVal]
          exact evalDistEq_vm_gdh_pure rfl rfl
      | none =>
          rw [hFind, Option.map_none] at hLk
          rw [hLk]; dsimp only [decodeRoTreeHit]
          refine vm_gdh_bind_elim ?_
          rw [sim_full_embedGdh_unif]
          refine EvalDistEq.bind (evalDistEq_vm_sampleDRKey96VM P sk msgs) fun q => ?_
          exact evalDistEq_vm_gdh_pure rfl rfl
  | some t =>
      rcases t with ⟨d1, d2, d3, d4?, ss⟩
      have hLens := parseRoSecrets_len32 hPse
      have hHitSpec : (match decodeRoTreeHit (roTree.lookup secrets) with
          | none => roTree.lookup secrets = none
          | some p => roTree.lookup secrets = some (roTreeValToFVal p)) ∧
          (∀ hitTs hitDk, decodeRoTreeHit (roTree.lookup secrets) = some (hitTs, hitDk) →
            hitTs < fgCtr) := by
        cases hLk : roTree.lookup secrets with
        | none => exact ⟨rfl, fun _ _ h => nomatch h⟩
        | some v =>
            rcases hStepInv.stInv.shadow.parsed_below secrets v (by simp [hPse]) hLk with
              ⟨ctr', dk', rfl, hLt⟩
            rw [decodeRoTreeHit_some_roTreeVal]
            exact ⟨rfl, fun _ _ h => by
              simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hLt⟩
      let p1 := FgPoS.secret d1 (P.isCanonical d1)
      let p2 := FgPoS.secret d2 (P.isCanonical d2)
      let p3 := FgPoS.secret d3 (P.isCanonical d3)
      refine vm_swap_peel (sim_vm_sigMkSecretPos P sk d1).1 ?_
      refine vm_swap_peel (sim_vm_sigMkSecretPos P sk d2).1 ?_
      refine vm_swap_peel (sim_vm_sigMkSecretPos P sk d3).1 ?_
      refine gdh_wrap_peel (sim_vm_sigMkSecretPos P sk d1).2 ?_
      refine gdh_wrap_peel (sim_vm_sigMkSecretPos P sk d2).2 ?_
      refine gdh_wrap_peel (sim_vm_sigMkSecretPos P sk d3).2 ?_
      have hTail : ∀ (p4 : Option FgPoS) (h4 : FgPosLen32Opt p4)
          (hParsed : IsParsedEntry secrets ⟨p1, p2, p3, p4, ss, ⟨[], [], []⟩⟩),
          EvalDistEq
            (projVm <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> do
              match ← sigRoLookupShadowSpec ddhOp p1 p2 p3 p4 ss (decodeRoTreeHit (roTree.lookup secrets)) fgSess with
              | some dk => pure ({ st := stripSigState b st, roTree := roTree, fgSess := fgSess, fgCtr := fgCtr }, KeyIndResponse.drKeyResp dk)
              | none => do
                  let dk ← sampleDRKey96VM
                  let e : FgPatchEntry := ⟨p1, p2, p3, p4, ss, dk⟩
                  pure ({ st := { stripSigState b st with inner := { (stripSigState b st).inner with fg :=
                            { (stripSigState b st).inner.fg with fgL := e :: st.inner.fg.fgL } } },
                          roTree := roTree.insert secrets (roTreeValToFVal (fgCtr, dk)),
                          fgSess := fgSess, fgCtr := fgCtr + 1 }, .drKeyResp dk))).run msgs)
            (projRef b <$> (simulateQ (sigFullImpl P sk) (do
              let (out, fg') ← embedGdhSigDdh (do
                let x ← fgPatch b.q_total p1 p2 p3 p4 ss st.inner.fg.fgL
                pure (KeyIndResponse.drKeyResp x.1, { st.inner.fg with fgL := x.2, advRoLog := secrets :: st.inner.fg.advRoLog }))
              pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := fun p4 h4 hParsed => by
        have hSh := sigRoLookupShadow_eq_findM ddhOp hStepInv.stInv.shadow.listRel
          hParsed hHitSpec.1 hHitSpec.2
        dsimp only [stripSigState] at hSh
        unfold fgPatch
        rw [hSh, List.take_of_length_le hFgLen, bind_assoc]
        refine vm_gdh_bind_elim ?_
        rw [sim_vm_sigFgFindMatch hP sk ss (pos1 := p1) (pos2 := p2) (pos3 := p3)
          hLens.1 hLens.2.1 hLens.2.2.1 h4 _ hFg32, StateT.run_map, bind_map_eq]
        refine EvalDistEq.bind_right _ fun q => ?_
        cases q.1 with
        | some _ => dsimp only [Option.map_some]; rw [pure_bind]; exact evalDistEq_vm_gdh_pure rfl rfl
        | none =>
            dsimp only [Option.map_none]; rw [bind_assoc]
            refine vm_gdh_bind_elim ?_; rw [sim_full_embedGdh_unif]
            refine EvalDistEq.bind (evalDistEq_vm_sampleDRKey96VM P sk q.2) fun _ => ?_
            rw [pure_bind]; exact evalDistEq_vm_gdh_pure rfl rfl
      cases d4? with
      | none =>
          dsimp only
          refine vm_swap_peel (simulateQ_pure ..)
            (gdh_wrap_peel (by rw [embedGdhSigDdh_pure, simulateQ_pure]) ?_)
          exact hTail none (fun _ h => nomatch h) ⟨d1, d2, d3, none, ss, hPse, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial, rfl⟩
      | some d4 =>
          dsimp only
          refine vm_swap_peel (by rw [simulateQ_map, (sim_vm_sigMkSecretPos P sk d4).1, map_pure])
            (gdh_wrap_peel (by rw [embedGdhSigDdh_map, simulateQ_map, (sim_vm_sigMkSecretPos P sk d4).2, map_pure]) ?_)
          exact hTail (some (.secret d4 (P.isCanonical d4))) (fun _ h => by cases h; exact hLens.2.2.2 d4 rfl)
            ⟨d1, d2, d3, some d4, ss, hPse, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩

private theorem sim_full_computeTwoSideOrPairPos_ek {P : Primitives} (sk : Bytes)
    {ekSk ekPk pkB : Bytes} (hEkNe : (!ekSk.isEmpty) = true) :
    simulateQ (sigFullImpl P sk)
      (embedGdhSigDdh (computeTwoSideOrPairPos ekSk [] ekPk pkB)) =
      pure (.secret (P.x25519 ekSk pkB) (P.isCanonical (P.x25519 ekSk pkB))) := by
  simp only [computeTwoSideOrPairPos, hEkNe, ↓reduceIte, embedGdhSigDdh_bind,
    simulateQ_bind, sim_full_gdhPrimQ_val P sk (q := .x25519 ..) rfl,
    pure_bind, (sim_vm_sigMkSecretPos P sk _).2]

private theorem evalDistEq_sigHandleInitiate {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} {b : QueryBudget} {targetOrd mOn mOff rRo sSess : Nat}
    {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st)
    (hFgLen : vs.st.inner.fg.fgL.length ≤ b.q_total)
    (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (hNotTgt : (initSessionSlotIdx sid == S.N_send_tot) = false)
    (hNotFg : st.inner.forgery = none) (msgs : List Bytes) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> sigHandleInitiateSpec primSigDdhOp ddhOp vs isOpk sid u bundle)).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let forgery' ← _root_.SignalPqxdh.Security.embedPrim (spec := sigAndDdhSpec)
          (extractBundleForgeryActivePrim S st.resolvedPrin? st.inner.targetPk
            st.inner.fg.base.principals st.inner.fg.base.spkBundles bundle st.inner.forgery)
        if forgery'.isSome then
          pure (.noneResp, { st with inner := { st.inner with forgery := forgery' } })
        else
          let (out, fg') ← embedGdhSigDdh
            (if (if isOpk then bundle.opkB?.isNone else bundle.opkB?.isSome) then
              pure (.noneResp, st.inner.fg)
            else
              fgRunInitiateGdh false S.N_send_tot S b.q_total [] sid u bundle st.inner.fg)
          pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  rcases vs with ⟨_, roTree, fgSess, fgCtr⟩
  rcases hRel with ⟨rfl, hTargetEq, hStepInv, hFg32⟩
  rcases st with ⟨rp, ⟨fg, tp, tpk, sb, forg⟩⟩
  dsimp only at hNotFg; subst hNotFg
  let st : Sig1KeyActiveSimState S := ⟨rp, ⟨fg, tp, tpk, sb, none⟩⟩
  let hRel : SigRel b targetOrd mOn mOff rRo sSess
      ⟨stripSigState b st, roTree, fgSess, fgCtr⟩ st := ⟨rfl, hTargetEq, hStepInv, hFg32⟩
  dsimp only [st, stripSigState] at hFg32 hFgLen ⊢
  have hPdh : fg.base.principals.length ≤ S.N_dh := hStepInv.stInv.prin_len_le_N_dh
  have hSdh : fg.base.spkBundles.length ≤ S.N_dh := hStepInv.stInv.spk_len_le_N_dh
  have hOdh : fg.base.opkEntries.length ≤ S.N_dh := hStepInv.stInv.opk_len_le_N_dh
  have hRtot : fg.base.respSessions.length ≤ S.N_sess_tot :=
    hStepInv.stInv.resp_len_le_N_sess_tot
  unfold sigHandleInitiateSpec
  dsimp only [stripSigState]
  rw [vm_swap_bind, sim_vm_extractForgery P sk S _ _ _ _ bundle msgs hPdh]
  rw [simulateQ_bind, StateT.run_bind, map_bind]
  refine EvalDistEq.bind_right _ fun p1 => ?_
  cases hFg1 : p1.1 with
  | some fg =>
      simp only [Option.isSome_some, ↓reduceIte]
      exact evalDistEq_vm_direct_pure rfl rfl
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hOpkCond : (if isOpk then bundle.opkB?.isNone else bundle.opkB?.isSome) =
          !(if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome) := by
        cases isOpk <;> cases bundle.opkB? <;> rfl
      rw [hOpkCond]
      refine vm_gdh_guard_not hRel _ fun _ => ?_
      unfold fgRunInitiateGdh
      have hSessAny : ((fg.base.sessions.map stripProv).find? fun s => s.sid == sid).isSome =
          fg.base.sessions.any fun s => s.sid == sid := by
        rw [list_isSome_find?_eq_any, List.any_map]; rfl
      cases hSF : (fg.base.sessions.map stripProv).find? fun s => s.sid == sid with
      | some _ =>
          have hAnyT : fg.base.sessions.any (fun s => s.sid == sid) = true := by
            rw [← hSessAny, hSF]; rfl
          simp only [hAnyT, ↓reduceIte]
          exact evalDistEq_vm_gdh_pure_same hRel .noneResp p1.2
      | none =>
          have hAnyF : fg.base.sessions.any (fun s => s.sid == sid) = false := by
            rw [← hSessAny, hSF]; rfl
          simp only [hAnyF, Bool.false_eq_true, ↓reduceIte]
          cases fg.base.principals.find? fun e => e.1 == u.val with
          | none => dsimp only; exact evalDistEq_vm_gdh_pure_same hRel .noneResp p1.2
          | some uPair =>
          rcases uPair with ⟨_, uEntry⟩
          dsimp only
          refine vm_gdh_bind_elim ?_
          rw [sim_vm_koskBundleOk P sk S _ _ _ _ bundle p1.2 hPdh hSdh hOdh]
          refine EvalDistEq.bind_right _ fun p2 => ?_
          refine vm_gdh_guard_not hRel p2.1 fun _ => ?_
          simp only [hNotTgt, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          unfold sigHandleInitiatePostKoskSpec
          dsimp only [stripSigState]
          refine vm_gdh_bind_elim ?_
          rw [sim_full_embedGdh_unif]
          refine evalDistEq_bind_support (evalDistEq_vm_sampleBytes_32 P sk p2.2) fun qEk hqEk => ?_
          have hEkNe : (!qEk.1.isEmpty) = true := by
            simp only [map_eq_bind_pure_comp, mem_support_bind_iff,
              Function.comp_apply, mem_support_pure_iff] at hqEk
            rcases hqEk with ⟨bs, hbs, hEq⟩
            have hL : qEk.1.length = 32 := (congrArg Prod.fst hEq) ▸ sampleScalar32_len hbs
            cases hQ : qEk.1 with | nil => simp [hQ] at hL | cons _ _ => rfl
          refine vm_gdh_bind_elim ?_
          rw [sim_full_embedGdh_unif]
          refine evalDistEq_bind_support (evalDistEq_vm_sampleBytes_32 P sk qEk.2) fun qKm _ => ?_
          have hSigEq : ∀ e ∈ fg.base.principals, e.2.ikSignPk = e.2.ikAPk :=
            fun e he => (hStepInv.stInv.prin_sig_eq e he).2
          refine vm_swap_peel (simM_findHonestPrinSpec P (sigVmImpl P sk) (fun _ _ => sim_vm_prim_val P sk) ..) ?_
          refine vm_swap_peel (simM_checkBundleSigsSpec P (sigVmImpl P sk) (fun _ _ => sim_vm_prim_val P sk) ..) ?_
          refine gdh_wrap_peel_prim (sim_primBase_resolveSigPk P S _ bundle.ikB hPdh hSigEq) ?_
          refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .sigVerify ..) rfl) ?_
          refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .sigVerify ..) rfl) ?_
          have hSigPkEq : sigInitSigPkB bundle
              (fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) =
              sigInitSigPkB ⟨bundle.ikB, 0, [], [], none, 0, [], []⟩
              (fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) := by
            cases fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk <;> rfl
          rw [hSigPkEq]
          refine vm_gdh_guard_not hRel _ fun _ => ?_
          refine vm_swap_peel (sim_vm_prim_val P sk (q := .kemEncaps ..) rfl) ?_
          refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .kemEncaps ..) rfl) ?_
          cases P.kemEncaps bundle.pqspkB qKm.1 with
          | none => exact evalDistEq_vm_gdh_pure_same hRel .noneResp qKm.2
          | some enc =>
          rcases enc with ⟨ss, kemCt⟩
          unfold sigInitiateFinishSpec
          dsimp only [stripSigState]
          refine vm_swap_peel (sim_vm_prim_val P sk (q := .x25519Base _) rfl) ?_
          refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .x25519Base _) rfl) ?_
          refine vm_gdh_bind_elim ?_
          rw [sim_vm_lookupSpkSk P sk S _ _ bundle.spkB qKm.2 hSdh]
          refine EvalDistEq.bind_right _ fun qSpk => ?_
          rcases sigComputePos_val_fg32 hP sk uEntry.secIKA0 qSpk.1 uEntry.ikAPk bundle.spkB with
            ⟨pos1, hPos1, hPos1Eq⟩
          have hPos1Gdh := (sim_vm_sigComputePos P sk uEntry.secIKA0 qSpk.1 uEntry.ikAPk bundle.spkB).symm.trans hPos1Eq
          have hPos2Gdh := sim_full_computeTwoSideOrPairPos_ek (P := P) sk (ekPk := P.x25519Base qEk.1) (pkB := bundle.ikB) hEkNe
          have hPos3Gdh := sim_full_computeTwoSideOrPairPos_ek (P := P) sk (ekPk := P.x25519Base qEk.1) (pkB := bundle.spkB) hEkNe
          have hPos4 : ∃ pos4? : Option FgPoS,
              FgPosLen32Opt pos4? ∧
              simulateQ (sigVmImpl P sk) (sigInitFinishPos4Spec primSigDdhOp qEk.1 bundle.opkB?) = pure pos4? ∧
              simulateQ (sigFullImpl P sk) (embedGdhSigDdh (computeOptPos qEk.1 (P.x25519Base qEk.1)
                (bundle.opkB?.map fun x => ([], x.2)))) = pure pos4? := by
            cases bundle.opkB? with
            | none =>
                exact ⟨none, (fun _ h => nomatch h), rfl, by simp [computeOptPos, embedGdhSigDdh_pure]⟩
            | some op =>
                refine ⟨some (.secret (P.x25519 qEk.1 op.2) (P.isCanonical (P.x25519 qEk.1 op.2))),
                  (fun _ h => by cases h; exact Nat.le_of_eq (hP.x25519_len _ _)), ?_, ?_⟩
                · simp only [sigInitFinishPos4Spec, simulateQ_bind,
                    sim_vm_prim_val P sk (q := .x25519 ..) rfl, pure_bind,
                    (sim_vm_sigMkSecretPos P sk _).1, simulateQ_pure]
                · simp only [Option.map_some, computeOptPos, computeTwoSideOrPairPos,
                    hEkNe, ↓reduceIte, map_eq_bind_pure_comp, embedGdhSigDdh_bind,
                    simulateQ_bind, sim_full_gdhPrimQ_val P sk (q := .x25519 ..) rfl,
                    pure_bind, (sim_vm_sigMkSecretPos P sk _).2,
                    Function.comp_apply, embedGdhSigDdh_pure, simulateQ_pure]
          rcases hPos4 with ⟨pos4?, hPos4_32, hPos4Vm, hPos4Gdh⟩
          refine vm_swap_peel hPos1Eq ?_
          refine vm_swap_peel (sim_vm_prim_val P sk (q := .x25519 ..) rfl) ?_
          refine vm_swap_peel (sim_vm_sigMkSecretPos P sk _).1 ?_
          refine vm_swap_peel (sim_vm_prim_val P sk (q := .x25519 ..) rfl) ?_
          refine vm_swap_peel (sim_vm_sigMkSecretPos P sk _).1 ?_
          refine vm_swap_peel hPos4Vm ?_
          refine gdh_wrap_peel hPos1Gdh ?_
          refine gdh_wrap_peel hPos2Gdh ?_
          refine gdh_wrap_peel hPos3Gdh ?_
          refine gdh_wrap_peel hPos4Gdh ?_
          refine vm_gdh_bind_elim ?_
          have hPatchEq := evalDistEq_sigFgPatchOnline hP sk hPos1
            (pos2 := .secret (P.x25519 qEk.1 bundle.ikB) (P.isCanonical (P.x25519 qEk.1 bundle.ikB)))
            (pos3 := .secret (P.x25519 qEk.1 bundle.spkB) (P.isCanonical (P.x25519 qEk.1 bundle.spkB)))
            (Nat.le_of_eq (hP.x25519_len _ _)) (Nat.le_of_eq (hP.x25519_len _ _))
            hPos4_32 hFg32 hFgLen
            (fgSess := fgSess) (fgCtr := fgCtr) (ss := ss) qSpk.2
          refine evalDistEq_bind_of_proj (fun p => ((p.1.1, p.1.2.1), p.2)) id
            (by simpa using hPatchEq) fun a _ c _ hac => ?_
          rcases a with ⟨⟨drK, fgL', fgSess', fgCtr'⟩, ma⟩
          rcases c with ⟨⟨drK2, fgL2'⟩, mc⟩
          simp only [id_eq, Prod.mk.injEq] at hac
          rcases hac with ⟨⟨rfl, rfl⟩, rfl⟩
          rcases sim_primBase_checkBundleProvenance P S
            fg.base.principals fg.base.spkBundles
            fg.base.opkEntries bundle hPdh with ⟨⟨b1, b2, b3⟩, hProv⟩
          refine gdh_wrap_peel_prim (sim_primBase_isHonestUncorruptedPeer P S _ bundle.ikB hPdh) ?_
          refine gdh_wrap_peel_prim hProv ?_
          have hFreshEq : initFresh (fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) =
              (initHonestPeer (fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk)).isSome := by
            cases fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk with
            | none => rfl
            | some p => cases hc : p.2.corrupted <;> simp [hc, initFresh, initHonestPeer]
          rw [hFreshEq]
          let sBase : KeyIndInitiatorEntry S := {
            sid := sid,
            honestPeer := initHonestPeer (fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk),
            peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
            peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
            spkHonest := b1, opkHonest := b2, pqspkHonest := b3,
            ekASk := qEk.1,
            fresh := (initHonestPeer (fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk)).isSome,
            drKeyReal := drK, drKeyRand := drK,
            hdr := ⟨uEntry.ikAPk, P.x25519Base qEk.1, bundle.spkId,
              bundle.opkB?.map Prod.fst, bundle.pqspkId, kemCt⟩,
            tested := false }
          have hPart := sim_vm_findPartner_resp P sk fg.base.respSessions sBase ma hRtot
          dsimp only [stripProv, sBase] at hPart
          unfold chooseInitPartnerDrKeyRandGdh
          rw [bind_assoc]
          refine vm_gdh_bind_elim ?_
          rw [hPart, sim_full_embedGdh_prim, bind_map_eq, bind_map_eq]
          refine EvalDistEq.bind_right _ fun optR => ?_
          have hFinPr := sim_primBase_findHonestPrincipal P S fg.base.principals bundle.ikB hPdh
          cases optR with
          | some _ =>
              dsimp only; rw [pure_bind, pure_bind]
              refine gdh_wrap_peel_prim hFinPr ?_
              cases fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk <;>
                exact evalDistEq_vm_gdh_pure rfl rfl
          | none =>
              dsimp only; refine vm_gdh_bind_elim ?_; rw [sim_full_embedGdh_unif]
              refine EvalDistEq.bind (evalDistEq_vm_sampleDRKey96VM P sk ma) fun _ => ?_
              refine gdh_wrap_peel_prim hFinPr ?_
              cases fg.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk <;>
                exact evalDistEq_vm_gdh_pure rfl rfl

private theorem evalDistEq_sigAcceptFinish {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} {b : QueryBudget} {targetOrd mOn mOff rRo sSess : Nat}
    {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st)
    (hFgLen : vs.st.inner.fg.fgL.length ≤ b.q_total)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (ss : Bytes)
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS}
    (hp1 : FgPosLen32 pos1) (hp2 : FgPosLen32 pos2) (hp3 : FgPosLen32 pos3) (hp4 : FgPosLen32Opt pos4?)
    (fgOf : List FgPatchEntry → KeyIndRespEntry S → FgKeyIndSimState S)
    (hFgUpd : ∀ fgL' fgSess' fgCtr' respE,
      (mkSigAcceptState vs isOpk k j thirdVal hdr fgL' fgSess' fgCtr' respE).st =
        stripSigState b { st with inner := { st.inner with fg := fgOf fgL' respE } })
    (msgs : List Bytes) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> do
          let p ←
            sigFgPatchOnlineSpec ddhOp pos1 pos2 pos3 pos4? ss st.inner.fg.fgL vs.fgSess vs.fgCtr
          let respBase := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr
            (st.inner.fg.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk).isSome
            p.1 p.1
          let partner? ← findPartnerSpec primSigDdhOp PartnerFields.ofInit
            (st.inner.fg.base.sessions.map stripProv) (.ofResp respBase)
          let drKeyRand ← (match partner? with
            | some s => pure s.drKeyRand
            | none => sampleDRKey96VM)
          let respE := { respBase with drKeyRand := drKeyRand }
          pure (mkSigAcceptState vs isOpk k j thirdVal hdr p.2.1 p.2.2.1 p.2.2.2 respE,
            if (st.inner.fg.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk).isSome
            then .acceptFreshResp else .drKeyResp p.1))).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (do
          let q ← fgPatch b.q_total pos1 pos2 pos3 pos4? ss st.inner.fg.fgL
          let senderHonestOpt ← embedPrim (findHonestPrincipalPrim S st.inner.fg.base.principals hdr.ikAPk)
          let drKeyRand ← choosePartnerDrKeyRandGdh st.inner.fg.base.sessions
            { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
              opkPk? := if isOpk then oEntry?.map (·.opkPk) else none,
              pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonestOpt.isSome,
              drKeyReal := q.1, drKeyRand := q.1 }
          let respE : KeyIndRespEntry S :=
            { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
              opkPk? := if isOpk then oEntry?.map (·.opkPk) else none,
              pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonestOpt.isSome,
              drKeyReal := q.1, drKeyRand := drKeyRand }
          match senderHonestOpt with
          | some _ => pure (.acceptFreshResp, fgOf q.2 respE)
          | none => pure (.drKeyResp q.1, fgOf q.2 respE))
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  have hPrinEq : vs.st.inner.fg.base.principals = st.inner.fg.base.principals := by rw [hRel.stEq]; rfl
  have hFgEq : vs.st.inner.fg.fgL = st.inner.fg.fgL := by rw [hRel.stEq]; rfl
  have hSessEq : vs.st.inner.fg.base.sessions = st.inner.fg.base.sessions.map stripProv := by
    rw [hRel.stEq]; rfl
  have hPdh : st.inner.fg.base.principals.length ≤ S.N_dh := hPrinEq ▸ hRel.stepInv.stInv.prin_len_le_N_dh
  have hSessDh : st.inner.fg.base.sessions.length ≤ S.N_dh := by
    have h := hRel.stepInv.stInv.sess_len_le_N_dh hRel.stepInv.sendOnly
    rw [hSessEq, List.length_map] at h; exact h
  refine vm_gdh_bind_elim ?_
  have hPatchEq := evalDistEq_sigFgPatchOnline hP sk hp1 hp2 hp3
    (pos4? := pos4?) hp4 (hFgEq ▸ hRel.fg32)
    (hFgEq ▸ hFgLen) (fgSess := vs.fgSess) (fgCtr := vs.fgCtr) (ss := ss) msgs
  refine evalDistEq_bind_of_proj (fun p => ((p.1.1, p.1.2.1), p.2)) id
    (by simpa using hPatchEq) fun a _ c _ hac => ?_
  rcases a with ⟨⟨drK, fgL', fgSess', fgCtr'⟩, ma⟩
  rcases c with ⟨⟨drK2, fgL2'⟩, mc⟩
  simp only [id_eq, Prod.mk.injEq] at hac
  rcases hac with ⟨⟨rfl, rfl⟩, rfl⟩
  refine gdh_wrap_peel_prim (sim_primBase_findHonestPrincipal P S _ hdr.ikAPk hPdh) ?_
  unfold choosePartnerDrKeyRandGdh
  rw [bind_assoc]
  refine vm_gdh_bind_elim ?_
  rw [sim_vm_findPartner_init P sk st.inner.fg.base.sessions _ ma hSessDh,
    sim_full_embedGdh_prim, bind_map_eq, bind_map_eq]
  dsimp only [mkAcceptRespEntry]
  refine EvalDistEq.bind_right _ fun optS => ?_
  cases optS with
  | some s0 =>
      simp only [Option.map_some, stripProv]; rw [pure_bind, pure_bind]
      cases st.inner.fg.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk <;>
        exact evalDistEq_vm_gdh_pure rfl (hFgUpd fgL' fgSess' fgCtr' _)
  | none =>
      simp only [Option.map_none]
      refine vm_gdh_bind_elim ?_; rw [sim_full_embedGdh_unif]
      refine EvalDistEq.bind (evalDistEq_vm_sampleDRKey96VM P sk ma) fun qDk => ?_
      cases st.inner.fg.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk <;>
        exact evalDistEq_vm_gdh_pure rfl (hFgUpd fgL' fgSess' fgCtr' _)

private theorem sim_vm_acceptKoskOk (P : Primitives) (sk : Bytes)
    (advKeyPows : List (Bytes × Bytes)) (ikAPk : Bytes) (x : Option (Nat × PrincipalEntry)) :
    simulateQ (sigVmImpl P sk) (if x.isSome then pure true
      else isAdvRegSpec primSigDdhOp (advKeyPows.map fun p => (p.2, p.1)) ikAPk) =
    pure (x.isSome || isAdvRegisteredPows advKeyPows (P.pow8 ikAPk)) := by
  cases x <;> simp [simM_isAdvRegSpec P (sigVmImpl P sk) (fun _ _ => sim_vm_prim_val P sk)]

private theorem seenKyber_decide_eq_contains
    (seen : List (Nat × UInt32 × UInt32 × Bytes)) (entry : Nat × UInt32 × UInt32 × Bytes) :
    decide (entry ∈ seen) = seen.contains entry := by
  simp []

private theorem peel_accept_pos123 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} {b : QueryBudget} {st : Sig1KeyActiveSimState S}
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (hdr : HandshakeHdr)
    {k1 : FgPoS → FgPoS → FgPoS → OracleComp (unifSpec + SigDdhW) (SigVMState S × KeyIndResponse)}
    {k2 : FgPoS → FgPoS → FgPoS → OracleComp GdhSimSpec (KeyIndResponse × FgKeyIndSimState S)}
    (msgs : List Bytes)
    (hk : ∀ {p1 p2 p3 : FgPoS}, FgPosLen32 p1 → FgPosLen32 p2 → FgPosLen32 p3 →
      EvalDistEq
        (projVm <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> k1 p1 p2 p3)).run msgs)
        (projRef b <$> (simulateQ (sigFullImpl P sk) (do
          let (out, fg') ← embedGdhSigDdh (k2 p1 p2 p3)
          pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs)) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk) (Prod.swap <$> do
        let p1 ← sigComputePosSpec primSigDdhOp [] bEntry.spkSk hdr.ikAPk bEntry.spkPk
        let p2 ← sigComputePosSpec primSigDdhOp [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk
        let p3 ← sigComputePosSpec primSigDdhOp [] bEntry.spkSk hdr.ekAPk bEntry.spkPk
        k1 p1 p2 p3)).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (do
          let p1 ← computeTwoSideOrPairPos [] bEntry.spkSk hdr.ikAPk bEntry.spkPk
          let p2 ← computeTwoSideOrPairPos [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk
          let p3 ← computeTwoSideOrPairPos [] bEntry.spkSk hdr.ekAPk bEntry.spkPk
          k2 p1 p2 p3)
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  rcases sigComputePos_val_fg32 hP sk [] bEntry.spkSk hdr.ikAPk bEntry.spkPk with ⟨p1, hp1, hE1⟩
  rcases sigComputePos_val_fg32 hP sk [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk with ⟨p2, hp2, hE2⟩
  rcases sigComputePos_val_fg32 hP sk [] bEntry.spkSk hdr.ekAPk bEntry.spkPk with ⟨p3, hp3, hE3⟩
  refine vm_swap_peel hE1 (vm_swap_peel hE2 (vm_swap_peel hE3 ?_))
  refine gdh_wrap_peel ((sim_vm_sigComputePos P sk [] bEntry.spkSk hdr.ikAPk bEntry.spkPk).symm.trans hE1) ?_
  refine gdh_wrap_peel ((sim_vm_sigComputePos P sk [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk).symm.trans hE2) ?_
  refine gdh_wrap_peel ((sim_vm_sigComputePos P sk [] bEntry.spkSk hdr.ekAPk bEntry.spkPk).symm.trans hE3) ?_
  exact hk hp1 hp2 hp3

private theorem evalDistEq_sigHandleAcceptOPK {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} {b : QueryBudget} {targetOrd mOn mOff rRo sSess : Nat}
    {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st)
    (hFgLen : vs.st.inner.fg.fgL.length ≤ b.q_total)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr)
    (msgs : List Bytes) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> sigHandleAcceptSpec primSigDdhOp ddhOp vs true k j o.val (.recvOPK k j o) hdr)).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (fgRunAcceptOPKGdh S b.q_total k j o hdr st.inner.fg)
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  rcases vs with ⟨_, roTree, fgSess, fgCtr⟩
  rcases hRel with ⟨rfl, hTargetEq, hStepInv, hFg32⟩
  let hRel : SigRel b targetOrd mOn mOff rRo sSess
      ⟨stripSigState b st, roTree, fgSess, fgCtr⟩ st := ⟨rfl, hTargetEq, hStepInv, hFg32⟩
  have hPdh : st.inner.fg.base.principals.length ≤ S.N_dh := hStepInv.stInv.prin_len_le_N_dh
  unfold sigHandleAcceptSpec sigAcceptHdrOk fgRunAcceptOPKGdh
  dsimp only [stripSigState]; simp only [↓reduceIte]
  refine vm_gdh_guard_pos hRel _ fun _ => vm_gdh_guard_pos hRel _ fun _ => ?_
  refine vm_swap_peel (simM_findHonestPrinSpec P (sigVmImpl P sk) (fun _ _ => sim_vm_prim_val P sk) ..) ?_
  refine vm_swap_peel (sim_vm_acceptKoskOk P sk st.inner.fg.advKeyPows hdr.ikAPk _) ?_
  refine gdh_wrap_peel_prim (sim_primBase_koskSenderOk P S _ _ hdr.ikAPk hPdh) ?_
  refine vm_gdh_guard_pos hRel _ fun _ => ?_
  cases st.inner.fg.base.principals.find? fun e => e.1 == k.val with
  | none => exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  | some kPair =>
  rcases kPair with ⟨_, kEntry⟩
  cases st.inner.fg.base.spkBundles.find? fun e => e.1 == (k.val, j.val) with
  | none => exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  | some bPair =>
  rcases bPair with ⟨_, bEntry⟩
  dsimp only [sigAcceptOpkLookup]
  cases st.inner.fg.base.opkEntries.find? fun e => e.1 == (k.val, j.val, o.val) with
  | none => exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  | some oPair =>
  rcases oPair with ⟨_, oEntry⟩
  cases hc : oEntry.consumed with
  | true => simp only [hc, ↓reduceIte]; exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  | false =>
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  unfold sigHandleAcceptPostLookupSpec checkAndMarkKyberBaseKeySeen
  dsimp only [stripSigState]
  refine vm_swap_peel (sim_vm_prim_val P sk (q := .isCanonical _) rfl)
    (vm_swap_peel (sim_vm_prim_val P sk (q := .x25519 ..) rfl)
    (vm_swap_peel (sim_vm_prim_val P sk (q := .x25519 ..) rfl)
    (vm_swap_peel (sim_vm_prim_val P sk (q := .x25519 ..) rfl)
    (vm_swap_peel (sim_vm_prim_val P sk (q := .kemDecaps ..) rfl) ?_))))
  refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .isCanonical _) rfl)
    (gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .x25519 ..) rfl)
    (gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .x25519 ..) rfl)
    (gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .x25519 ..) rfl)
    (gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .kemDecaps ..) rfl) ?_))))
  dsimp only; rw [seenKyber_decide_eq_contains]
  by_cases hSeen : st.inner.fg.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) = true
  · simp only [hSeen, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
    exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  · simp only [Bool.eq_false_iff.mpr hSeen, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, bne]
    refine vm_gdh_guard_not hRel _ fun _ => ?_
    cases P.kemDecaps bEntry.pqspkSk hdr.kemCt with
    | none => exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
    | some ss =>
        unfold sigAcceptFinishSpec sigAcceptPos4Spec; dsimp only [stripSigState]; simp only [↓reduceIte]
        refine peel_accept_pos123 hP sk kEntry bEntry hdr msgs fun hp1 hp2 hp3 => ?_
        refine vm_swap_peel (by rw [simulateQ_map, (sim_vm_sigMkSecretPos P sk _).1, map_pure])
          (gdh_wrap_peel (sim_vm_sigMkSecretPos P sk _).2 ?_)
        exact evalDistEq_sigAcceptFinish hP sk hRel hFgLen
          true k j o.val (.recvOPK k j o) kEntry bEntry (some oEntry) hdr ss hp1 hp2 hp3
          (pos4? := some (.secret (P.x25519 oEntry.opkSk hdr.ekAPk) (P.isCanonical (P.x25519 oEntry.opkSk hdr.ekAPk))))
          (fun _ h => by cases h; exact Nat.le_of_eq (hP.x25519_len _ _))
          (fun fgL' respE => { st.inner.fg with
            base := { st.inner.fg.base with
              opkEntries := st.inner.fg.base.opkEntries.map fun e =>
                if e.1 == (k.val, j.val, o.val) then (e.1, { e.2 with consumed := true }) else e
              respSessions := respE :: st.inner.fg.base.respSessions
              usedRecvOPK := (k.val, j.val, o.val) :: st.inner.fg.base.usedRecvOPK
              seenKyberBaseKeys := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.inner.fg.base.seenKyberBaseKeys }
            fgL := fgL' })
          (fun _ _ _ _ => rfl) msgs

private theorem evalDistEq_sigHandleAcceptNoOPK {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} {b : QueryBudget} {targetOrd mOn mOff rRo sSess : Nat}
    {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st)
    (hFgLen : vs.st.inner.fg.fgL.length ≤ b.q_total)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr)
    (msgs : List Bytes) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> sigHandleAcceptSpec primSigDdhOp ddhOp vs false k j l.val (.recvNoOPK k j l) hdr)).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk) (do
        let (out, fg') ← embedGdhSigDdh (fgRunAcceptNoOPKGdh S b.q_total k j l hdr st.inner.fg)
        pure (out, { st with inner := { st.inner with fg := fg' } }))).run msgs) := by
  rcases vs with ⟨_, roTree, fgSess, fgCtr⟩
  rcases hRel with ⟨rfl, hTargetEq, hStepInv, hFg32⟩
  let hRel : SigRel b targetOrd mOn mOff rRo sSess
      ⟨stripSigState b st, roTree, fgSess, fgCtr⟩ st := ⟨rfl, hTargetEq, hStepInv, hFg32⟩
  have hPdh : st.inner.fg.base.principals.length ≤ S.N_dh := hStepInv.stInv.prin_len_le_N_dh
  unfold sigHandleAcceptSpec sigAcceptHdrOk fgRunAcceptNoOPKGdh
  dsimp only [stripSigState]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vm_gdh_guard_pos hRel _ fun _ => vm_gdh_guard_pos hRel _ fun _ => ?_
  refine vm_swap_peel (simM_findHonestPrinSpec P (sigVmImpl P sk) (fun _ _ => sim_vm_prim_val P sk) ..) ?_
  refine vm_swap_peel (sim_vm_acceptKoskOk P sk st.inner.fg.advKeyPows hdr.ikAPk _) ?_
  refine gdh_wrap_peel_prim (sim_primBase_koskSenderOk P S _ _ hdr.ikAPk hPdh) ?_
  refine vm_gdh_guard_pos hRel _ fun _ => ?_
  cases st.inner.fg.base.principals.find? fun e => e.1 == k.val with
  | none => exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  | some kPair =>
  rcases kPair with ⟨_, kEntry⟩
  cases st.inner.fg.base.spkBundles.find? fun e => e.1 == (k.val, j.val) with
  | none => exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  | some bPair =>
  rcases bPair with ⟨_, bEntry⟩
  dsimp only [sigAcceptOpkLookup]
  unfold sigHandleAcceptPostLookupSpec checkAndMarkKyberBaseKeySeen
  dsimp only [stripSigState]
  refine vm_swap_peel (sim_vm_prim_val P sk (q := .isCanonical _) rfl)
    (vm_swap_peel (sim_vm_prim_val P sk (q := .x25519 ..) rfl)
    (vm_swap_peel (sim_vm_prim_val P sk (q := .x25519 ..) rfl)
    (vm_swap_peel (simulateQ_pure ..)
    (vm_swap_peel (sim_vm_prim_val P sk (q := .kemDecaps ..) rfl) ?_))))
  refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .isCanonical _) rfl)
    (gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .x25519 ..) rfl)
    (gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .x25519 ..) rfl)
    (gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .kemDecaps ..) rfl) ?_)))
  dsimp only; rw [seenKyber_decide_eq_contains]
  by_cases hSeen : st.inner.fg.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) = true
  · simp only [hSeen, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
    exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
  · simp only [Bool.eq_false_iff.mpr hSeen, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.and_true, bne]
    refine vm_gdh_guard_not hRel _ fun _ => ?_
    cases P.kemDecaps bEntry.pqspkSk hdr.kemCt with
    | none => exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
    | some ss =>
        unfold sigAcceptFinishSpec sigAcceptPos4Spec; dsimp only [stripSigState]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine peel_accept_pos123 hP sk kEntry bEntry hdr msgs fun hp1 hp2 hp3 => ?_
        refine vm_swap_peel (simulateQ_pure ..) ?_
        exact evalDistEq_sigAcceptFinish hP sk hRel hFgLen
          false k j l.val (.recvNoOPK k j l) kEntry bEntry none hdr ss
          hp1 hp2 hp3 (pos4? := none) (fun _ h => nomatch h)
          (fun fgL' respE => { st.inner.fg with
            base := { st.inner.fg.base with
              respSessions := respE :: st.inner.fg.base.respSessions
              usedRecvNoOPK := (k.val, j.val, l.val) :: st.inner.fg.base.usedRecvNoOPK
              seenKyberBaseKeys := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.inner.fg.base.seenKyberBaseKeys }
            fgL := fgL' })
          (fun _ _ _ _ => rfl) msgs

private theorem evalDistEq_sigHandleSpec {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} {b : QueryBudget} {targetOrd mOn mOff rRo sSess : Nat}
    {vs : SigVMState S} {st : Sig1KeyActiveSimState S}
    (hRel : SigRel b targetOrd mOn mOff rRo sSess vs st)
    (hOnLt : mOn < b.q_total + 1)
    (hFgLen : vs.st.inner.fg.fgL.length ≤ b.q_total)
    (gq : KeyIndQuery S) (msgs : List Bytes) :
    EvalDistEq
      (projVm <$> (simulateQ (sigVmImpl P sk)
        (Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq)).run msgs)
      (projRef b <$> (simulateQ (sigFullImpl P sk)
        (sig1KeyActiveStep S b.q_total gq st)).run msgs) := by
  rcases vs with ⟨_, roTree, fgSess, fgCtr⟩
  rcases hRel with ⟨rfl, hTargetEq, hStepInv, hFg32⟩
  rcases st with ⟨rp, ⟨fg, tp, tpk, sb, forg⟩⟩
  cases forg with
  | some f =>
      let st : Sig1KeyActiveSimState S := ⟨rp, ⟨fg, tp, tpk, sb, some f⟩⟩
      let hRel : SigRel b targetOrd mOn mOff rRo sSess
          ⟨stripSigState b st, roTree, fgSess, fgCtr⟩ st := ⟨rfl, hTargetEq, hStepInv, hFg32⟩
      unfold sigHandleSpec sig1KeyActiveStep
      dsimp only [st, stripSigState]
      simp only [Option.isSome_some, ↓reduceIte]
      exact evalDistEq_vm_direct_pure_same hRel .noneResp msgs
  | none =>
      let st : Sig1KeyActiveSimState S := ⟨rp, ⟨fg, tp, tpk, sb, none⟩⟩
      let hRel : SigRel b targetOrd mOn mOff rRo sSess
          ⟨stripSigState b st, roTree, fgSess, fgCtr⟩ st := ⟨rfl, hTargetEq, hStepInv, hFg32⟩
      have hFg : st.inner.forgery = none := rfl
      unfold sigHandleSpec sig1KeyActiveStep
      dsimp only [st, stripSigState]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases gq with
      | initPrin u =>
          unfold sigHandleInitPrinSpec; dsimp only [stripSigState]
          rw [list_isSome_find?_eq_any]
          cases fg.base.principals.any fun e => e.1 == u.val with
          | true =>
              simp only [↓reduceIte]
              exact evalDistEq_vm_direct_pure_same hRel .noneResp msgs
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [vm_swap_bind, simulateQ_bind, StateT.run_bind, map_bind, sim_full_unifSigDdh]
              refine EvalDistEq.bind (evalDistEq_vm_sampleBytes_32 P sk msgs) fun q => ?_
              have hLenLt : fg.base.principals.length < b.q_total + 1 :=
                Nat.lt_of_le_of_lt hStepInv.stInv.prin_len_on hOnLt
              have hBeq := beq_effTargetOrd_eq fg.base.principals.length targetOrd b hLenLt
              refine vm_swap_peel (sim_vm_prim_val P sk (q := .x25519Base _) rfl) ?_
              rw [simulateQ_bind, sim_full_primSigDdhQ_val P sk (q := .x25519Base _) rfl, pure_bind]
              exact evalDistEq_vm_direct_pure
                (by dsimp only at hTargetEq; rw [hTargetEq, hBeq])
                (by dsimp only [stripSigState] at hTargetEq ⊢; rw [hTargetEq, hBeq])
      | corruptIK u =>
          unfold sigHandleCorruptIKSpec fgKeyIndStep; dsimp only [stripSigState]
          cases fg.base.principals.find? fun e => e.1 == u.val with
          | none => dsimp only; exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
          | some _ => dsimp only; exact evalDistEq_vm_gdh_pure (st := st) rfl rfl
      | genSPK u j =>
          unfold sigHandleGenSPKSpec; dsimp only [stripSigState]
          rw [list_isSome_find?_eq_any]
          cases optNatMatches rp u.val with
          | true =>
              simp only [↓reduceIte]
              unfold sig1KeyTargetGenSpk
              cases fg.base.spkBundles.any fun e => e.1 == (u.val, j.val) with
              | true =>
                  simp only [↓reduceIte, pure_bind]
                  exact evalDistEq_vm_direct_pure_same hRel .noneResp msgs
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases fg.base.principals.find? fun e => e.1 == u.val with
                  | none =>
                      dsimp only; rw [pure_bind]
                      exact evalDistEq_vm_direct_pure_same hRel .noneResp msgs
                  | some p =>
                      rcases p with ⟨_, uEntry⟩
                      dsimp only
                      cases sb with
                      | zero =>
                          dsimp only; rw [pure_bind]
                          exact evalDistEq_vm_direct_pure_same hRel .noneResp msgs
                      | succ sb' =>
                          rw [vm_swap_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind, sim_full_unifSigDdh]
                          refine EvalDistEq.bind (evalDistEq_vm_sampleBytes_32 P sk msgs) fun q1 => ?_
                          refine vm_swap_peel (sim_vm_prim_val P sk (q := .x25519Base _) rfl) ?_
                          rw [bind_assoc, simulateQ_bind, sim_full_primSigDdhQ_val P sk (q := .x25519Base _) rfl,
                            pure_bind, vm_swap_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind,
                            sim_vm_sigSignOp]
                          refine EvalDistEq.bind_right _ fun q2 => ?_
                          rw [vm_swap_bind]
                          refine ((evalDistEq_vm_sampleKemKeyGen P sk q2.2).bind_left _).trans ?_
                          rw [bind_map_eq, bind_assoc, bind_assoc, simulateQ_bind, StateT.run_bind,
                            map_bind, sim_full_unifSigDdh, bind_map_eq]
                          refine EvalDistEq.bind_right sampleRandom64 fun seed => ?_
                          rw [pure_bind, bind_assoc, simulateQ_bind, sim_full_primSigDdhQ_val P sk (q := .kemKeyGen _) rfl,
                            pure_bind, vm_swap_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind,
                            sim_vm_sigSignOp]
                          refine EvalDistEq.bind_right _ fun z => ?_
                          rw [pure_bind]
                          exact evalDistEq_vm_direct_pure rfl rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              unfold fgKeyIndStep; dsimp only
              refine vm_gdh_guard_pos hRel _ fun _ => ?_
              cases fg.base.principals.find? fun e => e.1 == u.val with
              | none => dsimp only; exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
              | some p =>
              rcases p with ⟨_, uEntry⟩
              dsimp only
              refine vm_gdh_bind_elim ?_
              rw [sim_full_embedGdh_unif]
              refine EvalDistEq.bind (evalDistEq_vm_sampleBytes_32 P sk msgs) fun q1 => ?_
              refine vm_swap_peel (sim_vm_prim_val P sk (q := .x25519Base _) rfl) ?_
              refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .x25519Base _) rfl) ?_
              rw [spkBundleFlatIdx_ne S u j]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine vm_gdh_bind_elim ?_
              rw [sim_full_embedGdh_unif]
              refine EvalDistEq.bind (evalDistEq_vm_sampleBytes_64 P sk q1.2) fun q2 => ?_
              refine vm_swap_peel (sim_vm_prim_val P sk (q := .sigSign ..) rfl) ?_
              refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .sigSign ..) rfl) ?_
              rw [vm_swap_bind]
              refine ((evalDistEq_vm_sampleKemKeyGen P sk q2.2).bind_left _).trans ?_
              rw [gdh_wrap_bind, sim_full_embedGdh_unif, bind_map_eq, bind_map_eq, bind_assoc]
              refine EvalDistEq.bind_right sampleRandom64 fun seed => ?_
              rw [pure_bind]
              refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .kemKeyGen _) rfl) ?_
              refine vm_gdh_bind_elim ?_
              rw [sim_full_embedGdh_unif]
              refine EvalDistEq.bind (evalDistEq_vm_sampleBytes_64 P sk q2.2) fun q3 => ?_
              refine vm_swap_peel (sim_vm_prim_val P sk (q := .sigSign ..) rfl) ?_
              refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .sigSign ..) rfl) ?_
              exact evalDistEq_vm_gdh_pure rfl rfl
      | genOPK u j o =>
          unfold sigHandleGenOPKSpec fgKeyIndStep; dsimp only [stripSigState]
          rw [list_isSome_find?_eq_any]
          refine vm_gdh_guard_pos hRel _ fun _ => ?_
          refine vm_gdh_bind_elim ?_
          rw [sim_full_embedGdh_unif]
          refine EvalDistEq.bind (evalDistEq_vm_sampleBytes_32 P sk msgs) fun q => ?_
          refine vm_swap_peel (sim_vm_prim_val P sk (q := .x25519Base _) rfl) ?_
          refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .x25519Base _) rfl) ?_
          exact evalDistEq_vm_gdh_pure rfl rfl
      | initiateOPK u i bundle =>
          unfold fgKeyIndStep; dsimp only
          exact evalDistEq_sigHandleInitiate hP sk hRel hFgLen true (.sendOPK u i) u bundle
            (initSessionSlotIdx_sendOPK_ne S u i) hFg msgs
      | initiateNoOPK u i bundle =>
          unfold fgKeyIndStep; dsimp only
          exact evalDistEq_sigHandleInitiate hP sk hRel hFgLen false (.sendNoOPK u i) u bundle
            (initSessionSlotIdx_sendNoOPK_ne S u i) hFg msgs
      | acceptOPK k j o hdr =>
          unfold fgKeyIndStep; dsimp only
          exact evalDistEq_sigHandleAcceptOPK hP sk hRel hFgLen k j o hdr msgs
      | acceptNoOPK k j l hdr =>
          unfold fgKeyIndStep; dsimp only
          exact evalDistEq_sigHandleAcceptNoOPK hP sk hRel hFgLen k j l hdr msgs
      | testSession sid =>
          unfold sigHandleTestSessSpec fgKeyIndStep isKeyIndSessionTestable; dsimp only [stripSigState]
          rw [list_find?_map_stripProv]
          cases hF : fg.base.sessions.find? fun e => e.sid == sid with
          | none =>
              simp only [Option.map_none]
              cases hFR : fg.base.respSessions.find? fun r => r.sid == sid with
              | none =>
                  dsimp only
                  simp only [Bool.not_false, ↓reduceIte]
                  exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
              | some r =>
                  dsimp only
                  refine vm_gdh_guard_not hRel _ fun _ => ?_
                  exact evalDistEq_vm_gdh_pure rfl rfl
          | some e =>
              dsimp only
              simp only [Option.map_some, stripProv]
              refine vm_gdh_guard_not hRel _ fun _ => ?_
              exact evalDistEq_vm_gdh_pure rfl (by
                dsimp only [stripSigState]; rw [list_map_stripProv_tested])
      | revealSessionKey sid =>
          unfold sigHandleRevealSessSpec fgKeyIndStep; dsimp only [stripSigState]
          rw [list_find?_map_stripProv]
          cases hF : fg.base.sessions.find? fun e => e.sid == sid with
          | some e =>
              dsimp only
              simp only [Option.map_some, stripProv]
              refine vm_gdh_guard_pos hRel e.tested fun _ => ?_
              exact evalDistEq_vm_gdh_pure rfl (by
                dsimp only [stripSigState]; rw [list_map_stripProv_revealed])
          | none =>
              dsimp only
              simp only [Option.map_none]
              cases fg.base.respSessions.find? fun r => r.sid == sid with
              | none => dsimp only; exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
              | some r =>
              dsimp only
              refine vm_gdh_guard_pos hRel r.tested fun _ => ?_
              exact evalDistEq_vm_gdh_pure rfl rfl
      | roQuery secrets =>
          unfold fgKeyIndStep; dsimp only
          exact evalDistEq_sigHandleRoQuery hP sk hRel hFgLen secrets msgs
      | revealDhSecrets =>
          unfold fgKeyIndStep; dsimp only
          exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
      | registerKey k =>
          unfold sigHandleRegisterKeySpec fgKeyIndStep; dsimp only [stripSigState]
          refine vm_gdh_guard_pos hRel _ fun _ => ?_
          refine vm_swap_peel (sim_vm_prim_val P sk (q := .x25519Base _) rfl) ?_
          refine vm_swap_peel (sim_vm_prim_val P sk (q := .pow8 _) rfl) ?_
          refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .x25519Base _) rfl) ?_
          refine gdh_wrap_peel (sim_full_gdhPrimQ_val P sk (q := .pow8 _) rfl) ?_
          exact evalDistEq_vm_gdh_pure rfl rfl
      | revealSpkSk u j =>
          unfold sigHandleRevealSpkSkSpec fgKeyIndStep; dsimp only [stripSigState]
          cases fg.base.spkBundles.find? fun e => e.1 == (u.val, j.val) with
          | none => dsimp only; exact evalDistEq_vm_gdh_pure_same hRel .noneResp msgs
          | some _ => dsimp only; exact evalDistEq_vm_gdh_pure (st := st) rfl rfl

private theorem evalDistEq_sigLoop {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) {S : Setup} (b : QueryBudget) (targetOrd : Nat) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      {qRem mOn mOff rRo sSess : Nat}
      (_hQ : oa.IsQueryBoundP (fun q => isGameQuery q = true) qRem)
      (_hSum : mOn + mOff + qRem ≤ b.q_total)
      (_hRS : rRo + sSess ≤ mOn + mOff)
      (vs : SigVMState S) (st : Sig1KeyActiveSimState S)
      (_hRel : SigRel b targetOrd mOn mOff rRo sSess vs st)
      (msgs : List Bytes),
      EvalDistEq
        ((fun p => (p.1.2.st.inner.forgery.getD ([], []), p.2)) <$>
          (simulateQ (sigVmImpl P sk)
            ((simulateQ (transducer1Impl (fun vs gq =>
                Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp
                  (effTargetOrd targetOrd b) vs gq)) oa).run vs)).run msgs)
        ((fun p => (p.1.2.inner.forgery.getD ([], []), p.2)) <$>
          (simulateQ (sigFullImpl P sk)
            (runWithSigDdhStep (sig1KeyActiveStep S b.q_total) oa st)).run msgs) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro qRem mOn mOff rRo sSess _ _ _ vs st hRel msgs
      simp only [simulateQ_pure, StateT.run_pure, runWithSigDdhStep, OracleComp.construct_pure,
        map_pure]
      have hForg : vs.st.inner.forgery = st.inner.forgery := by rw [hRel.stEq]; rfl
      rw [hForg]
  | query_bind q r ih =>
      intro qRem mOn mOff rRo sSess hQ hSum hRS vs st hRel msgs
      cases q with
      | inl n =>
          have hQ' := isQB_queryBind_game_inl n r hQ
          let step (vs : SigVMState S) (gq : KeyIndQuery S) :=
            Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq
          have hL : (simulateQ (transducer1Impl step)
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl n)) >>= r)).run vs =
              liftM (OracleSpec.query (spec := unifSpec + SigDdhW) (.inl n)) >>= fun u =>
                (simulateQ (transducer1Impl step) (r u)).run vs := by simp [simulateQ_bind, transducer1Impl]
          have hR : runWithSigDdhStep (sig1KeyActiveStep S b.q_total)
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl n)) >>= r) st =
              liftM (OracleSpec.query (spec := SigDdhSimSpec) (.inl (.inl n))) >>= fun u =>
                runWithSigDdhStep (sig1KeyActiveStep S b.q_total) (r u) st := by
            simp [runWithSigDdhStep, OracleComp.construct_query_bind]
          have hU : (simulateQ (sigVmImpl P sk) (liftM (OracleSpec.query (spec := unifSpec + SigDdhW) (.inl n)))).run msgs =
              (simulateQ (sigFullImpl P sk) (liftM (OracleSpec.query (spec := SigDdhSimSpec) (.inl (.inl n))))).run msgs := by
            simp [sigVmImpl, routeUnifAssoc, sigFullImpl, primBaseImpl]
          rw [hL, hR, simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind, map_bind, map_bind, hU]
          refine EvalDistEq.bind_right _ fun p => ih p.1 (hQ' p.1) hSum hRS vs st hRel p.2
      | inr gq =>
          rcases isQB_queryBind_game_inr gq r hQ with ⟨hPos, hQ'⟩
          rcases qRem with _ | qRem'
          · exact nomatch hPos
          · let step (vs : SigVMState S) (gq : KeyIndQuery S) :=
              Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq
            have hL : (simulateQ (transducer1Impl step)
                (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr gq)) >>= r)).run vs =
                step vs gq >>= fun p => (simulateQ (transducer1Impl step) (r p.1)).run p.2 := by
              rw [simulateQ_bind, StateT.run_bind]; congr 1; simp [transducer1Impl]; rfl
            have hR : runWithSigDdhStep (sig1KeyActiveStep S b.q_total)
                (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr gq)) >>= r) st =
                sig1KeyActiveStep S b.q_total gq st >>= fun p =>
                  runWithSigDdhStep (sig1KeyActiveStep S b.q_total) (r p.1) p.2 := by
              simp [runWithSigDdhStep, OracleComp.construct_query_bind]
            rw [hL, hR, simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind, map_bind, map_bind]
            have hOnLt : mOn < b.q_total + 1 :=
              Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right mOn mOff)
                (Nat.le_trans (Nat.le_add_right _ (qRem' + 1)) hSum))
            have hFgLen : vs.st.inner.fg.fgL.length ≤ b.q_total :=
              Nat.le_trans hRel.stepInv.fgL_le_rs
                (Nat.le_trans hRS (Nat.le_trans (Nat.le_add_right _ (qRem' + 1)) hSum))
            have hStepEq := evalDistEq_sigHandleSpec hP sk hRel hOnLt hFgLen gq msgs
            refine evalDistEq_bind_of_proj projVm (projRef b) hStepEq fun a ha c hc hac => ?_
            rcases a with ⟨⟨respA, vs'⟩, mA⟩
            rcases c with ⟨⟨respC, st'⟩, mC⟩
            simp only [projVm, projRef, Prod.mk.injEq] at hac
            rcases hac with ⟨rfl, hStEq', rfl⟩
            have hRunSwap : ((vs', respA), mA) ∈ support ((simulateQ (sigVmImpl P sk)
                (sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq)).run msgs) := by
              rw [simulateQ_map, StateT.run_map, map_eq_bind_pure_comp] at ha
              simp only [mem_support_bind_iff, Function.comp_apply, mem_support_pure_iff,
                Prod.mk.injEq] at ha
              rcases ha with ⟨⟨⟨v0, r0⟩, m0⟩, h0, h1, h2⟩
              simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h1
              rw [h1.1, h1.2, h2]; exact h0
            have hSupH := mem_support_of_simulateQ_stateT (sigVmImpl P sk) _ msgs (vs', respA) mA hRunSwap
            have hInv' := sigHandleSpec_stepInv (effTargetOrd targetOrd b) hRel.stepInv gq (vs', respA) hSupH
            have hFg32' := sigHandleSpec_fgList32 hP sk (effTargetOrd targetOrd b) vs gq hRel.fg32 msgs
              vs' respA mA hRunSwap
            have hTgt' : st'.inner.targetParty = targetOrd := by
              have hSupF := mem_support_of_simulateQ_stateT (sigFullImpl P sk) _ msgs (respA, st') mA hc
              exact (sig1KeyActiveStep_targetParty b.q_total gq st (respA, st') hSupF).trans hRel.targetEq
            have hRS' : (if isRoQuery gq then rRo + 1 else rRo) +
                (if isSessQuery gq then sSess + 1 else sSess) ≤
                (if isRoQuery gq then mOn else mOn + 1) +
                (if isRoQuery gq then mOff + 1 else mOff) := by
              rw [isRoStepSum]
              cases hRo : isRoQuery gq with
              | true =>
                  have hNs : isSessQuery gq = false := by cases gq <;> simp_all [isRoQuery, isSessQuery]
                  simp only [hNs, ↓reduceIte, Bool.false_eq_true]
                  rw [Nat.add_right_comm]; exact Nat.succ_le_succ hRS
              | false =>
                  cases isSessQuery gq
                  · exact Nat.le_succ_of_le hRS
                  · exact Nat.succ_le_succ hRS
            exact ih respA (hQ' respA) (isRoStep_le gq hSum (Nat.succ_pos qRem')) hRS' vs' st'
              ⟨hStEq', hTgt', hInv', hFg32'⟩ mA

private theorem gapSigEufCmaExp_eq_sigFullImpl (P : Primitives) (adv : GapSigEufCmaAdv) :
    gapSigEufCmaExp P P.isValidDhTriple adv =
      (sampleScalar32 >>= fun sk =>
        (simulateQ (sigFullImpl P sk) (adv.run (P.sigPkGen sk))).run [] >>=
          fun x => pure (P.sigVerify (P.sigPkGen sk) x.1.1 x.1.2 && decide (x.1.1 ∉ x.2))) := by
  rfl

/-- Advantage equivalence between the `FunVM` transducer adversary `sigFunVMAdv` and the shallow
    creation-order `GapSigEufCma` reduction `sigReductionKeyInd1KeyActiveAt`. -/
theorem gapSigEufCma_sigFunVMAdv_eq (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (targetOrd : Nat) (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    GapSigEufCma P P.isValidDhTriple (sigFunVMAdv targetOrd S b A) =
      GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt targetOrd S b A) := by
  unfold GapSigEufCma
  rw [gapSigEufCmaExp_eq_sigFullImpl, gapSigEufCmaExp_eq_sigFullImpl]
  unfold sigFunVMAdv runSigFunVM runTransducer1
    sigReductionKeyInd1KeyActiveAt sigReductionKeyInd1KeyActiveRunAt
  refine congrArg (fun d => d {true}) (EvalDistEq.evalDist_eq (m := ProbComp) (m' := ProbComp) ?_)
  refine EvalDistEq.bind_right sampleScalar32 fun sk => ?_
  dsimp only
  rw [sim_vm_route]
  simp only [sigInitSpec, sigFinishSpec, simulateQ_bind, sim_full_unifSigDdh, StateT.run_bind,
    pure_bind, bind_assoc]
  refine evalDistEq_bind_support (evalDistEq_vm_sampleBoolVM P sk []) fun p hp => ?_
  have hp2 : p.2 = [] := by
    simp only [map_eq_bind_pure_comp, mem_support_bind_iff, Function.comp_apply,
      mem_support_pure_iff] at hp
    rcases hp with ⟨_, _, hEq⟩
    exact congrArg Prod.snd hEq
  rw [hp2]
  let vs0 : SigVMState S := {
    st := {
      resolvedPrin? := none
      inner := {
        Sig1KeySimState.empty S p.1 (effTargetOrd targetOrd b) (P.sigPkGen sk) with
        signBudget := activeSigBudget S b } }
    roTree := .empty, fgSess := [], fgCtr := 0 }
  let st0 := Sig1KeyActiveSimState.empty S b p.1 targetOrd (P.sigPkGen sk)
  have hRel0 : SigRel b targetOrd 0 0 0 0 vs0 st0 := by
    refine ⟨rfl, rfl, ?_, fun _ h => nomatch h⟩
    have hMem0 : vs0 ∈ support (sigInitSpec (W := SigDdhW) targetOrd S b (P.sigPkGen sk)) := by
      simp only [sigInitSpec, mem_support_bind_iff, mem_support_pure_iff]
      refine ⟨p.1, ?_, rfl⟩
      have hSup := OracleComp.support_eq_of_evalDistEq (evalDistEq_vm_sampleBoolVM P sk [])
      have hpeq : (p.1, ([] : List Bytes)) = p := by
        cases p; exact congrArg (Prod.mk _) hp2.symm
      have : (p.1, []) ∈ support ((simulateQ (sigVmImpl P sk) (sampleBoolVM (W := SigDdhW))).run []) := by
        rw [hSup, hpeq]; exact hp
      exact mem_support_of_simulateQ_stateT (sigVmImpl P sk) _ [] p.1 [] this
    exact (sigInitSpec_stepInv (W := SigDdhW) targetOrd S b (P.sigPkGen sk) vs0 hMem0).1
  have hLoop := evalDistEq_sigLoop hP sk b targetOrd A.1.run A.2.2.2.2.1
    (by simp) (Nat.le_refl 0) vs0 st0 hRel0 []
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  have hB := hLoop.bind_left
    (fun y => pure (P.sigVerify (P.sigPkGen sk) y.1.1 y.1.2 && decide (y.1.1 ∉ y.2)))
  rwa [bind_map_eq, bind_map_eq] at hB

/-! ## §3. Averaging (`exists_best_targetOrd`, `exists_best_sigFunVMAdv`) -/

/-- Finite averaging over `targetOrd < activeIdCount S b.q_on` (or `b.q_total + 1` when
    `activeIdCount S b.q_on = 0`) eliminates the random target choice from
    `sigReductionKeyInd1KeyActive`. -/
theorem exists_best_targetOrd (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    ∃ targetOrd : Nat,
      ((activeIdCount S b.q_on = 0 ∧ targetOrd = b.q_total + 1) ∨
        targetOrd < activeIdCount S b.q_on) ∧
      GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A) ≤
        GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt targetOrd S b A) := by
  cases hn : activeIdCount S b.q_on with
  | zero =>
      refine ⟨b.q_total + 1, Or.inl ⟨rfl, rfl⟩, le_of_eq ?_⟩
      unfold GapSigEufCma gapSigEufCmaExp sigReductionKeyInd1KeyActive sigReductionKeyInd1KeyActiveAt
      refine congrArg (fun d => d {true}) (EvalDistEq.evalDist_eq (m := ProbComp) (m' := ProbComp) ?_)
      refine EvalDistEq.bind_right sampleScalar32 fun sk => ?_
      change EvalDistEq
        ((simulateQ (sigFullImpl P sk)
            (unifSigDdh (SignalPqxdh.Security.RoKem.sampleIndexRange (activeIdCount S b.q_on)) >>=
              fun k => sigReductionKeyInd1KeyActiveRunAt
                (if activeIdCount S b.q_on = 0 then b.q_total + 1 else k) S b A (P.sigPkGen sk))).run [] >>=
          fun x => pure (P.sigVerify (P.sigPkGen sk) x.1.1 x.1.2 && decide (x.1.1 ∉ x.2)))
        ((simulateQ (sigFullImpl P sk)
            (sigReductionKeyInd1KeyActiveRunAt (b.q_total + 1) S b A (P.sigPkGen sk))).run [] >>=
          fun x => pure (P.sigVerify (P.sigPkGen sk) x.1.1 x.1.2 && decide (x.1.1 ∉ x.2)))
      simp only [hn, ↓reduceIte, SignalPqxdh.Security.RoKem.sampleIndexRange, simulateQ_bind,
        sim_full_unifSigDdh, StateT.run_bind, map_eq_bind_pure_comp, Function.comp_apply,
        pure_bind, bind_assoc]
      exact EvalDistEq.rfl
  | succ m =>
      have hNonempty : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
        ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
      obtain ⟨x0, _, hx0Max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
        (fun x => GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt x.val S b A))
        hNonempty
      refine ⟨x0.val, Or.inr x0.isLt, ?_⟩
      have hPull : EvalDistEq
          (gapSigEufCmaExp P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A))
          (($ᵗ (Fin (m + 1)) : ProbComp (Fin (m + 1))) >>= fun x =>
            gapSigEufCmaExp P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt x.val S b A)) := by
        unfold gapSigEufCmaExp sigReductionKeyInd1KeyActive sigReductionKeyInd1KeyActiveAt
        have hSwap := OracleComp.EvalDistEq.bind_bind_swap sampleScalar32
          ($ᵗ (Fin (m + 1)) : ProbComp (Fin (m + 1)))
          (fun sk x =>
            (simulateQ (sigFullImpl P sk)
              (sigReductionKeyInd1KeyActiveRunAt x.val S b A (P.sigPkGen sk))).run [] >>=
            fun res => pure (P.sigVerify (P.sigPkGen sk) res.1.1 res.1.2 && decide (res.1.1 ∉ res.2)))
        refine EvalDistEq.trans ?_ hSwap
        refine EvalDistEq.bind_right sampleScalar32 fun sk => ?_
        change EvalDistEq
          ((simulateQ (sigFullImpl P sk)
              (unifSigDdh (SignalPqxdh.Security.RoKem.sampleIndexRange (activeIdCount S b.q_on)) >>=
                fun k => sigReductionKeyInd1KeyActiveRunAt
                  (if activeIdCount S b.q_on = 0 then b.q_total + 1 else k) S b A (P.sigPkGen sk))).run [] >>=
            fun res => pure (P.sigVerify (P.sigPkGen sk) res.1.1 res.1.2 && decide (res.1.1 ∉ res.2)))
          (($ᵗ (Fin (m + 1)) : ProbComp (Fin (m + 1))) >>= fun x =>
            (simulateQ (sigFullImpl P sk)
              (sigReductionKeyInd1KeyActiveRunAt x.val S b A (P.sigPkGen sk))).run [] >>=
            fun res => pure (P.sigVerify (P.sigPkGen sk) res.1.1 res.1.2 && decide (res.1.1 ∉ res.2)))
        simp only [hn, Nat.succ_ne_zero, ↓reduceIte, simulateQ_bind,
          sim_full_unifSigDdh, StateT.run_bind, map_eq_bind_pure_comp,
          Function.comp_apply, pure_bind, bind_assoc]
        exact EvalDistEq.rfl
      unfold GapSigEufCma
      rw [EvalDistEq.evalDist_eq (m := ProbComp) (m' := ProbComp) hPull]
      exact evalDist_unifFin_bind_le_max
        (fun n => gapSigEufCmaExp P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt n S b A))
        x0 (fun x => hx0Max x (Finset.mem_univ x))

/-- Combined averaging + `FunVM` equivalence: there exists a fixed `targetOrd`
    (either `b.q_total + 1` when `activeIdCount S b.q_on = 0`, or `< activeIdCount S b.q_on`)
    such that `sigFunVMAdv targetOrd S b A` achieves at least the advantage of
    `sigReductionKeyInd1KeyActive S b A`. -/
theorem exists_best_sigFunVMAdv (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    ∃ targetOrd : Nat,
      ((activeIdCount S b.q_on = 0 ∧ targetOrd = b.q_total + 1) ∨
        targetOrd < activeIdCount S b.q_on) ∧
      GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A) ≤
        GapSigEufCma P P.isValidDhTriple (sigFunVMAdv targetOrd S b A) := by
  obtain ⟨targetOrd, hOrd, hLe⟩ := exists_best_targetOrd P S b A
  exact ⟨targetOrd, hOrd, by rw [gapSigEufCma_sigFunVMAdv_eq P hP targetOrd S b A]; exact hLe⟩

end
end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEquiv
