/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.Stdlib.Transducer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDispatchEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoShadow
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigExtractForgeryEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigGenSpkEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigSessHandlersEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigMiscHandlersEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow

/-!
# FunVM KeyInd `Sig` Transducer, Shared Step Invariant & Query Budgets

Defines the shallow `FunVM` single-stage `GapSigEufCma` transducer (`runSigFunVM`, `sigFunVMAdv`),
establishes the shared structural step invariant (`SigStepInv`, `sigInitSpec_stepInv`,
`sigHandleSpec_stepInv`) reused by `SigEquiv` and `SigWitness`, and proves tight signing-,
DDH-, primitive-, and combined target-oracle query bounds (`runSigFunVM_queryBound_*`,
`sigFunVMAdv_bounded`).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigQueryBounds

open OracleComp OracleSpec
open _root_.SignalPqxdh
  (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput HandshakeHdr
   SessionId KeyIndQuery KeyIndResponse KeyIndInitiatorEntry KeyIndRespEntry
   keyIndSpec KeyIndAdversary QueryBudget BoundedAdv isGameQuery isKeyIndRoQuery
   isKeyIndSendQuery isKeyIndRecvQuery isKeyIndOnlineQuery PrimQuery SigQuery DdhQuery
   primSpec sigAndDdhSpec GapSigEufCmaAdv gdhQueryBudget gdhPrimQueryBudget)
open _root_.SignalPqxdh.Security.FgGapDh (FgPoS FgPatchEntry parseRoSecrets)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (optNatMatches)
open MainSecurity (routeUnifAssoc)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (runTransducer1 transducer1Impl)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (sampleDRKey96VM pow8EqSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
  (list_map_key_congr mem_support_ite_bool mem_support_map_swap
   isPrimW isSigW isDdhW isSessQ isSessQDom keyInd_sess_bound isQB_sigDdh_right
   QB qb_sampleBytes qb_sampleDRKey96 qb_sampleBool qb_prim qb_sig qb_guardDdh
   qb_sampleKemKeyGen qb_checkBundleSigs qb_findHonestPrin qb_isAdvReg qb_koskBundleOk qb_findPartner
   transducer1_loop_qb_budget transducer1_qb_ddh_budget transducer1_loop_qb_prim)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
  (SigDdhW primSigDdhOp sigSignOp ddhOp guardDdhSpec
   routeUnifAssoc_queryBound_prim routeUnifAssoc_queryBound_sig routeUnifAssoc_queryBound_ddh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (sampleBoolVM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
  (sampleKemKeyGenSpec checkBundleSigsSpec findHonestPrinSpec isGameSpkSpec isGameOpkSpec
   isAdvRegSpec koskBundleOkSpec anyPow8Spec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
  (PartnerFields sessionPartnerSpec findPartnerSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval (mkAcceptRespEntry)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (effTargetOrd)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase
  (SigVMState IsParsedEntry SigShadowInv SigVMStructInv roTreeValToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval
  (sigLookupSpkSkSpkLoop sigLookupSpkSkSpec sigInitSpec sigFinishSpec sigInitSpec_inv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval
  (sigMkSecretPosSpec sigMkPairPosSpec sigComputePosSpec sigDdhEqSpec sigDdhEqOptSpec
   sigFgEntryMatchesSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval
  (sigShadowInv_consSess sigFgFindMatchSpec sigFgPatchOnlineSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoShadow
  (decodeRoTreeHit decodeRoTreeHit_some_roTreeVal sigShadowInv_insertParsed
   sigShadowInv_insertUnparsed sigRoLookupShadowSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (sigHandleRoQuerySpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigExtractForgeryEval
  (sigExtractForgerySpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval
  (not_mem_map_fst_of_find?_none sigHandleInitPrinSpec sigHandleCorruptIKSpec sigHandleGenOPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigGenSpkEval (sigHandleGenSPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigSessHandlersEval
  (sigHandleTestSessSpec sigHandleRevealSessSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigMiscHandlersEval
  (sigHandleRegisterKeySpec sigHandleRevealSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval
  (allKV_mono sigInitFinishPos4Spec sigInitiateFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateEval
  (sigSetForgery_struct sigHandleInitiatePostKoskSpec sigHandleInitiateSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval
  (SigRespUsedInv sigAcceptPos4Spec mkSigAcceptState sigAcceptFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptEval
  (sigAcceptOpkLookup sigHandleAcceptPostLookupSpec sigHandleAcceptSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDispatchEval
  (sigHandleSpec sigInitSpec_respUsedInv)

public section

/-! ## §1. `runSigFunVM` & `sigFunVMAdv` -/

/-- Shallow `FunVM` single-stage transducer for the one-key active `GapSigEufCma` reduction. -/
@[expose] def runSigFunVM {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes)
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (pk : Bytes) :
    OracleComp (unifSpec + W) (Bytes × Bytes) :=
  runTransducer1
    (sigInitSpec (W := W) targetOrd S b)
    (fun vs gq => Prod.swap <$> sigHandleSpec emitPrim emitSig emitDdh (effTargetOrd targetOrd b) vs gq)
    (sigFinishSpec (W := W))
    oa pk

/-- Pure `GapSigEufCmaAdv` realized by `sigFProg` via `runSigFunVM` and `routeUnifAssoc`. -/
@[expose] def sigFunVMAdv (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : GapSigEufCmaAdv where
  run pk := simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
    (runSigFunVM primSigDdhOp sigSignOp ddhOp targetOrd S b A.1.run pk)
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_ddh  := gdhQueryBudget S b
  q_prim := gdhPrimQueryBudget S b

/-! ## §2. Shared Structural Step Invariant (`SigStepInv`) -/

@[expose] def isSessQuery {S : Setup} : KeyIndQuery S → Bool
  | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ | .acceptOPK _ _ _ _ | .acceptNoOPK _ _ _ _ => true
  | _ => false

/-- Shared structural invariant tracked across `SigQueryBounds`, `SigEquiv`, and `SigWitness`,
    independent of `SetupFits32` and concrete primitives `P`. -/
structure SigStepInv (S : Setup) (mOn mOff rRo sSess : Nat) (vs : SigVMState S) : Prop where
  stInv       : SigVMStructInv S mOn mOff vs
  respUsed    : SigRespUsedInv vs
  sendOnly    : ∀ s ∈ vs.st.inner.fg.base.sessions,
    match s.sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False
  fgSess_le_s : vs.fgSess.length ≤ sSess
  fgL_le_rs   : vs.st.inner.fg.fgL.length ≤ rRo + sSess

theorem SigStepInv.mono {S : Setup} {mOn mOn' mOff mOff' rRo rRo' sSess sSess' : Nat}
    {vs : SigVMState S} (h : SigStepInv S mOn mOff rRo sSess vs)
    (hOn : mOn ≤ mOn') (hOff : mOff ≤ mOff') (hR : rRo ≤ rRo') (hS : sSess ≤ sSess') :
    SigStepInv S mOn' mOff' rRo' sSess' vs :=
  ⟨h.stInv.mono hOn hOff, h.respUsed, h.sendOnly, Nat.le_trans h.fgSess_le_s hS,
    Nat.le_trans h.fgL_le_rs (Nat.add_le_add hR hS)⟩

theorem sigInitSpec_stepInv {ι : Type} {W : OracleSpec ι}
    (targetOrd : Nat) (S : Setup) (b : QueryBudget) (pk : Bytes) :
    ∀ vs ∈ support (sigInitSpec (W := W) targetOrd S b pk),
      SigStepInv S 0 0 0 0 vs ∧ vs.st.inner.signBudget = activeSigBudget S b := by
  intro vs hMem
  have hRU := sigInitSpec_respUsedInv (W := W) targetOrd b pk vs hMem
  simp only [sigInitSpec, mem_support_bind_iff, mem_support_pure_iff] at hMem
  rcases hMem with ⟨secb, _, rfl⟩
  exact ⟨⟨(sigInitSpec_inv (Nat.le_refl pk.length) (secb := secb)).toStruct, hRU,
    (fun _ h => nomatch h), Nat.le_refl 0, Nat.le_refl 0⟩, rfl⟩

theorem sigFgPatchOnlineSpec_support {ι : Type} {W : OracleSpec ι}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes}
    {fgL : List FgPatchEntry} {fgSess : List (Nat × FgPatchEntry)} {fgCtr : Nat}
    {res : DRKey × List FgPatchEntry × List (Nat × FgPatchEntry) × Nat}
    (hMem : res ∈ support (sigFgPatchOnlineSpec emitDdh pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr)) :
    (res.2.1 = fgL ∧ res.2.2.1 = fgSess ∧ res.2.2.2 = fgCtr) ∨
    (∃ e : FgPatchEntry, e.pos1 = pos1 ∧ e.pos2 = pos2 ∧ e.pos3 = pos3 ∧ e.pos4? = pos4? ∧
      e.ss = ss ∧ e.dk = res.1 ∧
      res.2.1 = e :: fgL ∧ res.2.2.1 = (fgCtr, e) :: fgSess ∧ res.2.2.2 = fgCtr + 1) := by
  simp only [sigFgPatchOnlineSpec, mem_support_bind_iff] at hMem
  rcases hMem with ⟨oDk, _, hRest⟩
  cases oDk with
  | some dk =>
      simp only [mem_support_pure_iff] at hRest
      subst hRest; exact Or.inl ⟨rfl, rfl, rfl⟩
  | none =>
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hRest
      rcases hRest with ⟨dk, _, rfl⟩
      exact Or.inr ⟨⟨pos1, pos2, pos3, pos4?, ss, dk⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sigStepInv_of_fgPatch {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {mOn mOff rRo sSess : Nat} {vs : SigVMState S} (hI : SigStepInv S mOn mOff rRo sSess vs)
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes}
    {drK : DRKey} {fgL' : List FgPatchEntry} {fgSess' : List (Nat × FgPatchEntry)} {fgCtr' : Nat}
    (hMem : (drK, fgL', fgSess', fgCtr') ∈
      support (sigFgPatchOnlineSpec emitDdh pos1 pos2 pos3 pos4? ss
        vs.st.inner.fg.fgL vs.fgSess vs.fgCtr)) :
    SigShadowInv fgL' vs.st.inner.fg.rawRoCache vs.roTree fgSess' fgCtr' ∧
      vs.roTree.AllKV (fun _ v => ∃ c d, v = roTreeValToFVal (c, d) ∧ c ≤ fgCtr') ∧
      fgCtr' ≤ mOff + (mOn + 1) ∧ fgSess'.length ≤ mOn + 1 ∧
      fgSess'.length ≤ sSess + 1 ∧ fgL'.length ≤ rRo + (sSess + 1) := by
  have hSt := hI.stInv
  rcases sigFgPatchOnlineSpec_support hMem with ⟨rfl, rfl, rfl⟩ | ⟨e, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · exact ⟨hSt.shadow, hSt.roVal_form,
      Nat.le_trans hSt.fgCtr_le (Nat.add_le_add_left (Nat.le_succ mOn) mOff),
      Nat.le_succ_of_le hSt.fgSess_len, Nat.le_succ_of_le hI.fgSess_le_s,
      Nat.le_trans hI.fgL_le_rs (Nat.add_le_add_left (Nat.le_succ sSess) rRo)⟩
  · exact ⟨sigShadowInv_consSess hSt.shadow e,
      allKV_mono hSt.roVal_form fun _ _ ⟨c, d, hv, hc⟩ => ⟨c, d, hv, Nat.le_succ_of_le hc⟩,
      Nat.add_le_add_right hSt.fgCtr_le 1,
      Nat.add_le_add_right hSt.fgSess_len 1, Nat.add_le_add_right hI.fgSess_le_s 1,
      Nat.add_le_add_right hI.fgL_le_rs 1⟩

private theorem sigHandleInitiateSpec_stepInv {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {mOn mOff rRo sSess : Nat} {vs : SigVMState S} (hI : SigStepInv S mOn mOff rRo sSess vs)
    (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (hSend : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False) :
    ∀ res ∈ support (sigHandleInitiateSpec emitPrim emitDdh vs isOpk sid u bundle),
      SigStepInv S (mOn + 1) mOff rRo (sSess + 1) res.1 := by
  intro res hMem
  have hMonoSelf : SigStepInv S (mOn + 1) mOff rRo (sSess + 1) vs :=
    hI.mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _)
  have hSt := hI.stInv
  have hOn1 := hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff)
  simp only [sigHandleInitiateSpec, mem_support_bind_iff] at hMem
  rcases hMem with ⟨fg?, _, hMem⟩
  cases fg? with
  | some fg =>
      simp only [mem_support_pure_iff] at hMem; subst hMem
      exact ⟨sigSetForgery_struct hSt fg, hI.respUsed, hI.sendOnly,
        Nat.le_succ_of_le hI.fgSess_le_s,
        Nat.le_trans hI.fgL_le_rs (Nat.add_le_add_left (Nat.le_succ sSess) rRo)⟩
  | none =>
      cases hOpk : (if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome) with
      | false =>
          simp only [hOpk, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff] at hMem
          subst hMem; exact hMonoSelf
      | true =>
          simp only [hOpk, ↓reduceIte] at hMem
          split at hMem
          · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
          · next hSF =>
              have hNotMem : sid ∉ vs.st.inner.fg.base.sessions.map (·.sid) := fun hIn => by
                rcases List.mem_map.mp hIn with ⟨s, hs, hEq⟩
                have hF := List.find?_eq_none.mp hSF s hs; simp [hEq] at hF
              split at hMem
              · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
              · simp only [mem_support_bind_iff] at hMem
                rcases hMem with ⟨koskOk, _, hMem⟩
                cases koskOk with
                | false => simp only [Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
                | true =>
                    simp only [↓reduceIte, sigHandleInitiatePostKoskSpec, mem_support_bind_iff] at hMem
                    rcases hMem with ⟨_, _, _, _, _, _, sigOk, _, hMem⟩
                    cases sigOk with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
                    | true =>
                        simp only [↓reduceIte, mem_support_bind_iff] at hMem
                        rcases hMem with ⟨enc?, _, hMem⟩
                        cases enc? with
                        | none => simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
                        | some sc =>
                            simp only [sigInitiateFinishSpec, mem_support_bind_iff] at hMem
                            rcases hMem with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                              ⟨drK, fgL', fgSess', fgCtr'⟩, hPatchMem, partner?, _, hRest⟩
                            rcases sigStepInv_of_fgPatch hI hPatchMem with
                              ⟨hSh', hVal', hCtr', hFgS', hFgSS', hFgL'⟩
                            have hMk : ∀ (drKR : DRKey) (f1 : Bool) (p1 : Option Nat) (b1 : Bytes) (h1 : HandshakeHdr),
                                SigStepInv S (mOn + 1) mOff rRo (sSess + 1)
                                  { st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with
                                      base := { vs.st.inner.fg.base with sessions := {
                                        sid := sid, honestPeer := p1, peerIkPk := bundle.ikB,
                                        peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                                        peerPqspkPk := bundle.pqspkB, spkHonest := false,
                                        opkHonest := false, pqspkHonest := false, ekASk := b1,
                                        fresh := f1, drKeyReal := drK, drKeyRand := drKR,
                                        hdr := h1, tested := false } :: vs.st.inner.fg.base.sessions },
                                      fgL := fgL' } } }
                                    roTree := vs.roTree, fgSess := fgSess', fgCtr := fgCtr' } := fun _ _ _ _ _ =>
                              ⟨{ hOn1 with
                                shadow := hSh', roVal_form := hVal', fgCtr_le := hCtr',
                                fgSess_len := hFgS', sess_nodup := List.nodup_cons.mpr ⟨hNotMem, hSt.sess_nodup⟩,
                                sess_len_on := Nat.add_le_add_right hSt.sess_len_on 1 },
                                hI.respUsed, fun s hs => (List.mem_cons.mp hs).elim (fun h => h ▸ hSend) (hI.sendOnly s),
                                hFgSS', hFgL'⟩
                            cases partner? <;> (dsimp only at hRest; simp only [mem_support_bind_iff, mem_support_pure_iff] at hRest; rcases hRest with ⟨_, _, rfl⟩; exact hMk _ _ _ _ _)

private theorem sigHandleAcceptSpec_stepInv {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {mOn mOff rRo sSess : Nat} {vs : SigVMState S} (hI : SigStepInv S mOn mOff rRo sSess vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (hdr : HandshakeHdr)
    (hSidOpk : isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o)
    (hSidNo : isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l) :
    ∀ res ∈ support (sigHandleAcceptSpec emitPrim emitDdh vs isOpk k j thirdVal sid hdr),
      SigStepInv S (mOn + 1) mOff rRo (sSess + 1) res.1 := by
  intro res hMem
  have hMonoSelf : SigStepInv S (mOn + 1) mOff rRo (sSess + 1) vs :=
    hI.mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _)
  have hSt := hI.stInv
  have hOn1 := hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff)
  simp only [sigHandleAcceptSpec] at hMem
  split at hMem
  · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
  · cases hNotUsed : (if isOpk then vs.st.inner.fg.base.usedRecvOPK else vs.st.inner.fg.base.usedRecvNoOPK).contains (k.val, j.val, thirdVal) with
    | true =>
        simp only [hNotUsed, ↓reduceIte, mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
    | false =>
        simp only [hNotUsed, Bool.false_eq_true, ↓reduceIte] at hMem
        simp only [mem_support_bind_iff] at hMem
        rcases hMem with ⟨_, _, _, _, hMem⟩
        split at hMem
        · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
        · split at hMem
          · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
          · split at hMem
            · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
            · split at hMem
              · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
              · simp only [sigHandleAcceptPostLookupSpec, mem_support_bind_iff] at hMem
                rcases hMem with ⟨_, _, _, _, _, _, _, _, ss?, _, hMem⟩
                rcases mem_support_ite_bool hMem with ⟨_, hMem⟩ | ⟨_, hMem⟩
                · cases ss? with
                  | none => simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
                  | some ss =>
                      simp only [sigAcceptFinishSpec, mem_support_bind_iff,
                        mem_support_pure_iff] at hMem
                      rcases hMem with ⟨_, _, _, _, _, _, _, _,
                        ⟨drK, fgL', fgSess', fgCtr'⟩, hPatchMem, _, _, _, _, rfl⟩
                      rcases sigStepInv_of_fgPatch hI hPatchMem with
                        ⟨hSh', hVal', hCtr', hFgS', hFgSS', hFgL'⟩
                      cases isOpk with
                      | true =>
                          rcases hSidOpk rfl with ⟨o, rfl, rfl⟩
                          simp only [↓reduceIte] at hNotUsed
                          have hNotU : (k.val, j.val, o.val) ∉ vs.st.inner.fg.base.usedRecvOPK :=
                            fun hIn => by rw [List.contains_iff_mem.mpr hIn] at hNotUsed; exact Bool.noConfusion hNotUsed
                          refine ⟨{ hOn1 with
                            shadow := hSh', roVal_form := hVal', fgCtr_le := hCtr', fgSess_len := hFgS',
                            opk_nodup := by
                              simp only [mkSigAcceptState, ↓reduceIte]
                              rw [List.map_map]
                              have hEq : (vs.st.inner.fg.base.opkEntries.map (Prod.fst ∘ fun e =>
                                  if e.1 == (k.val, j.val, o.val) then (e.1, { e.2 with consumed := true }) else e)) =
                                  vs.st.inner.fg.base.opkEntries.map Prod.fst :=
                                List.map_congr_left fun x _ => by dsimp only [Function.comp_apply]; split <;> rfl
                              rw [hEq]; exact hSt.opk_nodup
                            opk_lt := fun e he => by
                              simp only [mkSigAcceptState, ↓reduceIte] at he
                              rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
                              split <;> exact hSt.opk_lt x hx
                            opk_len_on := by
                              simp only [mkSigAcceptState, ↓reduceIte, List.length_map]
                              exact hOn1.opk_len_on
                            resp_nodup := List.nodup_cons.mpr ⟨hI.respUsed.not_mem_respSessions_opk hNotU, hSt.resp_nodup⟩
                            resp_len_on := Nat.add_le_add_right hSt.resp_len_on 1
                            usedOpk_len := Nat.add_le_add_right hSt.usedOpk_len 1
                            usedOpk_lt := fun t ht => (List.mem_cons.mp ht).elim
                              (fun h => h ▸ ⟨k.isLt, j.isLt, o.isLt⟩) (hSt.usedOpk_lt t)
                            usedNoOpk_len := hOn1.usedNoOpk_len
                            usedNoOpk_lt := hSt.usedNoOpk_lt
                            seenKyber_len := Nat.add_le_add_right hSt.seenKyber_len 1
                            seenKyber_lt := fun t ht => (List.mem_cons.mp ht).elim
                              (fun h => h ▸ k.isLt) (hSt.seenKyber_lt t) },
                            ?_, hI.sendOnly, hFgSS', hFgL'⟩
                          intro r hr; simp only [mkSigAcceptState, ↓reduceIte] at hr ⊢
                          rcases List.mem_cons.mp hr with rfl | hT
                          · dsimp only [mkAcceptRespEntry]; exact List.mem_cons_self ..
                          · have hOld := hI.respUsed r hT
                            cases hSidR : r.sid <;> simp only [hSidR] at hOld ⊢
                            · exact List.mem_cons_of_mem _ hOld
                            · exact hOld
                      | false =>
                          rcases hSidNo rfl with ⟨l, rfl, rfl⟩
                          simp only [Bool.false_eq_true, ↓reduceIte] at hNotUsed
                          have hNotU : (k.val, j.val, l.val) ∉ vs.st.inner.fg.base.usedRecvNoOPK :=
                            fun hIn => by rw [List.contains_iff_mem.mpr hIn] at hNotUsed; exact Bool.noConfusion hNotUsed
                          refine ⟨{ hOn1 with
                            shadow := hSh', roVal_form := hVal', fgCtr_le := hCtr', fgSess_len := hFgS',
                            opk_nodup := by simp only [mkSigAcceptState, Bool.false_eq_true, ↓reduceIte]; exact hSt.opk_nodup
                            opk_lt := fun e he => by simp only [mkSigAcceptState, Bool.false_eq_true, ↓reduceIte] at he; exact hSt.opk_lt e he
                            opk_len_on := by simp only [mkSigAcceptState, Bool.false_eq_true, ↓reduceIte]; exact hOn1.opk_len_on
                            resp_nodup := List.nodup_cons.mpr ⟨hI.respUsed.not_mem_respSessions_noOpk hNotU, hSt.resp_nodup⟩
                            resp_len_on := Nat.add_le_add_right hSt.resp_len_on 1
                            usedOpk_len := hOn1.usedOpk_len
                            usedOpk_lt := hSt.usedOpk_lt
                            usedNoOpk_len := Nat.add_le_add_right hSt.usedNoOpk_len 1
                            usedNoOpk_lt := fun t ht => (List.mem_cons.mp ht).elim
                              (fun h => h ▸ ⟨k.isLt, j.isLt, l.isLt⟩) (hSt.usedNoOpk_lt t)
                            seenKyber_len := Nat.add_le_add_right hSt.seenKyber_len 1
                            seenKyber_lt := fun t ht => (List.mem_cons.mp ht).elim
                              (fun h => h ▸ k.isLt) (hSt.seenKyber_lt t) },
                            ?_, hI.sendOnly, hFgSS', hFgL'⟩
                          intro r hr; simp only [mkSigAcceptState, Bool.false_eq_true, ↓reduceIte] at hr ⊢
                          rcases List.mem_cons.mp hr with rfl | hT
                          · dsimp only [mkAcceptRespEntry]; exact List.mem_cons_self ..
                          · have hOld := hI.respUsed r hT
                            cases hSidR : r.sid <;> simp only [hSidR] at hOld ⊢
                            · exact hOld
                            · exact List.mem_cons_of_mem _ hOld
                · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf

private theorem sigHandleRoQuerySpec_stepInv {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {mOn mOff rRo sSess : Nat} {vs : SigVMState S} (hI : SigStepInv S mOn mOff rRo sSess vs)
    (secrets : Bytes) :
    ∀ res ∈ support (sigHandleRoQuerySpec emitPrim emitDdh vs secrets),
      SigStepInv S mOn (mOff + 1) (rRo + 1) sSess res.1 := by
  intro res hMem
  have hMonoSelf : SigStepInv S mOn (mOff + 1) (rRo + 1) sSess vs :=
    hI.mono (Nat.le_refl _) (Nat.le_succ _) (Nat.le_succ _) (Nat.le_refl _)
  have hSt := hI.stInv
  have hOff1 := hSt.mono (Nat.le_refl mOn) (Nat.le_succ mOff)
  simp only [sigHandleRoQuerySpec] at hMem
  cases hPr : parseRoSecrets secrets with
  | some t =>
      rcases t with ⟨d1, d2, d3, d4?, ss⟩
      simp only [hPr, mem_support_bind_iff] at hMem
      rcases hMem with ⟨pos1, hP1, pos2, hP2, pos3, hP3, hMem⟩
      have hMk : ∀ {z : Bytes} {pos : FgPoS},
          pos ∈ support (sigMkSecretPosSpec emitPrim z) → ∃ c, pos = .secret z c := by
        intro z pos hP
        simp only [sigMkSecretPosSpec, mem_support_bind_iff, mem_support_pure_iff] at hP
        rcases hP with ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
      have hTail : ∀ (d4?' : Option Bytes) (pos4? : Option FgPoS),
          parseRoSecrets secrets = some (d1, d2, d3, d4?', ss) →
          (match d4?', pos4? with
            | none, none => True | some d4, some (.secret z4 _) => z4 = d4 | _, _ => False) →
          res ∈ support (sigRoLookupShadowSpec emitDdh pos1 pos2 pos3 pos4? ss
              (decodeRoTreeHit (vs.roTree.lookup secrets)) vs.fgSess >>= fun r =>
            match r with
            | some dk => pure (vs, .drKeyResp dk)
            | none => sampleDRKey96VM >>= fun dk =>
                let e : FgPatchEntry := { pos1, pos2, pos3, pos4?, ss, dk }
                pure ({
                  st := { vs.st with inner := { vs.st.inner with fg :=
                    { vs.st.inner.fg with fgL := e :: vs.st.inner.fg.fgL } } }
                  roTree := vs.roTree.insert secrets (roTreeValToFVal (vs.fgCtr, dk))
                  fgSess := vs.fgSess, fgCtr := vs.fgCtr + 1 }, .drKeyResp dk)) →
          SigStepInv S mOn (mOff + 1) (rRo + 1) sSess res.1 := by
        intro d4?' pos4? hPr' hSec4 hM
        simp only [mem_support_bind_iff] at hM
        rcases hM with ⟨hitRes, hHitMem, hM⟩
        cases hitRes with
        | some dk => simp only [mem_support_pure_iff] at hM; subst hM; exact hMonoSelf
        | none =>
            simp only [mem_support_bind_iff, mem_support_pure_iff] at hM
            rcases hM with ⟨dk, _, rfl⟩
            have hIsP : IsParsedEntry secrets ⟨pos1, pos2, pos3, pos4?, ss, dk⟩ :=
              ⟨d1, d2, d3, d4?', ss, hPr', hMk hP1, hMk hP2, hMk hP3, hSec4, rfl⟩
            have hMiss : vs.roTree.lookup secrets = none := by
              cases hL : vs.roTree.lookup secrets with
              | none => rfl
              | some v =>
                  exfalso
                  rcases hSt.shadow.parsed_below secrets v (by simp [hPr']) hL with ⟨c', dk', rfl, _⟩
                  have hDec : decodeRoTreeHit (vs.roTree.lookup secrets) = some (c', dk') := by
                    rw [hL]; exact decodeRoTreeHit_some_roTreeVal (c', dk')
                  have hNoNone : ∀ (rem : List (Nat × FgPatchEntry)) (p : Nat × DRKey),
                      none ∉ support (sigRoLookupShadowSpec emitDdh pos1 pos2 pos3 pos4? ss (some p) rem) := by
                    intro rem; induction rem with
                    | nil => intro p hIn; simp [sigRoLookupShadowSpec] at hIn
                    | cons hd tl ih =>
                        intro p hIn; simp only [sigRoLookupShadowSpec] at hIn
                        split at hIn
                        · simp at hIn
                        · simp only [mem_support_bind_iff] at hIn
                          rcases hIn with ⟨m, _, hIn⟩; cases m <;> [exact ih p hIn; simp at hIn]
                  rw [hDec] at hHitMem; exact hNoNone vs.fgSess (c', dk') hHitMem
            refine ⟨{ hOff1 with
              shadow := sigShadowInv_insertParsed hSt.shadow hIsP hMiss
              roSize := Nat.le_trans (AvlTree.size_insert_le ..) (Nat.add_le_add_right hSt.roSize 1)
              roVal_form := AvlTree.AllKV_insert
                (allKV_mono hSt.roVal_form fun _ _ ⟨c, d, hv, hc⟩ => ⟨c, d, hv, Nat.le_succ_of_le hc⟩)
                ⟨vs.fgCtr, dk, rfl, Nat.le_succ vs.fgCtr⟩
              fgCtr_le := by have := Nat.add_le_add_right hSt.fgCtr_le 1; rw [Nat.add_right_comm] at this; exact this },
              hI.respUsed, hI.sendOnly, hI.fgSess_le_s,
              by have := Nat.add_le_add_right hI.fgL_le_rs 1; rw [Nat.add_right_comm] at this; exact this⟩
      cases d4? with
      | none =>
          dsimp only at hMem
          simp only [pure_bind] at hMem
          exact hTail none none hPr trivial hMem
      | some d4 =>
          dsimp only at hMem
          rw [map_eq_bind_pure_comp] at hMem
          simp only [mem_support_bind_iff, Function.comp_apply, mem_support_pure_iff] at hMem
          rcases hMem with ⟨pos4?, ⟨p4, hp4, rfl⟩, hM⟩
          rcases hMk hp4 with ⟨c4, rfl⟩
          exact hTail (some d4) (some (.secret d4 c4)) hPr rfl (by rw [mem_support_bind_iff]; exact hM)
  | none =>
      simp only [hPr] at hMem
      cases hDec : decodeRoTreeHit (vs.roTree.lookup secrets) with
      | some p => simp only [hDec, mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
      | none =>
          simp only [hDec, mem_support_bind_iff, mem_support_pure_iff] at hMem
          rcases hMem with ⟨dk, _, rfl⟩
          exact ⟨{ hOff1 with
            shadow := sigShadowInv_insertUnparsed hSt.shadow hPr dk
            roSize := Nat.le_trans (AvlTree.size_insert_le ..) (Nat.add_le_add_right hSt.roSize 1)
            roVal_form := AvlTree.AllKV_insert hSt.roVal_form ⟨0, dk, rfl, Nat.zero_le _⟩ },
            hI.respUsed, hI.sendOnly, hI.fgSess_le_s,
            Nat.le_trans hI.fgL_le_rs (Nat.add_le_add_right (Nat.le_succ rRo) sSess)⟩

theorem sigHandleSpec_stepInv {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    (targetOrdEff : Nat) {mOn mOff rRo sSess : Nat} {vs : SigVMState S}
    (hI : SigStepInv S mOn mOff rRo sSess vs) (gq : KeyIndQuery S) :
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    let rRo' := if isRoQuery gq then rRo + 1 else rRo
    let sSess' := if isSessQuery gq then sSess + 1 else sSess
    ∀ res ∈ support (sigHandleSpec emitPrim emitSig emitDdh targetOrdEff vs gq),
      SigStepInv S mOn' mOff' rRo' sSess' res.1 := by
  intro mOn' mOff' rRo' sSess' res hMem
  have hMonoSelf : SigStepInv S mOn' mOff' rRo' sSess' vs := by
    refine hI.mono ?_ ?_ ?_ ?_
    · dsimp only [mOn']; split <;> [exact Nat.le_refl _; exact Nat.le_succ _]
    · dsimp only [mOff']; split <;> [exact Nat.le_succ _; exact Nat.le_refl _]
    · dsimp only [rRo']; split <;> [exact Nat.le_succ _; exact Nat.le_refl _]
    · dsimp only [sSess']; split <;> [exact Nat.le_succ _; exact Nat.le_refl _]
  unfold sigHandleSpec at hMem
  split at hMem
  · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
  · have hSt := hI.stInv
    have hOn1 := hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff)
    have hUpdSess : ∀ (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S),
        (∀ x, (f x).sid = x.sid) →
        SigStepInv S (mOn + 1) mOff rRo sSess
          { vs with st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with
            base := { vs.st.inner.fg.base with sessions := vs.st.inner.fg.base.sessions.map f } } } } } :=
      fun f hf => ⟨{ hOn1 with
        sess_nodup := by rw [list_map_key_congr (·.sid) _ f hf]; exact hSt.sess_nodup
        sess_len_on := by rw [List.length_map]; exact hOn1.sess_len_on },
        hI.respUsed, fun s hs => by
          rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
          rw [hf x]; exact hI.sendOnly x hx,
        hI.fgSess_le_s, hI.fgL_le_rs⟩
    have hUpdResp : ∀ (f : KeyIndRespEntry S → KeyIndRespEntry S),
        (∀ x, (f x).sid = x.sid) →
        SigStepInv S (mOn + 1) mOff rRo sSess
          { vs with st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with
            base := { vs.st.inner.fg.base with respSessions := vs.st.inner.fg.base.respSessions.map f } } } } } :=
      fun f hf => ⟨{ hOn1 with
        resp_nodup := by rw [list_map_key_congr (·.sid) _ f hf]; exact hSt.resp_nodup
        resp_len_on := by rw [List.length_map]; exact hOn1.resp_len_on },
        fun r hr => by
          rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
          rw [hf x]; exact hI.respUsed x hx,
        hI.sendOnly, hI.fgSess_le_s, hI.fgL_le_rs⟩
    cases gq with
    | initPrin u =>
        change SigStepInv S (mOn + 1) mOff rRo sSess res.1
        simp only [sigHandleInitPrinSpec] at hMem
        split at hMem
        · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
        · next hNot =>
            have hNone : vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) = none := by
              cases hF : vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
              | none => rfl | some _ => simp [hF] at hNot
            simp only [mem_support_bind_iff, mem_support_pure_iff] at hMem
            rcases hMem with ⟨_, _, _, _, rfl⟩
            exact ⟨{ hOn1 with
              prin_nodup := List.nodup_cons.mpr ⟨not_mem_map_fst_of_find?_none hNone, hSt.prin_nodup⟩
              prin_lt := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ u.isLt) (hSt.prin_lt e)
              prin_len_on := Nat.add_le_add_right hSt.prin_len_on 1
              prin_sig_eq := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl⟩) (hSt.prin_sig_eq e)
              resolved_lt := fun u' hu' => by dsimp only at hu'; split at hu' <;> [cases hu'; exact hSt.resolved_lt u' hu']; exact u.isLt },
              hI.respUsed, hI.sendOnly, hI.fgSess_le_s, hI.fgL_le_rs⟩
    | corruptIK u =>
        change SigStepInv S (mOn + 1) mOff rRo sSess res.1
        simp only [sigHandleCorruptIKSpec] at hMem
        cases hF : vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
        | none => simp only [hF, mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
        | some p =>
            simp only [hF, mem_support_pure_iff] at hMem; subst hMem
            exact ⟨{ hOn1 with
              prin_nodup := by rw [list_map_key_congr Prod.fst _ _ (fun e => by split <;> rfl)]; exact hSt.prin_nodup
              prin_lt := fun e he => by rcases List.mem_map.mp he with ⟨x, hx, rfl⟩; split <;> exact hSt.prin_lt x hx
              prin_len_on := by rw [List.length_map]; exact hOn1.prin_len_on
              prin_sig_eq := fun e he => by rcases List.mem_map.mp he with ⟨x, hx, rfl⟩; split <;> exact hSt.prin_sig_eq x hx },
              hI.respUsed, hI.sendOnly, hI.fgSess_le_s, hI.fgL_le_rs⟩
    | genSPK u j =>
        change SigStepInv S (mOn + 1) mOff rRo sSess res.1
        simp only [sigHandleGenSPKSpec] at hMem
        split at hMem
        · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
        · next hNot =>
            have hNone : vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) = none := by
              cases hF : vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
              | none => rfl | some _ => simp [hF] at hNot
            have mkSpk : ∀ (bEntry : SpkBundleEntry) (sb : Nat),
                SigStepInv S (mOn + 1) mOff rRo sSess
                  { vs with st := { vs.st with inner := { vs.st.inner with
                      fg := { vs.st.inner.fg with base := { vs.st.inner.fg.base with
                        spkBundles := ((u.val, j.val), bEntry) :: vs.st.inner.fg.base.spkBundles } }
                      signBudget := sb } } } := fun bEntry sb =>
              ⟨{ hOn1 with
                spk_nodup := List.nodup_cons.mpr ⟨not_mem_map_fst_of_find?_none hNone, hSt.spk_nodup⟩
                spk_lt := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨u.isLt, j.isLt⟩) (hSt.spk_lt e)
                spk_len_on := Nat.add_le_add_right hSt.spk_len_on 1 },
                hI.respUsed, hI.sendOnly, hI.fgSess_le_s, hI.fgL_le_rs⟩
            cases hP : vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
            | none => simp only [hP, mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
            | some p =>
                simp only [hP] at hMem
                split at hMem
                · cases hSB : vs.st.inner.signBudget with
                  | zero => simp only [hSB, mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
                  | succ sb' =>
                      simp only [hSB, mem_support_bind_iff, mem_support_pure_iff] at hMem
                      rcases hMem with ⟨_, _, _, _, _, _, ⟨_, _⟩, _, _, _, rfl⟩; exact mkSpk _ sb'
                · simp only [mem_support_bind_iff, mem_support_pure_iff] at hMem
                  rcases hMem with ⟨_, _, _, _, _, _, _, _, ⟨_, _⟩, _, _, _, _, _, rfl⟩
                  exact mkSpk _ vs.st.inner.signBudget
    | genOPK u j o =>
        change SigStepInv S (mOn + 1) mOff rRo sSess res.1
        simp only [sigHandleGenOPKSpec] at hMem
        split at hMem
        · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
        · next hNot =>
            have hNone : vs.st.inner.fg.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val)) = none := by
              cases hF : vs.st.inner.fg.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val)) with
              | none => rfl | some _ => simp [hF] at hNot
            simp only [mem_support_bind_iff, mem_support_pure_iff] at hMem
            rcases hMem with ⟨_, _, _, _, rfl⟩
            exact ⟨{ hOn1 with
              opk_nodup := List.nodup_cons.mpr ⟨not_mem_map_fst_of_find?_none hNone, hSt.opk_nodup⟩
              opk_lt := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨u.isLt, j.isLt, o.isLt⟩) (hSt.opk_lt e)
              opk_len_on := Nat.add_le_add_right hSt.opk_len_on 1 },
              hI.respUsed, hI.sendOnly, hI.fgSess_le_s, hI.fgL_le_rs⟩
    | initiateOPK u i bundle =>
        exact sigHandleInitiateSpec_stepInv hI true (.sendOPK u i) u bundle trivial res hMem
    | initiateNoOPK u i bundle =>
        exact sigHandleInitiateSpec_stepInv hI false (.sendNoOPK u i) u bundle trivial res hMem
    | acceptOPK k j o hdr =>
        exact sigHandleAcceptSpec_stepInv hI true k j o.val (.recvOPK k j o) hdr
          (fun _ => ⟨o, rfl, rfl⟩) (fun h => Bool.noConfusion h) res hMem
    | acceptNoOPK k j l hdr =>
        exact sigHandleAcceptSpec_stepInv hI false k j l.val (.recvNoOPK k j l) hdr
          (fun h => Bool.noConfusion h) (fun _ => ⟨l, rfl, rfl⟩) res hMem
    | testSession sid =>
        change SigStepInv S (mOn + 1) mOff rRo sSess res.1
        simp only [sigHandleTestSessSpec] at hMem
        split at hMem
        · split at hMem
          · simp only [mem_support_pure_iff] at hMem; subst hMem
            exact hUpdSess _ fun x => by split <;> rfl
          · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
        · split at hMem
          · split at hMem
            · simp only [mem_support_pure_iff] at hMem; subst hMem
              exact hUpdResp _ fun x => by split <;> rfl
            · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
          · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
    | revealSessionKey sid =>
        change SigStepInv S (mOn + 1) mOff rRo sSess res.1
        simp only [sigHandleRevealSessSpec] at hMem
        split at hMem
        · split at hMem
          · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
          · simp only [mem_support_pure_iff] at hMem; subst hMem
            exact hUpdSess _ fun x => by split <;> rfl
        · split at hMem
          · split at hMem
            · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
            · simp only [mem_support_pure_iff] at hMem; subst hMem
              exact hUpdResp _ fun x => by split <;> rfl
          · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
    | roQuery secrets =>
        exact sigHandleRoQuerySpec_stepInv hI secrets res hMem
    | revealDhSecrets =>
        simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
    | registerKey sk =>
        change SigStepInv S (mOn + 1) mOff rRo sSess res.1
        simp only [sigHandleRegisterKeySpec] at hMem
        split at hMem
        · simp only [mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
        · simp only [mem_support_bind_iff, mem_support_pure_iff] at hMem
          rcases hMem with ⟨_, _, _, _, rfl⟩
          exact ⟨{ hOn1 with advKeyPows_len := Nat.add_le_add_right hSt.advKeyPows_len 1 },
            hI.respUsed, hI.sendOnly, hI.fgSess_le_s, hI.fgL_le_rs⟩
    | revealSpkSk u j =>
        change SigStepInv S (mOn + 1) mOff rRo sSess res.1
        simp only [sigHandleRevealSpkSkSpec] at hMem
        cases hF : vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
        | none => simp only [hF, mem_support_pure_iff] at hMem; subst hMem; exact hMonoSelf
        | some p =>
            simp only [hF, mem_support_pure_iff] at hMem; subst hMem
            exact ⟨{ hOn1 with
              spk_nodup := by rw [list_map_key_congr Prod.fst _ _ (fun e => by split <;> rfl)]; exact hSt.spk_nodup
              spk_lt := fun e he => by rcases List.mem_map.mp he with ⟨x, hx, rfl⟩; split <;> exact hSt.spk_lt x hx
              spk_len_on := by rw [List.length_map]; exact hOn1.spk_len_on },
              hI.respUsed, hI.sendOnly, hI.fgSess_le_s, hI.fgL_le_rs⟩



/-! ## §3. Unified Joint Query Budgets (`runSigFunVM_queryBound_*`, `sigFunVMAdv_bounded`) -/

private theorem qb_sigInit (targetOrd : Nat) (S : Setup) (b : QueryBudget) (pk : Bytes) :
    QB (sigInitSpec (W := SigDdhW) targetOrd S b pk) 0 0 0 :=
  QB.bind0 qb_sampleBool fun _ _ => QB.pure

private theorem qb_sigFinish {S : Setup} (vs : SigVMState S) (aOut : Bool) :
    QB (sigFinishSpec (W := SigDdhW) vs aOut) 0 0 0 := QB.pure

private theorem qb_sigLookupSpkSkSpkLoop (wSpk : Bytes) :
    ∀ xs : List ((Nat × Nat) × SpkBundleEntry),
      QB (sigLookupSpkSkSpkLoop primSigDdhOp wSpk xs) xs.length 0 0
  | [] => QB.ret
  | _ :: tl =>
      (QB.bindP (qb_prim _) fun _ _ => by
        split <;> [exact QB.ret; exact qb_sigLookupSpkSkSpkLoop wSpk tl]).mono
        (Nat.le_of_eq (by rw [List.length_cons, Nat.add_comm])) (Nat.le_refl _) (Nat.le_refl _)

private theorem qb_sigLookupSpkSk (spks : List ((Nat × Nat) × SpkBundleEntry))
    (adv : List (Bytes × Bytes)) (spkPk : Bytes) :
    QB (sigLookupSpkSkSpec primSigDdhOp spks adv spkPk) (spks.length + 1) 0 0 :=
  (QB.bindP (nP2 := spks.length) (qb_prim _) fun wSpk _ =>
    (QB.bindP (nP2 := 0) (qb_sigLookupSpkSkSpkLoop wSpk spks) fun res _ => by
      cases res with | some _ => exact QB.ret | none => dsimp only; split <;> exact QB.ret).mono
      (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_refl _) (Nat.le_refl _)).mono
    (Nat.le_of_eq (Nat.add_comm 1 _)) (Nat.le_refl _) (Nat.le_refl _)

private theorem qb_sigExtractForgery (resolvedPrin? : Option Nat) (targetPk : Bytes)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) :
    QB (sigExtractForgerySpec primSigDdhOp resolvedPrin? targetPk ps spks bundle)
      (2 * ps.length + 2) 0 0 := by
  dsimp only [sigExtractForgerySpec]
  split
  · exact QB.bindP (nP2 := 2) (qb_findHonestPrin bundle.ikB ps) fun _ _ =>
      QB.bindP (nP2 := 1) (qb_prim _) fun _ _ =>
        (QB.bindP (nP2 := 0) (qb_prim _) fun _ _ => QB.pure).mono
          (Nat.le_of_eq (Nat.add_zero 1)) (Nat.le_refl _) (Nat.le_refl _)
  · exact QB.ret

private theorem qb_sigMkSecretPos (z : Bytes) : QB (sigMkSecretPosSpec primSigDdhOp z) 1 0 0 :=
  (QB.bindP (nP2 := 0) (qb_prim _) fun _ _ => QB.pure).mono
    (Nat.le_of_eq (Nat.add_zero 1)) (Nat.le_refl _) (Nat.le_refl _)

private theorem qb_sigMkPairPos (pk1 pk2 : Bytes) : QB (sigMkPairPosSpec primSigDdhOp pk1 pk2) 2 0 0 :=
  QB.bindP (nP2 := 1) (qb_prim _) fun _ _ =>
    (QB.bindP (nP2 := 0) (qb_prim _) fun _ _ => QB.pure).mono
      (Nat.le_of_eq (Nat.add_zero 1)) (Nat.le_refl _) (Nat.le_refl _)

private theorem qb_sigComputePos (sk1 sk2 pk1 pk2 : Bytes) :
    QB (sigComputePosSpec primSigDdhOp sk1 sk2 pk1 pk2) 2 0 0 := by
  dsimp only [sigComputePosSpec]
  split
  · exact QB.bindP (qb_prim _) fun _ _ => qb_sigMkSecretPos _
  · split
    · exact QB.bindP (qb_prim _) fun _ _ => qb_sigMkSecretPos _
    · exact qb_sigMkPairPos pk1 pk2

private theorem qb_sigInitFinishPos4 (ekASk : Bytes) (opk? : Option (UInt32 × Bytes)) :
    QB (sigInitFinishPos4Spec primSigDdhOp ekASk opk?) 2 0 0 := by
  cases opk? with
  | none => exact QB.ret
  | some _ =>
      dsimp only [sigInitFinishPos4Spec]
      exact QB.bindP (nP2 := 1) (qb_prim _) fun _ _ =>
        (QB.bindP (nP2 := 0) (qb_sigMkSecretPos _) fun _ _ => QB.pure).mono
          (Nat.le_of_eq (Nat.add_zero 1)) (Nat.le_refl _) (Nat.le_refl _)

private theorem qb_sigAcceptPos4 (isOpk : Bool) (dh4Check : Bytes) :
    QB (sigAcceptPos4Spec primSigDdhOp isOpk dh4Check) 1 0 0 := by
  dsimp only [sigAcceptPos4Spec]
  split
  · exact ((qb_sigMkSecretPos _).map some).weaken fun _ _ => trivial
  · exact QB.ret

private theorem qb_sigDdhEq (p1 p2 : FgPoS) : QB (sigDdhEqSpec ddhOp p1 p2) 0 0 1 := by
  cases p1 <;> cases p2 <;> dsimp only [sigDdhEqSpec]
  · exact QB.ret
  · split <;> [exact qb_guardDdh _ _ _; exact QB.ret]
  · split <;> [exact qb_guardDdh _ _ _; exact QB.ret]
  · exact QB.ret

private theorem qb_sigDdhEqOpt (p1 p2 : Option FgPoS) : QB (sigDdhEqOptSpec ddhOp p1 p2) 0 0 1 := by
  cases p1 <;> cases p2 <;> dsimp only [sigDdhEqOptSpec] <;> first | exact QB.ret | exact qb_sigDdhEq _ _

private theorem qb_sigFgEntryMatches (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS)
    (ss : Bytes) (e : FgPatchEntry) :
    QB (sigFgEntryMatchesSpec ddhOp pos1 pos2 pos3 pos4? ss e) 0 0 4 := by
  dsimp only [sigFgEntryMatchesSpec]
  split
  · exact QB.ret
  · exact QB.bindD (nD2 := 3) (qb_sigDdhEq _ _) fun _ _ =>
      QB.bindD (nD2 := 2) (qb_sigDdhEq _ _) fun _ _ =>
        QB.bindD (nD2 := 1) (qb_sigDdhEq _ _) fun _ _ =>
          (QB.bindD (nD2 := 0) (qb_sigDdhEqOpt _ _) fun _ _ => QB.pure).mono
            (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.add_zero 1))

private theorem qb_sigFgFindMatch (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) :
    ∀ fgL : List FgPatchEntry,
      QB (sigFgFindMatchSpec ddhOp pos1 pos2 pos3 pos4? ss fgL) 0 0 (4 * fgL.length)
  | [] => QB.ret
  | e :: rest =>
      (QB.bindD (nD2 := 4 * rest.length) (qb_sigFgEntryMatches pos1 pos2 pos3 pos4? ss e) fun b _ => by
        cases b <;> [exact qb_sigFgFindMatch pos1 pos2 pos3 pos4? ss rest; exact QB.ret]).mono
        (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_of_eq (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]))

private theorem qb_sigFgPatchOnline (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS)
    (ss : Bytes) (fgL : List FgPatchEntry) (fgSess : List (Nat × FgPatchEntry)) (fgCtr : Nat) :
    QB (sigFgPatchOnlineSpec ddhOp pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr) 0 0 (4 * fgL.length) := by
  dsimp only [sigFgPatchOnlineSpec]
  refine (QB.bindD (nD2 := 0) (qb_sigFgFindMatch pos1 pos2 pos3 pos4? ss fgL) fun oDk _ => ?_).mono
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.add_zero _))
  cases oDk with
  | some _ => exact QB.ret
  | none => exact QB.bind0 qb_sampleDRKey96 fun _ _ => QB.pure

private theorem qb_sigRoLookupShadow (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS)
    (ss : Bytes) (hit? : Option (Nat × DRKey)) :
    ∀ rem : List (Nat × FgPatchEntry),
      QB (sigRoLookupShadowSpec ddhOp pos1 pos2 pos3 pos4? ss hit? rem) 0 0 (4 * rem.length)
  | [] => QB.ret
  | (_, e) :: rest => by
      dsimp only [sigRoLookupShadowSpec]
      have hStep : ∀ h', QB (do
          let m ← sigFgEntryMatchesSpec ddhOp pos1 pos2 pos3 pos4? ss e
          if m = true then pure (some e.dk)
          else sigRoLookupShadowSpec ddhOp pos1 pos2 pos3 pos4? ss h' rest)
          0 0 (4 * (rest.length + 1)) := fun h' =>
        (QB.bindD (nD2 := 4 * rest.length) (qb_sigFgEntryMatches pos1 pos2 pos3 pos4? ss e)
          fun b _ => by cases b <;> [exact qb_sigRoLookupShadow pos1 pos2 pos3 pos4? ss h' rest; exact QB.ret]).mono
          (Nat.le_refl _) (Nat.le_refl _)
          (Nat.le_of_eq (by rw [Nat.mul_succ, Nat.add_comm]))
      cases hit? with
      | none => exact hStep none
      | some p => dsimp only; split <;> [exact QB.ret; exact hStep (some p)]

private theorem qb_sigInitiateFinish {S : Setup} (vs : SigVMState S)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (peer? : Option (Nat × PrincipalEntry)) (ekASk ss kemCt : Bytes) :
    QB (sigInitiateFinishSpec primSigDdhOp ddhOp vs sid uEntry bundle peer? ekASk ss kemCt)
      (vs.st.inner.fg.base.spkBundles.length + 8 * vs.st.inner.fg.base.respSessions.length + 10)
      0 (4 * vs.st.inner.fg.fgL.length)
      (fun res => res.1.st.inner.signBudget = vs.st.inner.signBudget) := by
  dsimp only [sigInitiateFinishSpec]
  refine (QB.bindP (qb_prim _) fun _ _ =>
    QB.bindP (qb_sigLookupSpkSk _ _ _) fun _ _ =>
    QB.bindP (qb_sigComputePos _ _ _ _) fun _ _ =>
    QB.bindP (qb_prim _) fun _ _ =>
    QB.bindP (qb_sigMkSecretPos _) fun _ _ =>
    QB.bindP (qb_prim _) fun _ _ =>
    QB.bindP (qb_sigMkSecretPos _) fun _ _ =>
    QB.bindP (qb_sigInitFinishPos4 _ _) fun _ _ =>
    QB.bindD (qb_sigFgPatchOnline _ _ _ _ _ _ _ _) fun _ _ =>
    (QB.bindP (nP2 := 0) (qb_findPartner _ _ _) fun p? _ => by
      cases p? with
      | some _ => exact QB.pureP rfl
      | none => exact QB.bind0 qb_sampleDRKey96 fun _ _ => QB.pureP rfl).mono
      (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_refl _) (Nat.le_refl _)).mono ?_ (Nat.le_refl _)
      (Nat.le_of_eq (Nat.add_zero _))
  exact Nat.le_of_eq (by rw [show (10 : Nat) = 1 + 1 + 2 + 1 + 1 + 1 + 1 + 2 from rfl]; simp only [Nat.add_assoc]; ac_rfl)

private theorem qb_sigHandleInitiate {S : Setup} (vs : SigVMState S)
    (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) :
    QB (sigHandleInitiateSpec primSigDdhOp ddhOp vs isOpk sid u bundle)
      (6 * vs.st.inner.fg.base.principals.length + 3 * vs.st.inner.fg.base.spkBundles.length +
        2 * vs.st.inner.fg.base.opkEntries.length + 8 * vs.st.inner.fg.base.respSessions.length + 18)
      0 (4 * vs.st.inner.fg.fgL.length)
      (fun res => res.1.st.inner.signBudget = vs.st.inner.signBudget) := by
  let Lp := vs.st.inner.fg.base.principals.length
  let Ls := vs.st.inner.fg.base.spkBundles.length
  let Lo := vs.st.inner.fg.base.opkEntries.length
  let Lr := vs.st.inner.fg.base.respSessions.length
  let Lfg := vs.st.inner.fg.fgL.length
  let Mfin := Ls + 8 * Lr + 10
  let Mpost := 2 * Lp + (2 + (1 + Mfin))
  let Mkosk := 2 * Lp + 2 * Ls + 2 * Lo + 3
  dsimp only [sigHandleInitiateSpec]
  refine (QB.bindP (nP2 := Mkosk + Mpost) (qb_sigExtractForgery _ _ _ _ bundle) fun fg? _ => ?_).mono
    ?_ (Nat.le_refl _) (Nat.le_refl _)
  · cases fg? with
    | some _ => exact QB.retP rfl
    | none =>
        by_cases hOpk : (if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome) = true
        · simp only [hOpk, ↓reduceIte]
          split; · exact QB.retP rfl
          split; · exact QB.retP rfl
          refine QB.bindP (nP2 := Mpost) (qb_koskBundleOk _ _ _ _ bundle) fun ok _ => ?_
          cases ok with
          | false => exact QB.retP rfl
          | true =>
              simp only [↓reduceIte, sigHandleInitiatePostKoskSpec]
              refine QB.bind0 (qb_sampleBytes 32) fun _ _ =>
                QB.bind0 (qb_sampleBytes 32) fun _ _ =>
                QB.bindP (nP2 := 2 + (1 + Mfin)) (qb_findHonestPrin bundle.ikB _) fun _ _ =>
                QB.bindP (nP2 := 1 + Mfin) (qb_checkBundleSigs _ _ _ _ _) fun sigOk _ => ?_
              cases sigOk with
              | false => exact QB.retP rfl
              | true =>
                  simp only [↓reduceIte]
                  refine QB.bindP (nP2 := Mfin) (qb_prim _) fun enc? _ => ?_
                  cases enc? with
                  | none => exact QB.retP rfl
                  | some sc => exact qb_sigInitiateFinish vs sid _ bundle _ _ sc.1 sc.2
        · simp only [hOpk]; exact QB.retP rfl
  · dsimp only [Mkosk, Mpost, Mfin, Lp, Ls, Lo, Lr]
    rw [show 6 * vs.st.inner.fg.base.principals.length =
        2 * vs.st.inner.fg.base.principals.length + 2 * vs.st.inner.fg.base.principals.length +
        2 * vs.st.inner.fg.base.principals.length from by rw [← Nat.add_mul, ← Nat.add_mul],
      show 3 * vs.st.inner.fg.base.spkBundles.length =
        2 * vs.st.inner.fg.base.spkBundles.length + vs.st.inner.fg.base.spkBundles.length from by rw [Nat.succ_mul],
      show (18 : Nat) = 2 + 3 + 2 + 1 + 10 from rfl]
    simp only [Nat.add_assoc]; exact Nat.le_of_eq (by ac_rfl)

private theorem qb_sigAcceptFinish {S : Setup} (vs : SigVMState S)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (senderHonest : Bool) (dh4Check ss : Bytes) :
    QB (sigAcceptFinishSpec primSigDdhOp ddhOp vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr senderHonest dh4Check ss)
      (8 * vs.st.inner.fg.base.sessions.length + 7) 0 (4 * vs.st.inner.fg.fgL.length)
      (fun res => res.1.st.inner.signBudget = vs.st.inner.signBudget) := by
  dsimp only [sigAcceptFinishSpec]
  refine (QB.bindP (qb_sigComputePos _ _ _ _) fun _ _ =>
    QB.bindP (qb_sigComputePos _ _ _ _) fun _ _ =>
    QB.bindP (qb_sigComputePos _ _ _ _) fun _ _ =>
    QB.bindP (qb_sigAcceptPos4 _ _) fun _ _ =>
    QB.bindD (qb_sigFgPatchOnline _ _ _ _ _ _ _ _) fun _ _ =>
    (QB.bindP (nP2 := 0) (qb_findPartner _ _ _) fun p? _ => by
      cases p? with
      | some _ => exact QB.pureP rfl
      | none => exact QB.bind0 qb_sampleDRKey96 fun _ _ => QB.pureP rfl).mono
      (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_refl _) (Nat.le_refl _)).mono ?_ (Nat.le_refl _)
      (Nat.le_of_eq (Nat.add_zero _))
  exact Nat.le_of_eq (by rw [show (7 : Nat) = 2 + 2 + 2 + 1 from rfl]; simp only [Nat.add_assoc]; ac_rfl)

private theorem qb_sigHandleAccept {S : Setup} (vs : SigVMState S)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (hdr : HandshakeHdr) :
    QB (sigHandleAcceptSpec primSigDdhOp ddhOp vs isOpk k j thirdVal sid hdr)
      (2 * vs.st.inner.fg.base.principals.length + 8 * vs.st.inner.fg.base.sessions.length + 13)
      0 (4 * vs.st.inner.fg.fgL.length)
      (fun res => res.1.st.inner.signBudget = vs.st.inner.signBudget) := by
  let Lsess := vs.st.inner.fg.base.sessions.length
  let Lfg := vs.st.inner.fg.fgL.length
  let Mfin := 8 * Lsess + 7
  let Mpost := 1 + (1 + (1 + (1 + (1 + Mfin))))
  have hTail : ∀ (senderHonest koskOk : Bool),
      QB (if (!koskOk) = true then pure (vs, KeyIndResponse.noneResp)
        else match vs.st.inner.fg.base.principals.find? (fun (e : Nat × PrincipalEntry) => e.1 == k.val) with
          | none => pure (vs, KeyIndResponse.noneResp)
          | some (_, kEntry) =>
            match vs.st.inner.fg.base.spkBundles.find? (fun (e : (Nat × Nat) × SpkBundleEntry) => e.1 == (k.val, j.val)) with
            | none => pure (vs, KeyIndResponse.noneResp)
            | some (_, bEntry) =>
              match sigAcceptOpkLookup vs isOpk k.val j.val thirdVal with
              | none => pure (vs, KeyIndResponse.noneResp)
              | some oEntry? =>
                sigHandleAcceptPostLookupSpec primSigDdhOp ddhOp vs isOpk k j thirdVal sid
                  kEntry bEntry oEntry? hdr senderHonest)
        Mpost 0 (4 * Lfg) (fun res => res.1.st.inner.signBudget = vs.st.inner.signBudget) := by
    intro senderHonest koskOk
    split; · exact QB.retP rfl
    split; · exact QB.retP rfl
    split; · exact QB.retP rfl
    cases sigAcceptOpkLookup vs isOpk k.val j.val thirdVal with
    | none => exact QB.retP rfl
    | some oEntry? =>
        dsimp only [sigHandleAcceptPostLookupSpec]
        refine QB.bindP (qb_prim _) fun _ _ =>
          QB.bindP (qb_prim _) fun _ _ =>
          QB.bindP (qb_prim _) fun _ _ =>
          QB.bindP (nP1 := 1) (nP2 := 1 + Mfin)
            (by cases oEntry? with | none => exact QB.ret | some _ => exact qb_prim _) fun _ _ =>
          QB.bindP (nP2 := Mfin) (qb_prim _) fun ss? _ => ?_
        split <;> split <;>
          first
          | exact QB.retP rfl
          | (cases ss? with
             | none => exact QB.retP rfl
             | some ss => exact qb_sigAcceptFinish vs isOpk k j thirdVal sid _ _ oEntry? hdr senderHonest _ ss)
  dsimp only [sigHandleAcceptSpec]
  split; · exact QB.retP rfl
  by_cases hUsed :
      ((if isOpk = true then vs.st.inner.fg.base.usedRecvOPK else vs.st.inner.fg.base.usedRecvNoOPK).contains
        (k.val, j.val, thirdVal)) = true
  · simp only [hUsed, ↓reduceIte]; exact QB.retP rfl
  simp only [hUsed]
  refine (QB.bindP (nP2 := 1 + Mpost) (qb_findHonestPrin hdr.ikAPk _) fun p? _ => ?_).mono
    ?_ (Nat.le_refl _) (Nat.le_refl _)
  · cases p?.isSome with
    | true =>
        simp only [↓reduceIte, pure_bind]
        exact (hTail true true).mono (Nat.le_add_left Mpost 1) (Nat.le_refl _) (Nat.le_refl _)
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact QB.bindP (nP2 := Mpost) (qb_isAdvReg _ _) fun koskOk _ => hTail false koskOk
  · dsimp only [Mpost, Mfin]
    rw [show (13 : Nat) = 1 + 1 + 1 + 1 + 1 + 1 + 7 from rfl]; simp only [Nat.add_assoc]; exact Nat.le_of_eq (by ac_rfl)

private theorem qb_sigHandleRoQuery {S : Setup} (vs : SigVMState S) (secrets : Bytes) :
    QB (sigHandleRoQuerySpec primSigDdhOp ddhOp vs secrets) 4 0 (4 * vs.fgSess.length)
      (fun res => res.1.st.inner.signBudget = vs.st.inner.signBudget) := by
  dsimp only [sigHandleRoQuerySpec]
  cases parseRoSecrets secrets with
  | none =>
      dsimp only; split
      · exact QB.retP rfl
      · exact QB.bind0 qb_sampleDRKey96 fun _ _ => QB.retP rfl
  | some t =>
      rcases t with ⟨d1, d2, d3, d4?, ss⟩; dsimp only
      refine QB.bindP (nP2 := 3) (qb_sigMkSecretPos d1) fun p1 _ =>
        QB.bindP (nP2 := 2) (qb_sigMkSecretPos d2) fun p2 _ =>
        QB.bindP (nP2 := 1) (qb_sigMkSecretPos d3) fun p3 _ => ?_
      have hShadow : ∀ pos4? : Option FgPoS,
          QB (sigRoLookupShadowSpec ddhOp p1 p2 p3 pos4? ss
              (decodeRoTreeHit (vs.roTree.lookup secrets)) vs.fgSess >>= fun r =>
            match r with
            | some dk => pure (vs, KeyIndResponse.drKeyResp dk)
            | none => do
                let dk ← sampleDRKey96VM
                let e : FgPatchEntry := { pos1 := p1, pos2 := p2, pos3 := p3, pos4?, ss, dk }
                pure ({ st := { vs.st with inner := { vs.st.inner with fg :=
                          { vs.st.inner.fg with fgL := e :: vs.st.inner.fg.fgL } } },
                        roTree := vs.roTree.insert secrets (roTreeValToFVal (vs.fgCtr, dk)),
                        fgSess := vs.fgSess, fgCtr := vs.fgCtr + 1 }, .drKeyResp dk))
            0 0 (4 * vs.fgSess.length)
            (fun res => res.1.st.inner.signBudget = vs.st.inner.signBudget) := fun pos4? =>
        (QB.bindD (nD2 := 0) (qb_sigRoLookupShadow _ _ _ _ _ _ _) fun r _ => by
          cases r with
          | some _ => exact QB.pureP rfl
          | none => exact QB.bind0 qb_sampleDRKey96 fun _ _ => QB.pureP rfl).mono
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.add_zero _))
      cases d4? with
      | none =>
          simp only [pure_bind]
          exact (hShadow none).mono (Nat.zero_le 1) (Nat.le_refl _) (Nat.le_refl _)
      | some d4 =>
          exact (QB.bindP (nP2 := 0) ((qb_sigMkSecretPos d4).map some) fun pos4? _ =>
            hShadow pos4?).mono (Nat.le_of_eq (Nat.add_zero 1)) (Nat.le_refl _) (Nat.le_refl _)

private def sigSessPrimCost (S : Setup) : Nat := 16 * (5 * S.N_dh + S.N_sess_tot + 12)

private theorem sigSessPrimCost_ge_32 (S : Setup) : 32 ≤ sigSessPrimCost S := by
  unfold sigSessPrimCost
  exact Nat.le_trans (by decide : 32 ≤ 16 * 12) (Nat.mul_le_mul_left 16 (Nat.le_add_left 12 _))

/-- Unified single-pass `(prim, sig, ddh, signBudget)` step bound for `sigHandleSpec`. -/
private theorem qb_sigHandle {S : Setup} (targetOrdEff : Nat) {mOn mOff rRo sSess : Nat}
    {vs : SigVMState S} (hI : SigStepInv S mOn mOff rRo sSess vs) (gq : KeyIndQuery S) :
    ∃ d : Nat, d ≤ 2 * vs.st.inner.signBudget ∧
      QB (sigHandleSpec primSigDdhOp sigSignOp ddhOp targetOrdEff vs gq)
        (if isSessQ gq then sigSessPrimCost S else 32) d
        (if isRoQuery gq then 4 * sSess else if isSessQ gq then 4 * (rRo + sSess) else 0)
        (fun res => d + 2 * res.1.st.inner.signBudget ≤ 2 * vs.st.inner.signBudget) := by
  have hZ : ∀ {nP nD : Nat} {mx : OracleComp (unifSpec + SigDdhW) (SigVMState S × KeyIndResponse)},
      QB mx nP 0 nD (fun res => res.1.st.inner.signBudget = vs.st.inner.signBudget) →
      nP ≤ (if isSessQ gq then sigSessPrimCost S else 32) →
      nD ≤ (if isRoQuery gq then 4 * sSess else if isSessQ gq then 4 * (rRo + sSess) else 0) →
      ∃ d : Nat, d ≤ 2 * vs.st.inner.signBudget ∧
        QB mx (if isSessQ gq then sigSessPrimCost S else 32) d
          (if isRoQuery gq then 4 * sSess else if isSessQ gq then 4 * (rRo + sSess) else 0)
          (fun res => d + 2 * res.1.st.inner.signBudget ≤ 2 * vs.st.inner.signBudget) :=
    fun h hP hD => ⟨0, Nat.zero_le _,
      (h.mono hP (Nat.le_refl 0) hD).weaken fun res hEq => Nat.le_of_eq (by rw [Nat.zero_add, hEq])⟩
  have hCExpand : sigSessPrimCost S = 80 * S.N_dh + 16 * S.N_sess_tot + 192 := by
    unfold sigSessPrimCost; rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
  unfold sigHandleSpec
  split
  · exact hZ (QB.retP rfl) (Nat.zero_le _) (Nat.zero_le _)
  · cases gq with
    | initPrin u =>
        simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, sigHandleInitPrinSpec]
        refine ⟨0, Nat.zero_le _, ?_⟩
        split
        · exact QB.retP (Nat.le_of_eq (Nat.zero_add _))
        · exact QB.bind0 (qb_sampleBytes 32) fun _ _ =>
            QB.bindP (nP2 := 31) (qb_prim _) fun _ _ => QB.retP (Nat.le_of_eq (Nat.zero_add _))
    | corruptIK u =>
        simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, sigHandleCorruptIKSpec]
        refine ⟨0, Nat.zero_le _, ?_⟩
        split <;> exact QB.retP (Nat.le_of_eq (Nat.zero_add _))
    | genSPK u j =>
        simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, sigHandleGenSPKSpec]
        split; · exact ⟨0, Nat.zero_le _, QB.retP (Nat.le_of_eq (Nat.zero_add _))⟩
        cases vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
        | none => exact ⟨0, Nat.zero_le _, QB.retP (Nat.le_of_eq (Nat.zero_add _))⟩
        | some _ =>
            dsimp only; split
            · cases hSB : vs.st.inner.signBudget with
              | zero => exact ⟨0, Nat.zero_le _, QB.retP (Nat.le_of_eq (by rw [Nat.zero_add, hSB]))⟩
              | succ sb' =>
                  dsimp only
                  refine ⟨2, by rw [Nat.mul_succ, Nat.add_comm]; exact Nat.le_add_right 2 _, ?_⟩
                  exact QB.bind0 (qb_sampleBytes 32) fun _ _ =>
                    QB.bindP (nP2 := 31) (qb_prim _) fun _ _ =>
                    QB.bindS (nS2 := 1) (qb_sig _) fun _ _ =>
                    QB.bindP (nP2 := 30) qb_sampleKemKeyGen fun _ _ =>
                    QB.bindS (nS2 := 0) (qb_sig _) fun _ _ =>
                      QB.retP (Nat.le_of_eq (by rw [Nat.mul_succ, Nat.add_comm]))
            · refine ⟨0, Nat.zero_le _, ?_⟩
              exact QB.bind0 (qb_sampleBytes 32) fun _ _ =>
                QB.bindP (nP2 := 31) (qb_prim _) fun _ _ =>
                QB.bind0 (qb_sampleBytes 64) fun _ _ =>
                QB.bindP (nP2 := 30) (qb_prim _) fun _ _ =>
                QB.bindP (nP2 := 29) qb_sampleKemKeyGen fun _ _ =>
                QB.bind0 (qb_sampleBytes 64) fun _ _ =>
                QB.bindP (nP2 := 28) (qb_prim _) fun _ _ => QB.retP (Nat.le_of_eq (Nat.zero_add _))
    | genOPK u j o =>
        simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, sigHandleGenOPKSpec]
        refine ⟨0, Nat.zero_le _, ?_⟩
        split
        · exact QB.retP (Nat.le_of_eq (Nat.zero_add _))
        · exact QB.bind0 (qb_sampleBytes 32) fun _ _ =>
            QB.bindP (nP2 := 31) (qb_prim _) fun _ _ => QB.retP (Nat.le_of_eq (Nat.zero_add _))
    | initiateOPK u i bundle | initiateNoOPK u i bundle =>
        refine hZ (qb_sigHandleInitiate vs _ _ u bundle) ?_ (Nat.mul_le_mul_left 4 hI.fgL_le_rs)
        simp only [isSessQ, ↓reduceIte]; rw [hCExpand]
        have h11 : 6 * S.N_dh + 3 * S.N_dh + 2 * S.N_dh = 11 * S.N_dh := by
          rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.le_trans
          (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul_left 6 hI.stInv.prin_len_le_N_dh)
            (Nat.mul_le_mul_left 3 hI.stInv.spk_len_le_N_dh))
            (Nat.mul_le_mul_left 2 hI.stInv.opk_len_le_N_dh))
            (Nat.mul_le_mul_left 8 hI.stInv.resp_len_le_N_sess_tot)) 18)
          (by
            rw [h11]
            exact Nat.add_le_add (Nat.add_le_add
              (Nat.mul_le_mul_right S.N_dh (by decide)) (Nat.mul_le_mul_right S.N_sess_tot (by decide))) (by decide))
    | acceptOPK k j o hdr | acceptNoOPK k j l hdr =>
        refine hZ (qb_sigHandleAccept vs _ k j _ _ hdr) ?_ (Nat.mul_le_mul_left 4 hI.fgL_le_rs)
        simp only [isSessQ, ↓reduceIte]; rw [hCExpand]
        have h10 : 2 * S.N_dh + 8 * S.N_dh = 10 * S.N_dh := by rw [← Nat.add_mul]
        exact Nat.le_trans
          (Nat.add_le_add_right (Nat.add_le_add
            (Nat.mul_le_mul_left 2 hI.stInv.prin_len_le_N_dh)
            (Nat.mul_le_mul_left 8 (hI.stInv.sess_len_le_N_dh hI.sendOnly))) 13)
          (by
            rw [h10]
            exact Nat.add_le_add
              (Nat.le_trans (Nat.mul_le_mul_right S.N_dh (by decide)) (Nat.le_add_right _ _)) (by decide))
    | testSession sid =>
        simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, sigHandleTestSessSpec]
        refine ⟨0, Nat.zero_le _, ?_⟩
        split <;> [split; (split <;> [split; skip])] <;> exact QB.retP (Nat.le_of_eq (Nat.zero_add _))
    | revealSessionKey sid =>
        simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, sigHandleRevealSessSpec]
        refine ⟨0, Nat.zero_le _, ?_⟩
        split <;> [split; (split <;> [split; skip])] <;> exact QB.retP (Nat.le_of_eq (Nat.zero_add _))
    | roQuery secrets =>
        exact hZ (qb_sigHandleRoQuery vs secrets) (by simp only [isSessQ, Bool.false_eq_true, ↓reduceIte]; decide)
          (by simp only [isRoQuery, ↓reduceIte]; exact Nat.mul_le_mul_left 4 hI.fgSess_le_s)
    | revealDhSecrets =>
        simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte]
        exact ⟨0, Nat.zero_le _, QB.retP (Nat.le_of_eq (Nat.zero_add _))⟩
    | registerKey sk =>
        simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, sigHandleRegisterKeySpec]
        refine ⟨0, Nat.zero_le _, ?_⟩
        split
        · exact QB.retP (Nat.le_of_eq (Nat.zero_add _))
        · exact QB.bindP (nP2 := 31) (qb_prim _) fun _ _ =>
            QB.bindP (nP2 := 30) (qb_prim _) fun _ _ => QB.retP (Nat.le_of_eq (Nat.zero_add _))
    | revealSpkSk u j =>
        simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, sigHandleRevealSpkSkSpec]
        refine ⟨0, Nat.zero_le _, ?_⟩
        split <;> exact QB.retP (Nat.le_of_eq (Nat.zero_add _))

private theorem sigHandleSwap_inv {S : Setup} (targetOrdEff : Nat)
    {mOn mOff rRo sSess : Nat} {vs : SigVMState S} (hI : SigStepInv S mOn mOff rRo sSess vs)
    (gq : KeyIndQuery S) (res : KeyIndResponse × SigVMState S)
    (hm : res ∈ support (Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp targetOrdEff vs gq)) :
    SigStepInv S (if isRoQuery gq then mOn else mOn + 1) (if isRoQuery gq then mOff + 1 else mOff)
      (if isRoQuery gq then rRo + 1 else rRo) (if isSessQ gq then sSess + 1 else sSess) res.2 :=
  sigHandleSpec_stepInv (W := SigDdhW) targetOrdEff hI gq (res.2, res.1) (mem_support_map_swap hm)

/-- Tight signing-oracle query bound for `runSigFunVM`: at most `2 * min S.N_spk_tot S.N_recv`. -/
theorem runSigFunVM_queryBound_sig (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    (runSigFunVM primSigDdhOp sigSignOp ddhOp targetOrd S b A.1.run pk).IsQueryBoundP
      (fun q => (match q with | .inr (.inr (.inl _)) => true | _ => false) = true)
      (2 * min S.N_spk_tot S.N_recv) := by
  unfold runSigFunVM runTransducer1
  refine (OracleComp.isQueryBoundP_bind (qb_sigInit targetOrd S b pk).2.1 fun vs0 hVs0 => ?_).mono
    (Nat.le_of_eq (Nat.zero_add _))
  rcases sigInitSpec_stepInv (W := SigDdhW) targetOrd S b pk vs0 hVs0 with ⟨hI0, hSB0⟩
  have hLoop := transducer1_loop_qb_budget (P := fun x => isSigW x = true)
    (fun _ h => Bool.noConfusion h)
    (Inv := fun mOn mOff vs => ∃ r s, SigStepInv S mOn mOff r s vs)
    (B := fun vs => 2 * vs.st.inner.signBudget)
    (fun vs gq => Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq)
    (fun p => sigFinishSpec (W := SigDdhW) p.2 p.1)
    (fun _ _ _ _ _ => (qb_sigFinish _ _).2.1)
    (fun _ _ st gq ⟨_, _, hI⟩ k hk => by
      rcases qb_sigHandle (effTargetOrd targetOrd b) hI gq with ⟨d, hdLe, hQ⟩
      refine (OracleComp.isQueryBoundP_bind (m := 2 * st.st.inner.signBudget - d)
        ((OracleComp.isQueryBoundP_map_iff ..).mpr hQ.2.1) fun res hm => ?_).mono
        (Nat.le_of_eq (Nat.add_sub_of_le hdLe))
      exact (hk res hm ⟨_, _, sigHandleSwap_inv _ hI gq res hm⟩).mono
        (Nat.le_sub_of_add_le' (hQ.2.2.2 _ (mem_support_map_swap hm))))
    A.1.run vs0 ⟨0, 0, hI0⟩
  exact hLoop.mono (by rw [hSB0]; exact Nat.mul_le_mul_left 2 (Nat.min_le_right _ _))

/-- Tight DDH-oracle query bound for `runSigFunVM`: at most `gdhQueryBudget S b`. -/
theorem runSigFunVM_queryBound_ddh (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    (runSigFunVM primSigDdhOp sigSignOp ddhOp targetOrd S b A.1.run pk).IsQueryBoundP
      (fun q => (match q with | .inr (.inr (.inr _)) => true | _ => false) = true)
      (gdhQueryBudget S b) := by
  unfold runSigFunVM runTransducer1
  refine (OracleComp.isQueryBoundP_bind (qb_sigInit targetOrd S b pk).2.2.1 fun vs0 hVs0 => ?_).mono
    (Nat.le_of_eq (Nat.zero_add _))
  exact transducer1_qb_ddh_budget (SigStepInv S) 0 (Nat.zero_le _)
    (fun vs gq => Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq)
    (fun p => sigFinishSpec (W := SigDdhW) p.2 p.1)
    (fun _ _ _ _ _ _ _ _ => (qb_sigFinish _ _).2.2.1)
    (fun _ _ _ _ _ gq hI => by
      rcases qb_sigHandle (effTargetOrd targetOrd b) hI gq with ⟨_, _, hQ⟩
      exact (OracleComp.isQueryBoundP_map_iff ..).mpr hQ.2.2.1)
    (fun _ _ _ _ _ gq hI res hm => sigHandleSwap_inv _ hI gq res hm)
    A vs0 (sigInitSpec_stepInv (W := SigDdhW) targetOrd S b pk vs0 hVs0).1

/-- Tight primitive-oracle query bound for `runSigFunVM`: at most `gdhPrimQueryBudget S b`. -/
theorem runSigFunVM_queryBound_prim (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    (runSigFunVM primSigDdhOp sigSignOp ddhOp targetOrd S b A.1.run pk).IsQueryBoundP
      (fun q => (match q with | .inr (.inl _) => true | _ => false) = true)
      (gdhPrimQueryBudget S b) := by
  unfold runSigFunVM runTransducer1
  refine (OracleComp.isQueryBoundP_bind (qb_sigInit targetOrd S b pk).1 fun vs0 hVs0 => ?_).mono
    (Nat.le_of_eq (Nat.zero_add _))
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  have hLoop := transducer1_loop_qb_prim
    (fun mOn mOff vs => ∃ r s, SigStepInv S mOn mOff r s vs) (sigSessPrimCost S) 0
    (sigSessPrimCost_ge_32 S)
    (fun vs gq => Prod.swap <$> sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq)
    (fun p => sigFinishSpec (W := SigDdhW) p.2 p.1)
    (fun _ _ _ _ _ => (qb_sigFinish _ _).1)
    (fun _ _ _ gq ⟨_, _, hI⟩ => by
      rcases qb_sigHandle (effTargetOrd targetOrd b) hI gq with ⟨_, _, hQ⟩
      exact (OracleComp.isQueryBoundP_map_iff ..).mpr hQ.1)
    (fun _ _ _ gq ⟨_, _, hI⟩ res hm => ⟨_, _, sigHandleSwap_inv _ hI gq res hm⟩)
    A.1.run vs0 ⟨0, 0, (sigInitSpec_stepInv (W := SigDdhW) targetOrd S b pk vs0 hVs0).1⟩
    A.2.2.2.2.1 (keyInd_sess_bound A) (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
  refine hLoop.mono ?_
  unfold gdhPrimQueryBudget sigSessPrimCost; dsimp only
  rw [Nat.add_zero, Nat.mul_right_comm 16 (M_sess + 1) _]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ M_sess)) _

/-- Combined target-oracle (`q.isRight = true`) query bound for `runSigFunVM`, matching
    `sigFunVMAdv.q_sig + sigFunVMAdv.q_ddh + sigFunVMAdv.q_prim`. -/
theorem runSigFunVM_queryBound_right (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    (runSigFunVM primSigDdhOp sigSignOp ddhOp targetOrd S b A.1.run pk).IsQueryBoundP
      (fun q => q.isRight = true)
      (2 * min S.N_spk_tot S.N_recv + gdhQueryBudget S b + gdhPrimQueryBudget S b) :=
  isQB_sigDdh_right
    (runSigFunVM_queryBound_sig targetOrd S b A pk)
    (runSigFunVM_queryBound_ddh targetOrd S b A pk)
    (runSigFunVM_queryBound_prim targetOrd S b A pk)

/-- Full `GapSigEufCmaAdv.Bounded` + specification query-budget bounds for `sigFunVMAdv`,
    matching `ShallowCombiner.le_inSecGapSig` directly. -/
theorem sigFunVMAdv_bounded (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (sigFunVMAdv targetOrd S b A).Bounded ∧
      (sigFunVMAdv targetOrd S b A).q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
      (sigFunVMAdv targetOrd S b A).q_ddh ≤ gdhQueryBudget S b ∧
      (sigFunVMAdv targetOrd S b A).q_prim ≤ gdhPrimQueryBudget S b :=
  ⟨⟨fun pk => routeUnifAssoc_queryBound_sig _ (runSigFunVM_queryBound_sig targetOrd S b A pk),
    fun pk => routeUnifAssoc_queryBound_ddh _ (runSigFunVM_queryBound_ddh targetOrd S b A pk),
    fun pk => routeUnifAssoc_queryBound_prim _ (runSigFunVM_queryBound_prim targetOrd S b A pk)⟩,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

end
end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigQueryBounds
