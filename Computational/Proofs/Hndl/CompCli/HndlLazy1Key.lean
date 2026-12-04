/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.MainHaltedKeyInd
import Computational.Proofs.E2E.TagSync1KeyReal
import Computational.Proofs.E2E.ComposedPrefixHelpers
import Computational.Proofs.SignalWireRoundTrip
import VCVio.EvalDist.Monad.Basic

/-!
# Lazy-vs-Exact 1-Key Prefix Equivalence for the HNDL Session-Tracked Driver

Proves tag-synchronized lazy `DRKey` coupling at creation index `k` for
`pqxdhKeyIndImpl1KeyHndl S P` (where `.revealDhSecrets` is enabled and end-of-game freshness uses
`allTestedSessionsFreshHndl`):

1. Defines the HNDL session-tracked prefix drivers and experiments
   (`bhHndlE2EDrvImplGenWithSessionTracked`, `bhHndlE2EDrvImplPrefixWithSessionTracked`,
   `bhHndlPrefixExactFullExpWithSessionTracked`, `bhHndlPrefixLazyFullExpWithSessionTracked`,
   `bhHndlPrefixHybExpWithSessionTracked`).
2. Proves eager-to-lazy equivalence for `pqxdhKeyIndImpl1KeyHndl` at `secb = false`, using the fact
   that `.revealDhSecrets` only reads X25519 scalars (`secIKA0`, `spkSk`, `opkSk`, `ekASk`) and
   never touches `drKeyRand` or `randCache`.
3. Proves `evalDist_bhHndlPrefixLazyFullExp_eq_Exact` by reusing `TagSync1KeyReal`'s
   `DrvTagSyncInv1KeyReal`, `pqxdhKeyIndTagImpl1KeyReal_non_test_sync`, and
   `tagImpl1KeyReal_startDR_steps`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoGames.SM (GameState initState)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open Proofs.SignalPqxdh.Security (CacheLens evalCache_eq_pure_lookupCacheKey_of_isSome
  evalCache_eq_sample_of_find_none find_cons_isSome_of_isSome find_none_of_length_lt freshPidBytes
  freshPidBytes_length lookupCacheKey lookupCacheKey_cons_of_find_none_of_isSome
  lookupCacheKey_cons_self tagDRKey tagDRKey_rootKey)
open CryptoVerification.E2E (BHE2EDrvState BHE2ESmResp BHModelInst Bytes DrvInst DrvState
  DrvTagSyncInv1KeyReal KeyInd1KeyLazyState ModelDriverBase ModelDriverInstanceMeta
  SampledSessionKey WellFormed1KeyLazy bhBytesWord bhDecodePreKeyMsgE
  bhE2EDrvInstClean bhE2EDrvWon bhE2EGuard bhE2EInstIkACorr bhE2EMirror bhExpectedPreKeyMsg
  bhHdrOfPreKeyMsg bhIdKeyOf bhInitRegId bhIsBobAcceptSMResp bhIsBobRecvSMQuery bhKeySOf
  bhKiRefusedByInstMeta bhNoOpkRespPromoted bhPackSmResp bhTargetGameSpec bhUnpackSmResp configRefuseEarlyBobCorr
  drvMirror evalDist_sampleDRKey96_keySOf_eq_select_keyS evalDist_tagImpl1KeyReal_eagerRand_eq
  isInvariant_randLens1Key_tagImpl1KeyReal_false keySOf kioFullImpl kioKind
  lengths_of_mem_support_sampleDRKey96 paramsIdsWithSpqr pqxdhKeyIndTagImpl1KeyReal
  pqxdhKeyIndTagImpl1KeyReal_non_test_sync pqxdhKeyIndTagImpl1KeyReal_testSession_of_not_fresh
  prob_bind_congr_of_support randLens1Key resolveRandBase resolveRandRespEntry
  resolveRandSessionEntry runKeyIndInitPrin1Key runLazy1KeyPost sessionSchemeFixedSpk
  shortCiphertext signalPqxdh_pqxdhKeyIndImpl1KeyReal_eq simulateQ_kioFullImpl_kioKind
  simulateQ_kioFullImpl_liftM_run tagImpl1KeyReal_startDR_steps tagStepAcceptNoOPK1KeyReal
  tagStepAcceptOPK1KeyReal tagStepInitiate1KeyReal tagStepTestSession1KeyReal
  tagStepView1KeyReal wirePrekey)
open Computational.Proofs.LibsignalCli.MainHaltedKeyInd (BHE2EDrvStateTracked
  bhE2EStepLocalSmTracked)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (BHDrvPrefixKeyBitGen
  ModelDriverKeyBitGen SessionHaltTracker bhE2ELocalStartGenWithSessionTracked
  bhE2EStepLocalSmSessionTracked bhFinishStartSpkGen bhMkPrefixExact bhMkPrefixHyb bhMkPrefixLazy
  oracleImplRSessionTracked)
open Computational.Proofs.Hndl.CompCli.Defs (allTestedSessionsFreshHndl bhHndlDrvKiQueryOk
  pqxdhKeyIndImpl1KeyHndl)

namespace Computational.Proofs.Hndl.CompCli.HndlLazy1Key

/-! ## 1. HNDL session-tracked prefix drivers and experiments -/

/-- Post-run HNDL win observation on `(b', σ)` using `allTestedSessionsFreshHndl`. -/
@[expose] def bhHndlComposedPostObs {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (x : Bool × BHE2EDrvState S ℓ) : ProbComp Bool :=
  let (b', σ) := x
  if !allTestedSessionsFreshHndl P σ.st then do
    let coin ← ($ᵗ Bool : ProbComp Bool)
    return coin
  else
    return (if bhE2EDrvWon σ true then true else if bhE2EDrvWon σ false then false else b')

/-- Post-run HNDL win observation on `(b', (σ, tracks))`. -/
@[expose] def bhHndlComposedPostObsSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (x : Bool × (BHE2EDrvState S ℓ × List τ)) : ProbComp Bool :=
  bhHndlComposedPostObs P (x.1, x.2.1)

/-- HNDL session-tracked driver for a fixed `mkKeyBit` generator. -/
@[expose] def bhHndlE2EDrvImplGenWithSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mkKeyBit : ModelDriverKeyBitGen) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ × List τ) ProbComp) := fun q =>
  match q with
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σH ← get
    let σ := σH.1
    if !bhHndlDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← liftM ((ki kq).run σ.st)
      set (bhE2EMirror { σ with st := st' } kq kr, σH.2)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σH ← get
    let (idx?, σH') ← liftM (bhE2ELocalStartGenWithSessionTracked T.init ki C K mkKeyBit σH sid)
    set σH'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σH ← get
    let (sr, σH') ← liftM (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)
    set σH'
    return bhUnpackSmResp sq sr

/-- HNDL session-tracked driver for a prefix key/bit generator `mkP`. -/
@[expose] def bhHndlE2EDrvImplPrefixWithSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mkP : BHDrvPrefixKeyBitGen) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ × List τ) ProbComp) := fun q =>
  StateT.mk fun σH =>
    (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
      (mkP σH.1.insts.length) q).run σH

/-- Exact HNDL prefix experiment at slot `k` with challenge bit `b_k`. -/
@[expose] def bhHndlPrefixExactFullExpWithSessionTracked {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (b_k : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool :=
  (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT
      (bhMkPrefixExact k b_k)) B).run ({}, []) >>=
    bhHndlComposedPostObsSessionTracked P

/-- Lazy HNDL prefix experiment at slot `k` with challenge bit `b_k`. -/
@[expose] def bhHndlPrefixLazyFullExpWithSessionTracked {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (b_k : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool :=
  (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT
      (bhMkPrefixLazy k b_k)) B).run ({}, []) >>=
    bhHndlComposedPostObsSessionTracked P

/-- Prefix-hybrid HNDL experiment at boundary `k`. -/
@[expose] def bhHndlPrefixHybExpWithSessionTracked {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool :=
  (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT
      (bhMkPrefixHyb k)) B).run ({}, []) >>=
    bhHndlComposedPostObsSessionTracked P

/-! ## 2. Eager-to-lazy equivalence for `pqxdhKeyIndImpl1KeyHndl` at `secb = false` -/

private def pqxdhKeyIndImpl1KeyHndlE2E (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp) := fun q =>
  match q with
  | .revealDhSecrets => SignalPqxdh.pqxdhKeyIndImpl false S P .revealDhSecrets
  | q => CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal S P q

private def pqxdhKeyIndTagImpl1KeyHndl (eagerRand testReal : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyInd1KeyLazyState S) ProbComp) := fun q =>
  match q with
  | .revealDhSecrets =>
    StateT.mk fun lst =>
      pure (.dhSecretsResp
        (lst.base.principals.map fun x => x.2.secIKA0)
        (lst.base.spkBundles.map fun x => x.2.spkSk)
        (lst.base.opkEntries.map fun x => x.2.opkSk)
        (lst.base.sessions.map fun s => s.ekASk), lst)
  | q => pqxdhKeyIndTagImpl1KeyReal eagerRand testReal S P q

private theorem allTestedSessionsFreshHndl_resolveRandBase {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives)
    (randCache : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (st : SignalPqxdh.KeyIndState S) :
    allTestedSessionsFreshHndl P (resolveRandBase randCache st) =
      allTestedSessionsFreshHndl P st := by
  unfold allTestedSessionsFreshHndl resolveRandBase
  dsimp only
  rw [List.all_map, List.all_map]
  congr 1
  · congr 1
    funext s
    dsimp only [Function.comp_apply]
    unfold SignalPqxdh.isKeyIndInitStillFresh
    rw [List.all_map]
    rfl
  · congr 1
    funext r
    dsimp only [Function.comp_apply]
    unfold SignalPqxdh.isKeyIndRespStillFresh
    rw [List.any_map, List.all_map]
    rfl

private theorem isInvariant_randLens1Key_tagImpl1KeyHndl_false {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S)
    (f : SignalPqxdh.KeyIndResponse × KeyInd1KeyLazyState S → ProbComp Bool)
    (hf : (randLens1Key S).IsInvariant f) :
    (randLens1Key S).IsInvariant (fun (p : Unit × KeyInd1KeyLazyState S) =>
      (pqxdhKeyIndTagImpl1KeyHndl false false S P q).run p.2 >>= f) := by
  cases q with
  | revealDhSecrets =>
    have hstep := CacheLens.IsInvariant.map_state (randLens1Key S)
      (fun (_ : Unit) (lst : KeyInd1KeyLazyState S) =>
        (SignalPqxdh.KeyIndResponse.dhSecretsResp
          (lst.base.principals.map fun x => x.2.secIKA0)
          (lst.base.spkBundles.map fun x => x.2.spkSk)
          (lst.base.opkEntries.map fun x => x.2.opkSk)
          (lst.base.sessions.map fun s => s.ekASk), lst))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) f hf
    simpa [pqxdhKeyIndTagImpl1KeyHndl, StateT.run_mk, pure_bind] using hstep
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
  | testSession _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ | roQuery _ =>
    exact isInvariant_randLens1Key_tagImpl1KeyReal_false false P _ f hf

private theorem evalDist_tagImpl1KeyHndl_eagerRand_eq {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S)
    (lst : KeyInd1KeyLazyState S)
    (f : SignalPqxdh.KeyIndResponse × KeyInd1KeyLazyState S → ProbComp Bool)
    (hf : (randLens1Key S).IsInvariant f) :
    𝒟[(pqxdhKeyIndTagImpl1KeyHndl true false S P q).run lst >>= f] =
      𝒟[(pqxdhKeyIndTagImpl1KeyHndl false false S P q).run lst >>= f] := by
  cases q with
  | revealDhSecrets => rfl
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
  | testSession _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ | roQuery _ =>
    exact evalDist_tagImpl1KeyReal_eagerRand_eq false P _ lst f hf

private theorem evalDist_simulateQ_tagImpl1KeyHndl_eagerRand_eq {S : SignalPqxdh.Setup} {α : Type}
    (P : SignalPqxdh.Primitives)
    (oa : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) α)
    {obs : α × KeyInd1KeyLazyState S → ProbComp Bool}
    (hObs : (randLens1Key S).IsInvariant obs)
    (lst : KeyInd1KeyLazyState S) :
    𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndTagImpl1KeyHndl true false S P)) oa).run lst >>= obs] =
      𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndTagImpl1KeyHndl false false S P)) oa).run lst >>=
        obs] :=
  CacheLens.evalDist_simulateQ_eq_of_isInvariant (randLens1Key S)
    (pqxdhKeyIndTagImpl1KeyHndl true false S P)
    (pqxdhKeyIndTagImpl1KeyHndl false false S P)
    (isInvariant_randLens1Key_tagImpl1KeyHndl_false P)
    (evalDist_tagImpl1KeyHndl_eagerRand_eq P)
    oa hObs lst lst (CacheLens.Equiv.refl (randLens1Key S) lst)

private theorem find_sid_map_resolveRandSessionEntry_h {S : SignalPqxdh.Setup}
    (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (sessions : List (SignalPqxdh.KeyIndInitiatorEntry S)) (sid : SignalPqxdh.SessionId S) :
    (sessions.map (resolveRandSessionEntry rc)).find? (fun e => e.sid == sid) =
      (sessions.find? (fun e => e.sid == sid)).map (resolveRandSessionEntry rc) := by
  induction sessions with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.find?_cons]
    have hSid : (resolveRandSessionEntry rc s).sid = s.sid := rfl
    rw [hSid]; cases (s.sid == sid) <;> [exact ih; rfl]

private theorem find_sid_map_resolveRandRespEntry_h {S : SignalPqxdh.Setup}
    (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (respSessions : List (SignalPqxdh.KeyIndRespEntry S)) (sid : SignalPqxdh.SessionId S) :
    (respSessions.map (resolveRandRespEntry rc)).find? (fun r => r.sid == sid) =
      (respSessions.find? (fun r => r.sid == sid)).map (resolveRandRespEntry rc) := by
  induction respSessions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hSid : (resolveRandRespEntry rc r).sid = r.sid := rfl
    rw [hSid]; cases (r.sid == sid) <;> [exact ih; rfl]

private theorem find_partner_map_resolveRandSessionEntry_h {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (sessions : List (SignalPqxdh.KeyIndInitiatorEntry S)) (r : SignalPqxdh.KeyIndRespEntry S) :
    (sessions.map (resolveRandSessionEntry rc)).find? (fun s => SignalPqxdh.keyIndPartner P s r) =
      (sessions.find? (fun s => SignalPqxdh.keyIndPartner P s r)).map
        (resolveRandSessionEntry rc) := by
  induction sessions with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.find?_cons]
    have hP : SignalPqxdh.keyIndPartner P (resolveRandSessionEntry rc s) r =
        SignalPqxdh.keyIndPartner P s r := rfl
    rw [hP]; cases SignalPqxdh.keyIndPartner P s r <;> [exact ih; rfl]

private theorem find_partner_map_resolveRandRespEntry_h {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (respSessions : List (SignalPqxdh.KeyIndRespEntry S)) (s : SignalPqxdh.KeyIndInitiatorEntry S) :
    (respSessions.map (resolveRandRespEntry rc)).find? (fun r => SignalPqxdh.keyIndPartner P s r) =
      (respSessions.find? (fun r => SignalPqxdh.keyIndPartner P s r)).map
        (resolveRandRespEntry rc) := by
  induction respSessions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hP : SignalPqxdh.keyIndPartner P s (resolveRandRespEntry rc r) =
        SignalPqxdh.keyIndPartner P s r := rfl
    rw [hP]; cases SignalPqxdh.keyIndPartner P s r <;> [exact ih; rfl]

private theorem isTestable_resolveRandBase_h {S : SignalPqxdh.Setup}
    (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (st : SignalPqxdh.KeyIndState S) (sid : SignalPqxdh.SessionId S) :
    SignalPqxdh.isKeyIndSessionTestable (resolveRandBase rc st) sid =
      SignalPqxdh.isKeyIndSessionTestable st sid := by
  unfold SignalPqxdh.isKeyIndSessionTestable resolveRandBase
  dsimp only
  rw [find_sid_map_resolveRandSessionEntry_h, find_sid_map_resolveRandRespEntry_h]
  cases st.sessions.find? (fun e => e.sid == sid) with
  | some _ => rfl
  | none => cases st.respSessions.find? (fun r => r.sid == sid) <;> rfl

private theorem map_resolveRandSessionEntry_cons_h {S : SignalPqxdh.Setup}
    (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (pid : SignalPqxdh.Bytes) (dk : SignalPqxdh.DRKey)
    (sessions : List (SignalPqxdh.KeyIndInitiatorEntry S))
    (hRand : ∀ s ∈ sessions, (rc.find? (fun (x, _) => x == s.drKeyRand.rootKey)).isSome = true)
    (hNone : rc.find? (fun (x, _) => x == pid) = none) :
    sessions.map (resolveRandSessionEntry ((pid, dk) :: rc)) =
      sessions.map (resolveRandSessionEntry rc) :=
  List.map_congr_left fun s hs => by
    have h1 := (lookupCacheKey_cons_of_find_none_of_isSome rc s.drKeyRand.rootKey pid dk
      (hRand s hs) hNone).1
    simp [resolveRandSessionEntry, h1]

private theorem map_resolveRandRespEntry_cons_h {S : SignalPqxdh.Setup}
    (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (pid : SignalPqxdh.Bytes) (dk : SignalPqxdh.DRKey)
    (respSessions : List (SignalPqxdh.KeyIndRespEntry S))
    (hRand : ∀ r ∈ respSessions, (rc.find? (fun (x, _) => x == r.drKeyRand.rootKey)).isSome = true)
    (hNone : rc.find? (fun (x, _) => x == pid) = none) :
    respSessions.map (resolveRandRespEntry ((pid, dk) :: rc)) =
      respSessions.map (resolveRandRespEntry rc) :=
  List.map_congr_left fun r hr => by
    have h1 := (lookupCacheKey_cons_of_find_none_of_isSome rc r.drKeyRand.rootKey pid dk
      (hRand r hr) hNone).1
    simp [resolveRandRespEntry, h1]

private theorem wellFormed1KeyLazy_of_map_sessions_h {S : SignalPqxdh.Setup}
    (lst : KeyInd1KeyLazyState S)
    (f : SignalPqxdh.KeyIndInitiatorEntry S → SignalPqxdh.KeyIndInitiatorEntry S)
    (hRand : ∀ s, (f s).drKeyRand = s.drKeyRand) (hWF : WellFormed1KeyLazy false lst) :
    WellFormed1KeyLazy false { lst with base := { lst.base with sessions := lst.base.sessions.map f } } :=
  ⟨hWF.secb_eq,
   fun s hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; rw [hRand]; exact hWF.sess_rand s0 hs0,
   hWF.resp_rand,
   fun p hp => by simpa [List.length_map] using hWF.rand_len p hp⟩

private theorem wellFormed1KeyLazy_of_map_respSessions_h {S : SignalPqxdh.Setup}
    (lst : KeyInd1KeyLazyState S)
    (f : SignalPqxdh.KeyIndRespEntry S → SignalPqxdh.KeyIndRespEntry S)
    (hRand : ∀ r, (f r).drKeyRand = r.drKeyRand) (hWF : WellFormed1KeyLazy false lst) :
    WellFormed1KeyLazy false { lst with base := { lst.base with respSessions := lst.base.respSessions.map f } } :=
  ⟨hWF.secb_eq, hWF.sess_rand,
   fun r hr => by rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩; rw [hRand]; exact hWF.resp_rand r0 hr0,
   fun p hp => by simpa [List.length_map] using hWF.rand_len p hp⟩

private theorem evalDist_run_bind_eq_of_run_eq_pure_h {σ τ α : Type}
    {m : StateT σ ProbComp α} {resp : α}
    (hm : ∀ s, m.run s = pure (resp, s))
    (s1 : σ) (s2 : τ)
    (k1 : α × σ → ProbComp Bool) (k2 : α × τ → ProbComp Bool)
    (hk : 𝒟[k1 (resp, s1)] = 𝒟[k2 (resp, s2)]) :
    𝒟[m.run s1 >>= k1] = 𝒟[k2 (resp, s2)] := by
  rw [hm s1, pure_bind]; exact hk

private abbrev RelEagerTag1KeyHndl {S : SignalPqxdh.Setup}
    (st : SignalPqxdh.KeyIndState S) (lst : KeyInd1KeyLazyState S) : Prop :=
  st = resolveRandBase lst.randCache lst.base ∧ WellFormed1KeyLazy false lst

private theorem evalDist_step_relEagerTag1KeyHndl_of_simple {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S)
    (lst : KeyInd1KeyLazyState S) (hWF : WellFormed1KeyLazy false lst)
    (k1 : SignalPqxdh.KeyIndResponse × SignalPqxdh.KeyIndState S → ProbComp Bool)
    (k2 : SignalPqxdh.KeyIndResponse × KeyInd1KeyLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag1KeyHndl s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')])
    (hComm : (pqxdhKeyIndImpl1KeyHndlE2E S P q).run (resolveRandBase lst.randCache lst.base) =
        Prod.map id (resolveRandBase lst.randCache) <$> (pqxdhKeyIndImpl1KeyHndlE2E S P q).run lst.base)
    (hPres : ∀ y ∈ support ((pqxdhKeyIndImpl1KeyHndlE2E S P q).run lst.base),
        y.2.secb = lst.base.secb ∧ y.2.sessions = lst.base.sessions ∧ y.2.respSessions = lst.base.respSessions)
    (hTag : (pqxdhKeyIndTagImpl1KeyHndl true false S P q).run lst =
        ((pqxdhKeyIndImpl1KeyHndlE2E S P q).run lst.base >>= fun z =>
          pure (z.1, { lst with base := z.2 }))) :
    𝒟[(pqxdhKeyIndImpl1KeyHndlE2E S P q).run (resolveRandBase lst.randCache lst.base) >>= k1] =
      𝒟[(pqxdhKeyIndTagImpl1KeyHndl true false S P q).run lst >>= k2] := by
  rw [hComm, hTag, bind_map_left, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
  obtain ⟨hSecb, hSess, hResp⟩ := hPres z hz
  simp only [pure_bind]
  exact hk z.1 _ { lst with base := z.2 }
    ⟨rfl, by rw [hSecb]; exact hWF.secb_eq, by rw [hSess]; exact hWF.sess_rand,
     by rw [hResp]; exact hWF.resp_rand, by rw [hSess, hResp]; exact hWF.rand_len⟩

private theorem evalDist_step_relEagerTag1KeyHndl_initiate {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S)
    (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput)
    (lst : KeyInd1KeyLazyState S) (hWF : WellFormed1KeyLazy false lst)
    (k1 : SignalPqxdh.KeyIndResponse × SignalPqxdh.KeyIndState S → ProbComp Bool)
    (k2 : SignalPqxdh.KeyIndResponse × KeyInd1KeyLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag1KeyHndl s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[(SignalPqxdh.runKeyIndInitiate false S P sid u bundle).run
        (resolveRandBase lst.randCache lst.base) >>= k1] =
      𝒟[(tagStepInitiate1KeyReal S P sid u bundle lst.base >>= fun (post, base') =>
        runLazy1KeyPost true S post { lst with base := base' }) >>= k2] := by
  dsimp only [SignalPqxdh.runKeyIndInitiate, tagStepInitiate1KeyReal]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
  have hAny : ((resolveRandBase lst.randCache lst.base).sessions.any fun e => e.sid == sid) =
      lst.base.sessions.any fun e => e.sid == sid := by
    unfold resolveRandBase; dsimp only; rw [List.any_map]; rfl
  have hPrin : (resolveRandBase lst.randCache lst.base).principals = lst.base.principals := rfl
  have hSpk : (resolveRandBase lst.randCache lst.base).spkBundles = lst.base.spkBundles := rfl
  have hOpk : (resolveRandBase lst.randCache lst.base).opkEntries = lst.base.opkEntries := rfl
  have hAdv : (resolveRandBase lst.randCache lst.base).advKeys = lst.base.advKeys := rfl
  have hRo : (resolveRandBase lst.randCache lst.base).roCache = lst.base.roCache := rfl
  rw [hAny]
  cases lst.base.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte, hPrin]
    cases lst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
    | some up =>
      rcases up with ⟨_, uEntry⟩
      dsimp only
      rw [hSpk, hOpk, hAdv]
      cases !SignalPqxdh.koskBundleOk P lst.base.principals lst.base.spkBundles
          lst.base.opkEntries lst.base.advKeys bundle
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, bind_assoc, pure_bind]
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ekASk _ => ?_
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun kemCoins _ => ?_
        cases !(P.sigVerify (SignalPqxdh.resolveSigPk P lst.base.principals bundle.ikB)
              (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (SignalPqxdh.resolveSigPk P lst.base.principals bundle.ikB)
              (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases P.kemEncaps bundle.pqspkB kemCoins with
          | none =>
            simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]
            exact hk .noneResp _ lst ⟨rfl, hWF⟩
          | some pair =>
            rcases pair with ⟨ss, kemCt⟩
            dsimp only [SignalPqxdh.keyIndPartnerRandKey?]
            rw [hRo]
            have hRoFalse : ∀ secrets, SignalPqxdh.evalHkdfOrRo false P lst.base.roCache secrets =
                pure (P.hkdfDerive96 secrets, lst.base.roCache) := fun _ => rfl
            rw [hRoFalse]
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind]
            have hRespMap : (resolveRandBase lst.randCache lst.base).respSessions =
                lst.base.respSessions.map (resolveRandRespEntry lst.randCache) := rfl
            rw [hRespMap, find_partner_map_resolveRandRespEntry_h]
            set s0 : SignalPqxdh.KeyIndInitiatorEntry S := {
              sid := sid,
              honestPeer := SignalPqxdh.isHonestUncorruptedPeer P lst.base.principals bundle.ikB,
              peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
              peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
              spkHonest := (SignalPqxdh.checkBundleProvenance P lst.base.principals
                lst.base.spkBundles lst.base.opkEntries bundle).1,
              opkHonest := (SignalPqxdh.checkBundleProvenance P lst.base.principals
                lst.base.spkBundles lst.base.opkEntries bundle).2.1,
              pqspkHonest := (SignalPqxdh.checkBundleProvenance P lst.base.principals
                lst.base.spkBundles lst.base.opkEntries bundle).2.2,
              ekASk := ekASk,
              fresh := (SignalPqxdh.isHonestUncorruptedPeer P lst.base.principals bundle.ikB).isSome,
              drKeyReal := P.hkdfDerive96 (SignalPqxdh.buildSecrets
                (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 ekASk bundle.ikB)
                (P.x25519 ekASk bundle.spkB)
                (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss),
              drKeyRand := P.hkdfDerive96 (SignalPqxdh.buildSecrets
                (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 ekASk bundle.ikB)
                (P.x25519 ekASk bundle.spkB)
                (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss),
              hdr := { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk,
                       spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
                       pqspkId := bundle.pqspkId, kemCt := kemCt },
              tested := false }
            cases hPart : lst.base.respSessions.find? (fun r => SignalPqxdh.keyIndPartner P s0 r) with
            | some r =>
              have hrMem : r ∈ lst.base.respSessions := List.mem_of_find?_eq_some hPart
              simp only [Option.map_some, StateT.run_bind, StateT.run_set, pure_bind, runLazy1KeyPost]
              refine evalDist_run_bind_eq_of_run_eq_pure_h
                (fun _ => by cases SignalPqxdh.findHonestPrincipal P lst.base.principals bundle.ikB <;> rfl)
                _ _ k1 k2 ?_
              refine hk _ _ _ ⟨rfl, hWF.secb_eq, ?_, hWF.resp_rand, ?_⟩
              · intro s hs
                rcases List.mem_cons.mp hs with rfl | hs
                · exact hWF.resp_rand r hrMem
                · exact hWF.sess_rand s hs
              · intro p hp
                simp only [List.length_cons]
                have hlt := hWF.rand_len p hp; omega
            | none =>
              have hFindPid : lst.randCache.find? (fun (x, _) => x == freshPidBytes lst.base) = none :=
                find_none_of_length_lt lst.randCache (freshPidBytes lst.base)
                  (lst.base.sessions.length + lst.base.respSessions.length)
                  hWF.rand_len (freshPidBytes_length lst.base)
              simp only [Option.map_none, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                StateT.run_set, runLazy1KeyPost, ↓reduceIte, randLens1Key, CacheLens.eval,
                bind_assoc, pure_bind]
              rw [evalCache_eq_sample_of_find_none lst.randCache (freshPidBytes lst.base) hFindPid]
              simp only [bind_assoc, pure_bind]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dk _ => ?_
              refine evalDist_run_bind_eq_of_run_eq_pure_h
                (fun _ => by cases SignalPqxdh.findHonestPrincipal P lst.base.principals bundle.ikB <;> rfl)
                _ _ k1 k2 ?_
              refine hk _ _ _ ⟨?_, hWF.secb_eq, ?_, ?_, ?_⟩
              · unfold resolveRandBase; dsimp only [List.map]
                rw [map_resolveRandSessionEntry_cons_h lst.randCache (freshPidBytes lst.base) dk
                      lst.base.sessions hWF.sess_rand hFindPid,
                    map_resolveRandRespEntry_cons_h lst.randCache (freshPidBytes lst.base) dk
                      lst.base.respSessions hWF.resp_rand hFindPid]
                dsimp only [resolveRandSessionEntry]
                simp only [tagDRKey_rootKey, lookupCacheKey_cons_self]
              · intro s hs
                rcases List.mem_cons.mp hs with rfl | hs
                · simp [tagDRKey_rootKey]
                · exact find_cons_isSome_of_isSome _ _ _ _ (hWF.sess_rand s hs)
              · intro r hr
                exact find_cons_isSome_of_isSome _ _ _ _ (hWF.resp_rand r hr)
              · intro p hp
                simp only [List.mem_cons, List.length_cons] at hp ⊢
                rcases hp with rfl | hp
                · dsimp only; rw [freshPidBytes_length]; omega
                · have hlt := hWF.rand_len p hp; omega
        · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
          exact hk .noneResp _ lst ⟨rfl, hWF⟩
      · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
        exact hk .noneResp _ lst ⟨rfl, hWF⟩
  · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
    exact hk .noneResp _ lst ⟨rfl, hWF⟩

set_option maxHeartbeats 400000 in
private theorem evalDist_step_relEagerTag1KeyHndl {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S)
    (st : SignalPqxdh.KeyIndState S) (lst : KeyInd1KeyLazyState S)
    (hRel : RelEagerTag1KeyHndl st lst)
    (k1 : SignalPqxdh.KeyIndResponse × SignalPqxdh.KeyIndState S → ProbComp Bool)
    (k2 : SignalPqxdh.KeyIndResponse × KeyInd1KeyLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag1KeyHndl s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[(pqxdhKeyIndImpl1KeyHndlE2E S P q).run st >>= k1] =
      𝒟[(pqxdhKeyIndTagImpl1KeyHndl true false S P q).run lst >>= k2] := by
  rcases hRel with ⟨rfl, hWF⟩
  cases q with
  | initPrin u =>
    refine evalDist_step_relEagerTag1KeyHndl_of_simple P (.initPrin u) lst hWF k1 k2 hk ?_ ?_ ?_
    · unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        runKeyIndInitPrin1Key resolveRandBase
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp [StateT.run_pure, StateT.run_set, Prod.map, map_eq_bind_pure_comp, bind_assoc]
    · intro y hy
      unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        runKeyIndInitPrin1Key at hy
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
      split_ifs at hy
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop,
          support_pure, Set.mem_singleton_iff] at hy
        rcases hy with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · simp [pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
        runLazy1KeyPost, pqxdhKeyIndImpl1KeyHndlE2E, StateT.run_mk]
  | corruptIK u =>
    refine evalDist_step_relEagerTag1KeyHndl_of_simple P (.corruptIK u) lst hWF k1 k2 hk ?_ ?_ ?_
    · unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl resolveRandBase
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases lst.base.principals.find? (fun (idx, _) => idx == u.val) <;>
        simp [StateT.run_pure, StateT.run_set, Prod.map]
    · intro y hy
      unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl at hy
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
      cases h : lst.base.principals.find? (fun (idx, _) => idx == u.val) <;>
        simp only [h, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hy <;>
        (subst hy; exact ⟨rfl, rfl, rfl⟩)
    · simp [pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
        runLazy1KeyPost, pqxdhKeyIndImpl1KeyHndlE2E, StateT.run_mk]
  | genSPK u j =>
    refine evalDist_step_relEagerTag1KeyHndl_of_simple P (.genSPK u j) lst hWF k1 k2 hk ?_ ?_ ?_
    · unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl resolveRandBase
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp [StateT.run_pure, Prod.map]
      · cases lst.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp [StateT.run_pure, Prod.map]
        | some _ =>
          simp [StateT.run_bind, StateT.run_set, StateT.run_pure, Prod.map,
            map_eq_bind_pure_comp, bind_assoc]
    · intro y hy
      unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl at hy
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
      split_ifs at hy
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
      · cases h : lst.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          simp only [h, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
        | some _ =>
          simp only [h, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop,
            support_pure, Set.mem_singleton_iff] at hy
          rcases hy with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · simp [pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
        runLazy1KeyPost, pqxdhKeyIndImpl1KeyHndlE2E, StateT.run_mk]
  | genOPK u j o =>
    refine evalDist_step_relEagerTag1KeyHndl_of_simple P (.genOPK u j o) lst hWF k1 k2 hk ?_ ?_ ?_
    · unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl resolveRandBase
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp [StateT.run_pure, Prod.map]
      · simp [StateT.run_bind, StateT.run_set, StateT.run_pure, Prod.map,
          map_eq_bind_pure_comp, bind_assoc]
    · intro y hy
      unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl at hy
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
      split_ifs at hy
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop,
          support_pure, Set.mem_singleton_iff] at hy
        rcases hy with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · simp [pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
        runLazy1KeyPost, pqxdhKeyIndImpl1KeyHndlE2E, StateT.run_mk]
  | revealSpkSk u j =>
    refine evalDist_step_relEagerTag1KeyHndl_of_simple P (.revealSpkSk u j) lst hWF k1 k2 hk ?_ ?_ ?_
    · unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl resolveRandBase
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases lst.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;>
        simp [StateT.run_pure, StateT.run_set, Prod.map]
    · intro y hy
      unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl at hy
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
      cases h : lst.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;>
        simp only [h, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hy <;>
        (subst hy; exact ⟨rfl, rfl, rfl⟩)
    · simp [pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
        runLazy1KeyPost, pqxdhKeyIndImpl1KeyHndlE2E, StateT.run_mk]
  | registerKey sk =>
    refine evalDist_step_relEagerTag1KeyHndl_of_simple P (.registerKey sk) lst hWF k1 k2 hk ?_ ?_ ?_
    · unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl resolveRandBase
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases SignalPqxdh.registerAdvKey P lst.base.advKeys sk <;>
        simp [StateT.run_pure, StateT.run_set, Prod.map]
    · intro y hy
      unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.pqxdhKeyIndImpl at hy
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
      cases h : SignalPqxdh.registerAdvKey P lst.base.advKeys sk <;>
        simp only [h, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hy <;>
        (subst hy; exact ⟨rfl, rfl, rfl⟩)
    · simp [pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
        runLazy1KeyPost, pqxdhKeyIndImpl1KeyHndlE2E, StateT.run_mk]
  | roQuery sec =>
    refine evalDist_step_relEagerTag1KeyHndl_of_simple P (.roQuery sec) lst hWF k1 k2 hk ?_ ?_ ?_
    · unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.evalHkdfOrRo resolveRandBase
      simp [StateT.run_pure, Prod.map]
    · intro y hy
      unfold pqxdhKeyIndImpl1KeyHndlE2E CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal
        SignalPqxdh.evalHkdfOrRo at hy
      simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, pure_bind] at hy
      subst hy; exact ⟨rfl, rfl, rfl⟩
    · simp [pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
        runLazy1KeyPost, pqxdhKeyIndImpl1KeyHndlE2E, StateT.run_mk]
  | revealDhSecrets =>
    have hEk : (lst.base.sessions.map (resolveRandSessionEntry lst.randCache)).map (fun s => s.ekASk) =
        lst.base.sessions.map (fun s => s.ekASk) := by
      rw [List.map_map]; rfl
    refine evalDist_step_relEagerTag1KeyHndl_of_simple P .revealDhSecrets lst hWF k1 k2 hk ?_ ?_ ?_
    · unfold pqxdhKeyIndImpl1KeyHndlE2E SignalPqxdh.pqxdhKeyIndImpl resolveRandBase
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true, ↓reduceIte,
        StateT.run_pure, map_pure, Prod.map_apply, id_eq, hEk]
    · intro y hy
      unfold pqxdhKeyIndImpl1KeyHndlE2E SignalPqxdh.pqxdhKeyIndImpl at hy
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true, ↓reduceIte,
        StateT.run_pure] at hy
      subst hy; exact ⟨rfl, rfl, rfl⟩
    · unfold pqxdhKeyIndTagImpl1KeyHndl pqxdhKeyIndImpl1KeyHndlE2E SignalPqxdh.pqxdhKeyIndImpl
      simp only [StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true,
        ↓reduceIte, StateT.run_pure]
  | revealSessionKey sid =>
    dsimp only [pqxdhKeyIndImpl1KeyHndlE2E, CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal,
      pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
      SignalPqxdh.pqxdhKeyIndImpl, StateT.run_mk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
    have hFindS := find_sid_map_resolveRandSessionEntry_h lst.randCache lst.base.sessions sid
    have hFindR := find_sid_map_resolveRandRespEntry_h lst.randCache lst.base.respSessions sid
    dsimp only [resolveRandBase]
    rw [hFindS, hFindR]
    cases lst.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      dsimp only [Option.map, resolveRandSessionEntry]
      cases e.tested
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
          pure_bind, runLazy1KeyPost]
        refine hk (.drKeyResp e.drKeyReal) _ _ ⟨?_, ?_⟩
        · unfold resolveRandBase; dsimp only
          congr 1
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun s _ => by
            dsimp only [Function.comp_apply, resolveRandSessionEntry]
            by_cases hEq : (s.sid == sid) = true <;> simp [hEq]
        · exact wellFormed1KeyLazy_of_map_sessions_h lst
            (fun s => if s.sid == sid then { s with revealed := true } else s)
            (fun s => by by_cases hEq : (s.sid == sid) = true <;> simp [hEq]) hWF
      · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
        exact hk .noneResp _ lst ⟨rfl, hWF⟩
    | none =>
      dsimp only [Option.map]
      cases lst.base.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]
        exact hk .noneResp _ lst ⟨rfl, hWF⟩
      | some r =>
        dsimp only [Option.map, resolveRandRespEntry]
        cases r.tested
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
            pure_bind, runLazy1KeyPost]
          refine hk (.drKeyResp r.drKeyReal) _ _ ⟨?_, ?_⟩
          · unfold resolveRandBase; dsimp only
            congr 1
            rw [List.map_map, List.map_map]
            exact List.map_congr_left fun x _ => by
              dsimp only [Function.comp_apply, resolveRandRespEntry]
              by_cases hEq : (x.sid == sid) = true <;> simp [hEq]
          · exact wellFormed1KeyLazy_of_map_respSessions_h lst
              (fun x => if x.sid == sid then { x with revealed := true } else x)
              (fun x => by by_cases hEq : (x.sid == sid) = true <;> simp [hEq]) hWF
        · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
          exact hk .noneResp _ lst ⟨rfl, hWF⟩
  | testSession sid =>
    dsimp only [pqxdhKeyIndImpl1KeyHndlE2E, CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal,
      pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
      tagStepTestSession1KeyReal, SignalPqxdh.pqxdhKeyIndImpl, StateT.run_mk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
    have hFresh := isTestable_resolveRandBase_h lst.randCache lst.base sid
    have hSecb : (resolveRandBase lst.randCache lst.base).secb = false := hWF.secb_eq
    have hFindS := find_sid_map_resolveRandSessionEntry_h lst.randCache lst.base.sessions sid
    have hFindR := find_sid_map_resolveRandRespEntry_h lst.randCache lst.base.respSessions sid
    rw [hFresh]
    cases !SignalPqxdh.isKeyIndSessionTestable lst.base sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (resolveRandBase lst.randCache lst.base).sessions =
            lst.base.sessions.map (resolveRandSessionEntry lst.randCache) from rfl, hFindS]
      cases hS : lst.base.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        have hMem : e ∈ lst.base.sessions := List.mem_of_find?_eq_some hS
        let fS : SignalPqxdh.KeyIndInitiatorEntry S → SignalPqxdh.KeyIndInitiatorEntry S :=
          fun s => if s.sid == sid then { s with tested := true } else s
        have hWF' := wellFormed1KeyLazy_of_map_sessions_h lst fS
          (fun s => by dsimp only [fS]; by_cases hEq : (s.sid == sid) = true <;> simp [hEq]) hWF
        have hStateEq :
            { resolveRandBase lst.randCache lst.base with
              sessions := (resolveRandBase lst.randCache lst.base).sessions.map fS } =
            resolveRandBase lst.randCache { lst.base with sessions := lst.base.sessions.map fS } := by
          unfold resolveRandBase; dsimp only; congr 1
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun s _ => by
            dsimp only [Function.comp_apply, fS, resolveRandSessionEntry]
            by_cases hEq : (s.sid == sid) = true <;> simp [hEq]
        simp only [Option.map_some, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          hSecb, Bool.false_eq_true, ↓reduceIte, runLazy1KeyPost, randLens1Key, CacheLens.eval,
          bind_assoc]
        rw [evalCache_eq_pure_lookupCacheKey_of_isSome _ e.drKeyRand.rootKey (hWF.sess_rand e hMem)]
        simp only [pure_bind]
        exact hk (.drKeyResp (lookupCacheKey lst.randCache e.drKeyRand.rootKey)) _ _
          ⟨by rw [← hSecb]; exact hStateEq, hWF'⟩
      | none =>
        dsimp only [Option.map]
        rw [show (resolveRandBase lst.randCache lst.base).respSessions =
              lst.base.respSessions.map (resolveRandRespEntry lst.randCache) from rfl, hFindR]
        cases hR : lst.base.respSessions.find? (fun r => r.sid == sid) with
        | none =>
          simp only [Option.map_none, StateT.run_pure, pure_bind, runLazy1KeyPost]
          exact hk .noneResp _ lst ⟨rfl, hWF⟩
        | some r =>
          have hMem : r ∈ lst.base.respSessions := List.mem_of_find?_eq_some hR
          let fR : SignalPqxdh.KeyIndRespEntry S → SignalPqxdh.KeyIndRespEntry S :=
            fun x => if x.sid == sid then { x with tested := true } else x
          have hWF' := wellFormed1KeyLazy_of_map_respSessions_h lst fR
            (fun x => by dsimp only [fR]; by_cases hEq : (x.sid == sid) = true <;> simp [hEq]) hWF
          have hStateEq :
              { resolveRandBase lst.randCache lst.base with
                respSessions := (resolveRandBase lst.randCache lst.base).respSessions.map fR } =
              resolveRandBase lst.randCache { lst.base with respSessions := lst.base.respSessions.map fR } := by
            unfold resolveRandBase; dsimp only; congr 1
            rw [List.map_map, List.map_map]
            exact List.map_congr_left fun x _ => by
              dsimp only [Function.comp_apply, fR, resolveRandRespEntry]
              by_cases hEq : (x.sid == sid) = true <;> simp [hEq]
          simp only [Option.map_some, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            hSecb, Bool.false_eq_true, ↓reduceIte, runLazy1KeyPost, randLens1Key, CacheLens.eval,
            bind_assoc]
          rw [evalCache_eq_pure_lookupCacheKey_of_isSome _ r.drKeyRand.rootKey (hWF.resp_rand r hMem)]
          simp only [pure_bind]
          exact hk (.drKeyResp (lookupCacheKey lst.randCache r.drKeyRand.rootKey)) _ _
            ⟨by rw [← hSecb]; exact hStateEq, hWF'⟩
    · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
      exact hk .noneResp _ lst ⟨rfl, hWF⟩
  | initiateOPK u i bundle =>
    dsimp only [pqxdhKeyIndImpl1KeyHndlE2E, CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal,
      pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
      SignalPqxdh.pqxdhKeyIndImpl, StateT.run_mk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact evalDist_step_relEagerTag1KeyHndl_initiate P (.sendOPK u i) u bundle lst hWF k1 k2 hk
    · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
      exact hk .noneResp _ lst ⟨rfl, hWF⟩
  | initiateNoOPK u i bundle =>
    dsimp only [pqxdhKeyIndImpl1KeyHndlE2E, CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal,
      pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
      SignalPqxdh.pqxdhKeyIndImpl, StateT.run_mk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact evalDist_step_relEagerTag1KeyHndl_initiate P (.sendNoOPK u i) u bundle lst hWF k1 k2 hk
    · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
      exact hk .noneResp _ lst ⟨rfl, hWF⟩
  | acceptOPK k j o hdr =>
    dsimp only [pqxdhKeyIndImpl1KeyHndlE2E, CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal,
      pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
      SignalPqxdh.pqxdhKeyIndImpl, tagStepAcceptOPK1KeyReal, StateT.run_mk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
    have hUsed : (resolveRandBase lst.randCache lst.base).usedRecvOPK = lst.base.usedRecvOPK := rfl
    have hPrin : (resolveRandBase lst.randCache lst.base).principals = lst.base.principals := rfl
    have hAdv : (resolveRandBase lst.randCache lst.base).advKeys = lst.base.advKeys := rfl
    have hSpk : (resolveRandBase lst.randCache lst.base).spkBundles = lst.base.spkBundles := rfl
    have hOpk : (resolveRandBase lst.randCache lst.base).opkEntries = lst.base.opkEntries := rfl
    have hKyb : (resolveRandBase lst.randCache lst.base).seenKyberBaseKeys = lst.base.seenKyberBaseKeys := rfl
    have hRo : (resolveRandBase lst.randCache lst.base).roCache = lst.base.roCache := rfl
    cases !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
            hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [Bool.false_eq_true, ↓reduceIte, hUsed]
      cases lst.base.usedRecvOPK.contains (k.val, j.val, o.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, hPrin, hAdv]
        cases !SignalPqxdh.koskSenderOk P lst.base.principals lst.base.advKeys hdr.ikAPk
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases lst.base.principals.find? (fun (idx, _) => idx == k.val) with
          | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
          | some kp =>
            rcases kp with ⟨_, kEntry⟩; dsimp only; rw [hSpk]
            cases lst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
            | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
            | some bp =>
              rcases bp with ⟨_, bEntry⟩; dsimp only; rw [hOpk]
              cases lst.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
              | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
              | some op =>
                rcases op with ⟨_, oEntry⟩; dsimp only
                cases oEntry.consumed
                · simp only [Bool.false_eq_true, ↓reduceIte, hKyb]
                  let ckyb := SignalPqxdh.checkAndMarkKyberBaseKeySeen lst.base.seenKyberBaseKeys
                    k.val hdr.pqspkId hdr.spkId hdr.ekAPk
                  let accInp : SignalPqxdh.AcceptKeysInput := {
                    ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
                    spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                    opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk,
                    pqspkBPk := bEntry.pqspkPk, trustedPeer := true,
                    replayOk := ckyb.1, hdr := hdr }
                  cases SignalPqxdh.Model.acceptKeys P accInp with
                  | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
                  | some _ =>
                    dsimp only
                    cases P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                    | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
                    | some ss =>
                      dsimp only [SignalPqxdh.recordKeyIndResp]
                      rw [hRo]
                      have hRoFalse : ∀ secrets, SignalPqxdh.evalHkdfOrRo false P lst.base.roCache secrets =
                          pure (P.hkdfDerive96 secrets, lst.base.roCache) := fun _ => rfl
                      rw [hRoFalse]
                      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                        StateT.run_get, pure_bind, bind_assoc]
                      have hSessMap : (resolveRandBase lst.randCache lst.base).sessions =
                          lst.base.sessions.map (resolveRandSessionEntry lst.randCache) := rfl
                      rw [hSessMap, find_partner_map_resolveRandSessionEntry_h]
                      set r0 : SignalPqxdh.KeyIndRespEntry S := {
                        sid := .recvOPK k j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
                        opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
                        senderHonest := (SignalPqxdh.findHonestPrincipal P lst.base.principals hdr.ikAPk).isSome,
                        drKeyReal := P.hkdfDerive96 (SignalPqxdh.buildSecrets
                          (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk)
                          (P.x25519 bEntry.spkSk hdr.ekAPk) (some (P.x25519 oEntry.opkSk hdr.ekAPk)) ss),
                        drKeyRand := P.hkdfDerive96 (SignalPqxdh.buildSecrets
                          (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk)
                          (P.x25519 bEntry.spkSk hdr.ekAPk) (some (P.x25519 oEntry.opkSk hdr.ekAPk)) ss) }
                      cases hPart : lst.base.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s r0) with
                      | some s =>
                        have hsMem : s ∈ lst.base.sessions := List.mem_of_find?_eq_some hPart
                        simp only [Option.map_some, StateT.run_set, pure_bind, runLazy1KeyPost]
                        refine evalDist_run_bind_eq_of_run_eq_pure_h
                          (fun _ => by cases SignalPqxdh.findHonestPrincipal P lst.base.principals hdr.ikAPk <;> rfl)
                          _ _ k1 k2 ?_
                        refine hk _ _ _ ⟨rfl, hWF.secb_eq, hWF.sess_rand, ?_, ?_⟩
                        · intro r hr
                          rcases List.mem_cons.mp hr with rfl | hr
                          · exact hWF.sess_rand s hsMem
                          · exact hWF.resp_rand r hr
                        · intro p hp
                          simp only [List.length_cons]
                          have hlt := hWF.rand_len p hp; omega
                      | none =>
                        have hFindPid : lst.randCache.find? (fun (x, _) => x == freshPidBytes lst.base) = none :=
                          find_none_of_length_lt lst.randCache (freshPidBytes lst.base)
                            (lst.base.sessions.length + lst.base.respSessions.length)
                            hWF.rand_len (freshPidBytes_length lst.base)
                        simp only [Option.map_none, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                          StateT.run_set, runLazy1KeyPost, ↓reduceIte, randLens1Key, CacheLens.eval,
                          bind_assoc, pure_bind]
                        rw [evalCache_eq_sample_of_find_none lst.randCache (freshPidBytes lst.base) hFindPid]
                        simp only [bind_assoc, pure_bind]
                        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dk _ => ?_
                        refine evalDist_run_bind_eq_of_run_eq_pure_h
                          (fun _ => by cases SignalPqxdh.findHonestPrincipal P lst.base.principals hdr.ikAPk <;> rfl)
                          _ _ k1 k2 ?_
                        refine hk _ _ _ ⟨?_, hWF.secb_eq, ?_, ?_, ?_⟩
                        · unfold resolveRandBase; dsimp only [List.map]
                          rw [map_resolveRandSessionEntry_cons_h lst.randCache (freshPidBytes lst.base) dk
                                lst.base.sessions hWF.sess_rand hFindPid,
                              map_resolveRandRespEntry_cons_h lst.randCache (freshPidBytes lst.base) dk
                                lst.base.respSessions hWF.resp_rand hFindPid]
                          dsimp only [resolveRandRespEntry]
                          simp only [tagDRKey_rootKey, lookupCacheKey_cons_self]
                        · intro s hs; exact find_cons_isSome_of_isSome _ _ _ _ (hWF.sess_rand s hs)
                        · intro r hr
                          rcases List.mem_cons.mp hr with rfl | hr
                          · simp [tagDRKey_rootKey]
                          · exact find_cons_isSome_of_isSome _ _ _ _ (hWF.resp_rand r hr)
                        · intro p hp
                          simp only [List.mem_cons, List.length_cons] at hp ⊢
                          rcases hp with rfl | hp
                          · dsimp only; rw [freshPidBytes_length]; omega
                          · have hlt := hWF.rand_len p hp; omega
                · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
                  exact hk .noneResp _ lst ⟨rfl, hWF⟩
        · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
          exact hk .noneResp _ lst ⟨rfl, hWF⟩
      · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
        exact hk .noneResp _ lst ⟨rfl, hWF⟩
    · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
      exact hk .noneResp _ lst ⟨rfl, hWF⟩
  | acceptNoOPK k j l hdr =>
    dsimp only [pqxdhKeyIndImpl1KeyHndlE2E, CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal,
      pqxdhKeyIndTagImpl1KeyHndl, pqxdhKeyIndTagImpl1KeyReal, tagStepView1KeyReal,
      SignalPqxdh.pqxdhKeyIndImpl, tagStepAcceptNoOPK1KeyReal, StateT.run_mk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
    have hUsed : (resolveRandBase lst.randCache lst.base).usedRecvNoOPK = lst.base.usedRecvNoOPK := rfl
    have hPrin : (resolveRandBase lst.randCache lst.base).principals = lst.base.principals := rfl
    have hAdv : (resolveRandBase lst.randCache lst.base).advKeys = lst.base.advKeys := rfl
    have hSpk : (resolveRandBase lst.randCache lst.base).spkBundles = lst.base.spkBundles := rfl
    have hKyb : (resolveRandBase lst.randCache lst.base).seenKyberBaseKeys = lst.base.seenKyberBaseKeys := rfl
    have hRo : (resolveRandBase lst.randCache lst.base).roCache = lst.base.roCache := rfl
    cases !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
            hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [Bool.false_eq_true, ↓reduceIte, hUsed]
      cases lst.base.usedRecvNoOPK.contains (k.val, j.val, l.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, hPrin, hAdv]
        cases !SignalPqxdh.koskSenderOk P lst.base.principals lst.base.advKeys hdr.ikAPk
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases lst.base.principals.find? (fun (idx, _) => idx == k.val) with
          | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
          | some kp =>
            rcases kp with ⟨_, kEntry⟩; dsimp only; rw [hSpk]
            cases lst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
            | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
            | some bp =>
              rcases bp with ⟨_, bEntry⟩; dsimp only; rw [hKyb]
              let ckyb := SignalPqxdh.checkAndMarkKyberBaseKeySeen lst.base.seenKyberBaseKeys
                k.val hdr.pqspkId hdr.spkId hdr.ekAPk
              let accInp : SignalPqxdh.AcceptKeysInput := {
                ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
                spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                opkBSk? := none, pqspkBSk := bEntry.pqspkSk,
                pqspkBPk := bEntry.pqspkPk, trustedPeer := true,
                replayOk := ckyb.1, hdr := hdr }
              cases SignalPqxdh.Model.acceptKeys P accInp with
              | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
              | some _ =>
                dsimp only
                cases P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                | none => simp only [StateT.run_pure, pure_bind, runLazy1KeyPost]; exact hk .noneResp _ lst ⟨rfl, hWF⟩
                | some ss =>
                  dsimp only [SignalPqxdh.recordKeyIndResp]
                  rw [hRo]
                  have hRoFalse : ∀ secrets, SignalPqxdh.evalHkdfOrRo false P lst.base.roCache secrets =
                      pure (P.hkdfDerive96 secrets, lst.base.roCache) := fun _ => rfl
                  rw [hRoFalse]
                  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                    StateT.run_get, pure_bind, bind_assoc]
                  have hSessMap : (resolveRandBase lst.randCache lst.base).sessions =
                      lst.base.sessions.map (resolveRandSessionEntry lst.randCache) := rfl
                  rw [hSessMap, find_partner_map_resolveRandSessionEntry_h]
                  set r0 : SignalPqxdh.KeyIndRespEntry S := {
                    sid := .recvNoOPK k j l, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
                    opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
                    senderHonest := (SignalPqxdh.findHonestPrincipal P lst.base.principals hdr.ikAPk).isSome,
                    drKeyReal := P.hkdfDerive96 (SignalPqxdh.buildSecrets
                      (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk)
                      (P.x25519 bEntry.spkSk hdr.ekAPk) none ss),
                    drKeyRand := P.hkdfDerive96 (SignalPqxdh.buildSecrets
                      (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk)
                      (P.x25519 bEntry.spkSk hdr.ekAPk) none ss) }
                  cases hPart : lst.base.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s r0) with
                  | some s =>
                    have hsMem : s ∈ lst.base.sessions := List.mem_of_find?_eq_some hPart
                    simp only [Option.map_some, StateT.run_set, pure_bind, runLazy1KeyPost]
                    refine evalDist_run_bind_eq_of_run_eq_pure_h
                      (fun _ => by cases SignalPqxdh.findHonestPrincipal P lst.base.principals hdr.ikAPk <;> rfl)
                      _ _ k1 k2 ?_
                    refine hk _ _ _ ⟨rfl, hWF.secb_eq, hWF.sess_rand, ?_, ?_⟩
                    · intro r hr
                      rcases List.mem_cons.mp hr with rfl | hr
                      · exact hWF.sess_rand s hsMem
                      · exact hWF.resp_rand r hr
                    · intro p hp
                      simp only [List.length_cons]
                      have hlt := hWF.rand_len p hp; omega
                  | none =>
                    have hFindPid : lst.randCache.find? (fun (x, _) => x == freshPidBytes lst.base) = none :=
                      find_none_of_length_lt lst.randCache (freshPidBytes lst.base)
                        (lst.base.sessions.length + lst.base.respSessions.length)
                        hWF.rand_len (freshPidBytes_length lst.base)
                    simp only [Option.map_none, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                      StateT.run_set, runLazy1KeyPost, ↓reduceIte, randLens1Key, CacheLens.eval,
                      bind_assoc, pure_bind]
                    rw [evalCache_eq_sample_of_find_none lst.randCache (freshPidBytes lst.base) hFindPid]
                    simp only [bind_assoc, pure_bind]
                    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dk _ => ?_
                    refine evalDist_run_bind_eq_of_run_eq_pure_h
                      (fun _ => by cases SignalPqxdh.findHonestPrincipal P lst.base.principals hdr.ikAPk <;> rfl)
                      _ _ k1 k2 ?_
                    refine hk _ _ _ ⟨?_, hWF.secb_eq, ?_, ?_, ?_⟩
                    · unfold resolveRandBase; dsimp only [List.map]
                      rw [map_resolveRandSessionEntry_cons_h lst.randCache (freshPidBytes lst.base) dk
                            lst.base.sessions hWF.sess_rand hFindPid,
                          map_resolveRandRespEntry_cons_h lst.randCache (freshPidBytes lst.base) dk
                            lst.base.respSessions hWF.resp_rand hFindPid]
                      dsimp only [resolveRandRespEntry]
                      simp only [tagDRKey_rootKey, lookupCacheKey_cons_self]
                    · intro s hs; exact find_cons_isSome_of_isSome _ _ _ _ (hWF.sess_rand s hs)
                    · intro r hr
                      rcases List.mem_cons.mp hr with rfl | hr
                      · simp [tagDRKey_rootKey]
                      · exact find_cons_isSome_of_isSome _ _ _ _ (hWF.resp_rand r hr)
                    · intro p hp
                      simp only [List.mem_cons, List.length_cons] at hp ⊢
                      rcases hp with rfl | hp
                      · dsimp only; rw [freshPidBytes_length]; omega
                      · have hlt := hWF.rand_len p hp; omega
        · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
          exact hk .noneResp _ lst ⟨rfl, hWF⟩
      · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
        exact hk .noneResp _ lst ⟨rfl, hWF⟩
    · simp only [↓reduceIte, StateT.run_pure, pure_bind, runLazy1KeyPost]
      exact hk .noneResp _ lst ⟨rfl, hWF⟩

private theorem evalDist_simulateQ_pqxdhKeyIndImpl1KeyHndlE2E_false_eq_tagImpl
    {S : SignalPqxdh.Setup} {α : Type} (P : SignalPqxdh.Primitives)
    (oa : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) α)
    (g : α → Bool → ProbComp Bool) :
    𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndImpl1KeyHndlE2E S P)) oa).run
        (SignalPqxdh.KeyIndState.empty S false) >>= fun (a, st) =>
          g a (allTestedSessionsFreshHndl P st)] =
    𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndTagImpl1KeyHndl false false S P)) oa).run
        (KeyInd1KeyLazyState.empty S) >>= fun (a, lst) =>
          g a (allTestedSessionsFreshHndl P lst.base)] := by
  have hStepA :
      𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndImpl1KeyHndlE2E S P)) oa).run
          (SignalPqxdh.KeyIndState.empty S false) >>= fun (a, st) =>
            g a (allTestedSessionsFreshHndl P st)] =
      𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndTagImpl1KeyHndl true false S P)) oa).run
          (KeyInd1KeyLazyState.empty S) >>= fun (a, lst) =>
            g a (allTestedSessionsFreshHndl P lst.base)] := by
    dsimp only [kioFullImpl, KeyInd1KeyLazyState.empty]
    exact CacheLens.evalDist_simulateQ_eq_of_rel
      RelEagerTag1KeyHndl
      (pqxdhKeyIndImpl1KeyHndlE2E S P)
      (pqxdhKeyIndTagImpl1KeyHndl true false S P)
      (evalDist_step_relEagerTag1KeyHndl P)
      (fun p => g p.1 (allTestedSessionsFreshHndl P p.2))
      (fun p => g p.1 (allTestedSessionsFreshHndl P p.2.base))
      (fun a s1 s2 ⟨hEq, _⟩ => by subst hEq; rw [allTestedSessionsFreshHndl_resolveRandBase])
      oa
      (SignalPqxdh.KeyIndState.empty S false)
      { base := SignalPqxdh.KeyIndState.empty S false, randCache := [] }
      ⟨rfl, rfl, by simp [SignalPqxdh.KeyIndState.empty],
       by simp [SignalPqxdh.KeyIndState.empty], by simp⟩
  rw [hStepA]
  exact evalDist_simulateQ_tagImpl1KeyHndl_eagerRand_eq P oa
    (CacheLens.IsInvariant.of_cache_indep (randLens1Key S) _ (fun _ _ _ => rfl))
    (KeyInd1KeyLazyState.empty S)

/-! ## 3. Lazy-vs-exact HNDL prefix equivalence -/

section HndlPrefixLazy

variable {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}

private abbrev HndlKioDrvM (τ : Type) (S : SignalPqxdh.Setup) (ℓ : ℕ) (M : Type → Type) :=
  StateT (BHE2EDrvState S ℓ × List τ) M

private def hndlToDrvInst (d : BHModelInst S ℓ) : DrvInst S ℓ :=
  { sid := d.sid, hdr := d.hdr, idA := d.idA, idB := d.idB, spkCoins := d.spkCoins, gs := d.gs }

private def hndlToDrvState (σ : BHE2EDrvState S ℓ) : DrvState S ℓ :=
  { insts := σ.insts.map hndlToDrvInst, prins := σ.prins, sends := σ.sends,
    bundles := σ.bundles.map (fun (idx, (spkB, _)) => (idx, spkB)) }

private theorem hndlToDrvState_bhE2EMirror (σ : BHE2EDrvState S ℓ)
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) :
    hndlToDrvState (bhE2EMirror σ q r) = drvMirror (hndlToDrvState σ) q r := by
  cases q <;> cases r <;> rfl

private theorem drvMirror_revealSpkSk_hndl (ds : DrvState S ℓ) (u : Fin S.N_id) (j' : Fin S.N_recv)
    (r : SignalPqxdh.KeyIndResponse) : drvMirror ds (.revealSpkSk u j') r = ds := by
  cases r <;> rfl

private theorem bhHndlDrvKiQueryOk_ne_testSession (P : SignalPqxdh.Primitives)
    (base : ModelDriverBase S) (kq : SignalPqxdh.KeyIndQuery S)
    (hOk : bhHndlDrvKiQueryOk P base kq = true) : ∀ sid, kq ≠ .testSession sid := by
  intro sid h; subst h; simp [bhHndlDrvKiQueryOk] at hOk

private def hndlRefuseCorruptIK (ims : List (ModelDriverInstanceMeta S))
    (kq : SignalPqxdh.KeyIndQuery S) : Bool :=
  bhKiRefusedByInstMeta ims kq

private def hndlFinishStartSpkSucc (C : Crypto) (K : MlKem) (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) (hdr : SignalPqxdh.HandshakeHdr)
    (bnd : SignalPqxdh.PreKeyBundleInput) (uj : Fin S.N_id × Fin S.N_recv)
    (spkSk : SignalPqxdh.Bytes) (kb : SampledSessionKey × Bool) : Option ℕ × BHE2EDrvState S ℓ :=
  let idA := bhIdKeyOf hdr.ikAPk; let idB := bhIdKeyOf bnd.ikB; let spkCoins := bhBytesWord spkSk
  let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
    ℓ spkCoins
  let inst : BHModelInst S ℓ :=
    { sid, hdr, idA, idB, spkCoins, gs := some (initState sch.sendPart kb.1 kb.2) }
  let im : ModelDriverInstanceMeta S :=
    { respPrin := some uj.1, respSpkIdx := some uj.2, instOpkId? := hdr.opkId? }
  (some σ.insts.length, { σ with insts := σ.insts ++ [inst], instMeta := σ.instMeta ++ [im] })

private theorem hndlFinishStartSpkGen_eq_succ (C : Crypto) (K : MlKem) (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) {hdr : SignalPqxdh.HandshakeHdr}
    {bnd : SignalPqxdh.PreKeyBundleInput} {u : Fin S.N_id} {j' : Fin S.N_recv}
    (hG : bhE2EGuard σ sid = some (hdr, bnd, (u, j'))) {dk : SignalPqxdh.DRKey}
    (hdk : dk ∈ support SignalPqxdh.sampleDRKey96) {spkSk : SignalPqxdh.Bytes}
    (hspk : spkSk.length = 32) (kb : SampledSessionKey × Bool) :
    bhFinishStartSpkGen C K σ sid (.drKeyResp dk) (.spkSkResp spkSk) kb =
      hndlFinishStartSpkSucc C K σ sid hdr bnd (u, j') spkSk kb := by
  rcases lengths_of_mem_support_sampleDRKey96 hdk with ⟨hrk, hck, hpqr⟩
  unfold bhFinishStartSpkGen hndlFinishStartSpkSucc; simp [hG, hrk, hck, hpqr, hspk]

private def hndlKioKeyInd {M : Type → Type} [Monad M] (P : SignalPqxdh.Primitives)
    (kio : (q : SignalPqxdh.KeyIndQuery S) → M SignalPqxdh.KeyIndResponse)
    (kq : SignalPqxdh.KeyIndQuery S) : HndlKioDrvM τ S ℓ M SignalPqxdh.KeyIndResponse := do
  let σH ← get; let σ := σH.1
  if !bhHndlDrvKiQueryOk P σ.toModelDriverBase kq then return .noneResp
  else if hndlRefuseCorruptIK σ.instMeta kq then return .noneResp
  else
    let kr ← StateT.lift (kio kq)
    modify fun σH => (bhE2EMirror σH.1 kq kr, σH.2); return kr

private def hndlKioStartGen {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (initTrack : SampledSessionKey → τ) (C : Crypto) (K : MlKem)
    (kio : (q : SignalPqxdh.KeyIndQuery S) → M SignalPqxdh.KeyIndResponse)
    (mkKB : ModelDriverKeyBitGen) (sid : SignalPqxdh.SessionId S) :
    HndlKioDrvM τ S ℓ M (Option ℕ) := do
  let σH ← get
  match bhE2EGuard σH.1 sid with
  | none => return none
  | some (_, _, (u, j)) =>
    let kr1 ← StateT.lift (kio (.testSession sid))
    match kr1 with
    | .drKeyResp dk =>
      let kr2 ← StateT.lift (kio (.revealSpkSk u j))
      let kb ← liftM (mkKB (.drKeyResp dk) kr2)
      let (idx?, σ') := bhFinishStartSpkGen C K σH.1 sid (.drKeyResp dk) kr2 kb
      set (σ', if idx?.isSome then σH.2 ++ [initTrack kb.1] else σH.2); return idx?
    | _ => return none

private def hndlKioSm {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    HndlKioDrvM τ S ℓ M
      ((CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq) := do
  let σH ← get
  let (sr, σH') ← liftM (bhE2EStepLocalSmTracked initTrack smImpl σH i sq)
  set σH'; return bhUnpackSmResp sq sr

private def hndlKioImplGen {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (kio : (q : SignalPqxdh.KeyIndQuery S) → M SignalPqxdh.KeyIndResponse)
    (mkKB : ModelDriverKeyBitGen) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (HndlKioDrvM τ S ℓ M) := fun q =>
  match q with
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => hndlKioKeyInd P kio kq
  | .inr (.inl (.inr (.startDR sid))) => hndlKioStartGen initTrack C K kio mkKB sid
  | .inr (.inr ⟨i, sq⟩) => hndlKioSm initTrack smImpl i sq

private def hndlKioImplPrefix {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (kio : (q : SignalPqxdh.KeyIndQuery S) → M SignalPqxdh.KeyIndResponse)
    (mkP : BHDrvPrefixKeyBitGen) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (HndlKioDrvM τ S ℓ M) := fun q =>
  StateT.mk fun σH =>
    (hndlKioImplGen initTrack smImpl P C K kio (mkP σH.1.insts.length) q).run σH

private theorem bhE2EMirror_with_st_hndl (σ : BHE2EDrvState S ℓ) (st : SignalPqxdh.KeyIndState S)
    (kq : SignalPqxdh.KeyIndQuery S) (kr : SignalPqxdh.KeyIndResponse) :
    bhE2EMirror { σ with st := st } kq kr = { bhE2EMirror σ kq kr with st := st } := by
  cases kq <;> cases kr <;> rfl

private theorem bhFinishStartSpkGen_with_st_hndl (C : Crypto) (K : MlKem)
    (σ : BHE2EDrvState S ℓ) (st : SignalPqxdh.KeyIndState S)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse)
    (kb : SampledSessionKey × Bool) :
    bhFinishStartSpkGen C K { σ with st := st } sid kr1 kr2 kb =
      let (idx?, σ') := bhFinishStartSpkGen C K σ sid kr1 kr2 kb
      (idx?, { σ' with st := st }) := by
  unfold bhFinishStartSpkGen
  have hG : bhE2EGuard { σ with st := st } sid = bhE2EGuard σ sid := rfl
  rw [hG]
  cases bhE2EGuard σ sid with
  | none => rfl
  | some val =>
    rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
    cases kr1 <;> cases kr2 <;> try rfl
    dsimp only; split_ifs <;> rfl

private theorem bhE2EStepLocalSmSessionTracked_eq_tracked_hndl {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i q =
      bhE2EStepLocalSmTracked T.init
        (fun d => oracleImplRSessionTracked T
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
            d.idA d.idB) ℓ d.spkCoins)
          (2 + 1) qep (configRefuseEarlyBobCorr decT encT))
        σH i q := by
  unfold bhE2EStepLocalSmSessionTracked bhE2EStepLocalSmTracked
  rcases σH with ⟨σ, tracks⟩; dsimp only
  split_ifs; · rfl
  cases σ.insts[i]? <;> cases σ.instMeta[i]? <;> rfl

private theorem simulateQ_bhHndlDrvImplPrefix_eq_hndlKio {Pt α : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mkP : BHDrvPrefixKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (st : SignalPqxdh.KeyIndState S) :
    let smImpl := fun d : BHModelInst S ℓ => oracleImplRSessionTracked T
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
        d.idA d.idB) ℓ d.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
    (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT mkP) oa).run
        ({ σH.1 with st := st }, σH.2) =
      (fun ((r, σH'), st') => (r, ({ σH'.1 with st := st' }, σH'.2))) <$>
        (((simulateQ (hndlKioImplPrefix T.init smImpl P C K ki mkP) oa).run σH).run st) := by
  intro smImpl
  have hStep : ∀ (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
      (σH0 : BHE2EDrvState S ℓ × List τ) (st0 : SignalPqxdh.KeyIndState S),
      (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT mkP q).run
          ({ σH0.1 with st := st0 }, σH0.2) =
        (fun ((r, σH'), st') => (r, ({ σH'.1 with st := st' }, σH'.2))) <$>
          (((hndlKioImplPrefix T.init smImpl P C K ki mkP q).run σH0).run st0) := by
    intro q ⟨σ, logs⟩ st0
    rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · dsimp only [bhHndlE2EDrvImplPrefixWithSessionTracked, bhHndlE2EDrvImplGenWithSessionTracked,
        hndlKioImplPrefix, hndlKioImplGen, StateT.run_mk]
      simp only [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    · dsimp only [bhHndlE2EDrvImplPrefixWithSessionTracked, bhHndlE2EDrvImplGenWithSessionTracked,
        hndlKioImplPrefix, hndlKioImplGen, hndlKioKeyInd, StateT.run_mk, hndlRefuseCorruptIK]
      by_cases hOk : bhHndlDrvKiQueryOk P σ.toModelDriverBase kq = true
      · by_cases hRef : bhKiRefusedByInstMeta σ.instMeta kq = true
        · simp only [hOk, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            StateT.run_bind, StateT.run_get, StateT.run_pure, map_pure, pure_bind]
        · have hRefF : bhKiRefusedByInstMeta σ.instMeta kq = false := Bool.eq_false_iff.mpr hRef
          simp only [hOk, hRefF, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_monadLift, monadLift_self,
            StateT.run_set, StateT.run_modify, StateT.run_pure, map_eq_bind_pure_comp,
            Function.comp_def, bind_assoc, pure_bind, bhE2EMirror_with_st_hndl]
      · have hOkF : bhHndlDrvKiQueryOk P σ.toModelDriverBase kq = false := Bool.eq_false_iff.mpr hOk
        simp only [hOkF, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get,
          StateT.run_pure, map_pure, pure_bind]
    · dsimp only [bhHndlE2EDrvImplPrefixWithSessionTracked, bhHndlE2EDrvImplGenWithSessionTracked,
        hndlKioImplPrefix, hndlKioImplGen, hndlKioStartGen, bhE2ELocalStartGenWithSessionTracked,
        StateT.run_mk]
      have hG : bhE2EGuard { σ with st := st0 } sid = bhE2EGuard σ sid := rfl
      simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hG]
      cases bhE2EGuard σ sid with
      | none => simp only [StateT.run_pure, map_pure, pure_bind]
      | some val =>
        rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
        dsimp only
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
          map_eq_bind_pure_comp, Function.comp_def]
        refine bind_congr fun ⟨kr1, st1⟩ => ?_
        cases kr1 with
        | drKeyResp dk =>
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
            StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
          refine bind_congr fun ⟨kr2, st2⟩ => bind_congr fun kb => ?_
          rw [bhFinishStartSpkGen_with_st_hndl]
        | _ => simp only [StateT.run_pure, pure_bind]
    · dsimp only [bhHndlE2EDrvImplPrefixWithSessionTracked, bhHndlE2EDrvImplGenWithSessionTracked,
        hndlKioImplPrefix, hndlKioImplGen, hndlKioSm, StateT.run_mk]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        bhE2EStepLocalSmSessionTracked_eq_tracked_hndl]
      have hW := Computational.Proofs.LibsignalCli.MainHaltedKeyInd.bhE2EStepLocalSmTracked_with_st
        T.init smImpl (σ, logs) st0 i sq
      dsimp only at hW
      rw [hW]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  induction oa using OracleComp.inductionOn generalizing σH st with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    rw [hStep q σH st]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun ⟨⟨r, σH'⟩, st'⟩ => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih r σH' st'

private theorem simulateQ_hndlKioImplPrefix_kioKind_run {σK α : Type}
    (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT σK ProbComp))
    (mkP : BHDrvPrefixKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (sK : σK) :
    (simulateQ (kioFullImpl ki)
      ((simulateQ (hndlKioImplPrefix initTrack smImpl P C K (kioKind S) mkP) oa).run σH)).run sK =
    (((simulateQ (hndlKioImplPrefix initTrack smImpl P C K ki mkP) oa).run σH).run sK) := by
  have hStep : ∀ (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
      (σH0 : BHE2EDrvState S ℓ × List τ) (s0 : σK),
      (simulateQ (kioFullImpl ki)
        ((hndlKioImplPrefix initTrack smImpl P C K (kioKind S) mkP q).run σH0)).run s0 =
      (((hndlKioImplPrefix initTrack smImpl P C K ki mkP q).run σH0).run s0) := by
    intro q ⟨σ, logs⟩ s0
    rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · dsimp only [hndlKioImplPrefix, hndlKioImplGen, StateT.run_mk]
      change (simulateQ (kioFullImpl ki)
        ((liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) :
          OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _) >>= fun x => pure (x, (σ, logs)))).run s0 = _
      rw [simulateQ_bind, StateT.run_bind, simulateQ_kioFullImpl_liftM_run]
      simp only [simulateQ_pure, StateT.run_pure]
      rfl
    · dsimp only [hndlKioImplPrefix, hndlKioImplGen, hndlKioKeyInd, StateT.run_mk]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, simulateQ_pure]
      · simp only [StateT.run_pure, simulateQ_pure]
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
          bind_assoc, pure_bind, simulateQ_bind, simulateQ_kioFullImpl_kioKind, simulateQ_pure]
    · dsimp only [hndlKioImplPrefix, hndlKioImplGen, hndlKioStartGen, StateT.run_mk]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases bhE2EGuard σ sid with
      | none => simp only [StateT.run_pure, simulateQ_pure]
      | some val =>
        rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
        dsimp only
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, simulateQ_bind,
          simulateQ_kioFullImpl_kioKind]
        refine bind_congr fun ⟨kr1, s1⟩ => ?_
        cases kr1 with
        | drKeyResp dk =>
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_kioFullImpl_kioKind,
            simulateQ_pure]
          refine bind_congr fun ⟨kr2, s2⟩ => ?_
          rw [simulateQ_kioFullImpl_liftM_run]
          simp only [StateT.run_lift, monadLift_self, bind_assoc, pure_bind]
        | _ => simp only [StateT.run_pure, simulateQ_pure]
    · dsimp only [hndlKioImplPrefix, hndlKioImplGen, hndlKioSm, StateT.run_mk]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set,
        StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_pure]
      rw [simulateQ_kioFullImpl_liftM_run]
      simp only [StateT.run_lift, monadLift_self, bind_assoc, pure_bind]
  induction oa using OracleComp.inductionOn generalizing σH sK with
  | pure x => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    rw [hStep q σH sK]
    refine bind_congr fun ⟨⟨r, σH'⟩, sK'⟩ => ih r σH' sK'

private theorem bhE2EGuard_eq_some_props_hndl {σ : BHE2EDrvState S ℓ}
    {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {bnd : SignalPqxdh.PreKeyBundleInput} {u : Fin S.N_id} {j : Fin S.N_recv}
    (hG : bhE2EGuard σ sid = some (hdr, bnd, (u, j))) :
    (sid, bnd, hdr) ∈ (hndlToDrvState σ).sends ∧
    (∃ pk, ((u, j), pk) ∈ (hndlToDrvState σ).bundles) ∧
    (∀ d ∈ (hndlToDrvState σ).insts, d.hdr.ekAPk ≠ hdr.ekAPk) := by
  unfold bhE2EGuard at hG
  cases hs : σ.sends.find? (fun (s, _, _) => s == sid) with
  | none => simp [hs] at hG
  | some se =>
    rcases se with ⟨sid0, bnd0, hdr0⟩
    rw [hs] at hG; dsimp only at hG
    by_cases h2 : (σ.insts.any (fun d => d.hdr.ekAPk == hdr0.ekAPk)) = true
    · simp [h2] at hG
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hG
      cases hb : σ.bundles.find? (fun ((_, j), (spkB, pqspkB)) =>
          spkB == bnd0.spkB && pqspkB == bnd0.pqspkB &&
          hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId == UInt32.ofNat j.val) with
      | none => simp [hb] at hG
      | some be =>
        rcases be with ⟨⟨u0, j0⟩, ⟨spkB0, pqspkB0⟩⟩
        rw [hb] at hG; dsimp only at hG
        split_ifs at hG
        simp only [Option.some.injEq, Prod.mk.injEq] at hG
        rcases hG with ⟨rfl, rfl, rfl, rfl⟩
        have hsid0 : sid0 = sid := beq_iff_eq.mp (by simpa using List.find?_some hs)
        subst hsid0
        refine ⟨List.mem_of_find?_eq_some hs, ⟨spkB0, ?_⟩, fun d hd hEq => ?_⟩
        · dsimp only [hndlToDrvState]
          exact List.mem_map.mpr ⟨((u0, j0), (spkB0, pqspkB0)), List.mem_of_find?_eq_some hb, rfl⟩
        · dsimp only [hndlToDrvState] at hd
          rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
          exact h2 (List.any_eq_true.mpr ⟨d0, hd0, beq_iff_eq.mpr hEq⟩)

private theorem drvTagSyncInv_congr_state_hndl {P : SignalPqxdh.Primitives}
    {ds1 ds2 : DrvState S ℓ} {lst : KeyInd1KeyLazyState S}
    (h : DrvTagSyncInv1KeyReal P ds1 lst)
    (hsends : ds2.sends = ds1.sends) (hbundles : ds2.bundles = ds1.bundles)
    (hinsts : ∀ d1 ∈ ds1.insts, ∃ d2 ∈ ds2.insts, d2.hdr.ekAPk = d1.hdr.ekAPk) :
    DrvTagSyncInv1KeyReal P ds2 lst where
  core := h.core
  sends_sess x hx := h.sends_sess x (hsends ▸ hx)
  bundles_spk b hb := h.bundles_spk b (hbundles ▸ hb)
  cache_insts k hk := by
    rcases h.cache_insts k hk with ⟨d1, hd1, e, he, hk_eq, hek_eq⟩
    rcases hinsts d1 hd1 with ⟨d2, hd2, hd2_eq⟩
    exact ⟨d2, hd2, e, he, hk_eq, hd2_eq.trans hek_eq⟩

private theorem bhE2EStepLocalSmTracked_preserves_tagSync_hndl
    (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) (lst : KeyInd1KeyLazyState S)
    (hSync : DrvTagSyncInv1KeyReal P (hndlToDrvState σH.1) lst)
    {p : BHE2ESmResp ℓ × BHE2EDrvStateTracked τ S ℓ}
    (hp : p ∈ support (bhE2EStepLocalSmTracked initTrack smImpl σH i sq)) :
    DrvTagSyncInv1KeyReal P (hndlToDrvState p.2.1) lst := by
  rcases σH with ⟨σ, logs⟩
  have hRun : ∀ (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
      (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) (hi : σ.insts[i]? = some d)
      (q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain),
      p ∈ support (do
        let tr₀ := (logs[i]?).getD (initTrack default)
        let ((r, gs'), log') ← ((smImpl d q').run gs).run tr₀
        let accepted := bhIsBobAcceptSMResp q' r
        let im' := if !im.bobAccepted && accepted then
            { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
          else im
        let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                           instMeta := σ.instMeta.set i im' }
        return (bhPackSmResp q' r, (σ1, logs.set i log'))) →
      DrvTagSyncInv1KeyReal P (hndlToDrvState p.2.1) lst := by
    intro d im gs hi q' hmem
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨⟨⟨r, gs'⟩, log'⟩, _, rfl⟩
    refine drvTagSyncInv_congr_state_hndl hSync rfl rfl fun d1 hd1 => ?_
    dsimp only [hndlToDrvState] at hd1 ⊢
    rcases List.mem_map.mp hd1 with ⟨d0, hd0, rfl⟩
    rcases List.mem_iff_getElem.mp hd0 with ⟨idx, hidx, rfl⟩
    by_cases hEqIdx : i = idx
    · subst hEqIdx
      have hd_eq : σ.insts[i] = d := Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hi)
      have hidx' : i < (σ.insts.set i { d with gs := some gs' }).length := by simpa using hidx
      exact ⟨hndlToDrvInst { d with gs := some gs' },
        List.mem_map.mpr ⟨{ d with gs := some gs' },
          List.mem_iff_getElem.mpr ⟨i, hidx', by simp⟩, rfl⟩,
        by simp [hndlToDrvInst, hd_eq]⟩
    · have hidx' : idx < (σ.insts.set i { d with gs := some gs' }).length := by simpa using hidx
      exact ⟨hndlToDrvInst σ.insts[idx],
        List.mem_map.mpr ⟨σ.insts[idx],
          List.mem_iff_getElem.mpr ⟨idx, hidx', by simp [List.getElem_set_ne hEqIdx]⟩, rfl⟩, rfl⟩
  unfold bhE2EStepLocalSmTracked at hp; dsimp only at hp
  by_cases hClean : (!bhE2EDrvInstClean σ i) = true
  · simp only [hClean, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
  · simp only [hClean, Bool.false_eq_true, ↓reduceIte] at hp
    cases hi : σ.insts[i]? with
    | none => simp only [hi, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
    | some d =>
      cases him : σ.instMeta[i]? with
      | none => simp only [hi, him, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
      | some im =>
        simp only [hi, him] at hp
        by_cases hCorr : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d) = true
        · simp only [hCorr, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
        · simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hp
          cases hd : d.gs with
          | none => simp only [hd, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
          | some gs =>
            simp only [hd] at hp
            rcases sq with (((_ | _) | ⟨pty, c⟩) | ⟨pty, c⟩) | _
            · exact hRun d im gs hi _ hp
            · exact hRun d im gs hi _ hp
            · cases pty with
              | A =>
                dsimp only at hp; split_ifs at hp
                · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
                · exact hRun d im gs hi _ hp
              | B =>
                dsimp only at hp; split_ifs at hp
                · cases hDec : bhDecodePreKeyMsgE c <;> simp only [hDec] at hp
                  · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
                  · split_ifs at hp
                    · exact hRun d im gs hi _ hp
                    · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
                · cases hDec : bhDecodePreKeyMsgE c <;> simp only [hDec] at hp
                  · exact hRun d im gs hi _ hp
                  · split_ifs at hp
                    · exact hRun d im gs hi _ hp
                    · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
            · cases pty with
              | A =>
                dsimp only at hp; split_ifs at hp
                · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
                · exact hRun d im gs hi _ hp
              | B =>
                dsimp only at hp; split_ifs at hp
                · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
                · cases hDec : bhDecodePreKeyMsgE c <;> simp only [hDec] at hp
                  · exact hRun d im gs hi _ hp
                  · split_ifs at hp
                    · exact hRun d im gs hi _ hp
                    · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync
            · exact hRun d im gs hi _ hp

private theorem pqxdhKeyIndTagImpl1KeyHndl_non_test_sync
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S)
    (hNeTest : ∀ sid, q ≠ .testSession sid)
    (ds : DrvState S ℓ) (lst : KeyInd1KeyLazyState S)
    (hSync : DrvTagSyncInv1KeyReal P ds lst)
    (rc2 : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)) :
    (pqxdhKeyIndTagImpl1KeyHndl false false S P q).run { lst with randCache := rc2 } =
      (fun (r, l1) => (r, { l1 with randCache := rc2 })) <$>
        (pqxdhKeyIndTagImpl1KeyHndl false false S P q).run lst ∧
    ∀ r l1, (r, l1) ∈ support ((pqxdhKeyIndTagImpl1KeyHndl false false S P q).run lst) →
      DrvTagSyncInv1KeyReal P (drvMirror ds q r) l1 ∧ l1.randCache = lst.randCache := by
  cases q with
  | revealDhSecrets =>
    dsimp only [pqxdhKeyIndTagImpl1KeyHndl, StateT.run_mk]
    simp only [map_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, true_and]
    rintro r l1 ⟨rfl, rfl⟩
    exact ⟨hSync, rfl⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
  | testSession _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ | roQuery _ =>
    exact pqxdhKeyIndTagImpl1KeyReal_non_test_sync false P _ hNeTest ds lst hSync rc2

private theorem hndlKioKeyInd_tagImpl_sync
    (P : SignalPqxdh.Primitives) (kq : SignalPqxdh.KeyIndQuery S)
    (σH : BHE2EDrvState S ℓ × List τ) (lst : KeyInd1KeyLazyState S)
    (hSync : DrvTagSyncInv1KeyReal P (hndlToDrvState σH.1) lst)
    (rc2 : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)) :
    ((hndlKioKeyInd P (pqxdhKeyIndTagImpl1KeyHndl false false S P) kq).run σH).run
        { lst with randCache := rc2 } =
      (fun (r_σ, l1) => (r_σ, { l1 with randCache := rc2 })) <$>
        ((hndlKioKeyInd P (pqxdhKeyIndTagImpl1KeyHndl false false S P) kq).run σH).run lst ∧
    ∀ r σH' l1, ((r, σH'), l1) ∈ support
        (((hndlKioKeyInd P (pqxdhKeyIndTagImpl1KeyHndl false false S P) kq).run σH).run lst) →
      DrvTagSyncInv1KeyReal P (hndlToDrvState σH'.1) l1 ∧ l1.randCache = lst.randCache := by
  rcases σH with ⟨σ, logs⟩
  unfold hndlKioKeyInd
  by_cases hOk : bhHndlDrvKiQueryOk P σ.toModelDriverBase kq = true
  · by_cases hRef : hndlRefuseCorruptIK σ.instMeta kq = true
    · simp only [hOk, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure,
        support_pure, Set.mem_singleton_iff]
      refine ⟨trivial, fun r σH' l1 hEq => ?_⟩
      rcases Prod.mk.inj hEq with ⟨hEq1, rfl⟩
      rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
      exact ⟨hSync, rfl⟩
    · have hRefF : hndlRefuseCorruptIK σ.instMeta kq = false := Bool.eq_false_iff.mpr hRef
      have hNe := bhHndlDrvKiQueryOk_ne_testSession P σ.toModelDriverBase kq hOk
      have ⟨hRunEq, hInv⟩ :=
        pqxdhKeyIndTagImpl1KeyHndl_non_test_sync P kq hNe (hndlToDrvState σ) lst hSync rc2
      simp only [hOk, hRefF, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_modify,
        StateT.run_pure, bind_assoc, pure_bind, hRunEq]
      refine ⟨by simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind],
        fun r σH' l1 hMem => ?_⟩
      rw [support_bind] at hMem
      rcases Set.mem_iUnion₂.mp hMem with ⟨⟨r0, l0⟩, hMem0, hEq⟩
      rw [support_pure, Set.mem_singleton_iff] at hEq
      rcases Prod.mk.inj hEq with ⟨hEq1, rfl⟩
      rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
      rw [hndlToDrvState_bhE2EMirror]
      exact hInv r l1 hMem0
  · have hOkF : bhHndlDrvKiQueryOk P σ.toModelDriverBase kq = false := Bool.eq_false_iff.mpr hOk
    simp only [hOkF, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind, map_pure, support_pure, Set.mem_singleton_iff]
    refine ⟨trivial, fun r σH' l1 hEq => ?_⟩
    rcases Prod.mk.inj hEq with ⟨hEq1, rfl⟩
    rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
    exact ⟨hSync, rfl⟩

set_option maxHeartbeats 400000 in
private theorem evalDist_hndlKioImplPrefix_tagImpl_Lazy_eq_Exact {α : Type}
    (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (k : ℕ) (b_k : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (lst : KeyInd1KeyLazyState S)
    (rc2 : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (hSync : DrvTagSyncInv1KeyReal P (hndlToDrvState σH.1) lst)
    (hCache : lst.randCache.map Prod.fst = rc2.map Prod.fst)
    (obs : (α × (BHE2EDrvState S ℓ × List τ)) × KeyInd1KeyLazyState S → ProbComp Bool)
    (hObs : ∀ x l rc, obs (x, { l with randCache := rc }) = obs (x, l)) :
    𝒟[(((simulateQ (hndlKioImplPrefix initTrack smImpl P C K
        (pqxdhKeyIndTagImpl1KeyHndl false false S P) (bhMkPrefixLazy k b_k)) oa).run σH).run lst) >>= obs] =
    𝒟[(((simulateQ (hndlKioImplPrefix initTrack smImpl P C K
        (pqxdhKeyIndTagImpl1KeyHndl false false S P) (bhMkPrefixExact k b_k)) oa).run σH).run
        { lst with randCache := rc2 }) >>= obs] := by
  induction oa using OracleComp.inductionOn generalizing σH lst rc2 with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact congrArg (fun z => 𝒟[z]) (hObs (x, σH) lst rc2).symm
  | query_bind q mx ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, bind_assoc]
    rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · dsimp only [hndlKioImplPrefix, hndlKioImplGen, StateT.run_mk]
      simp only [StateT.run_monadLift, monadLift_self, StateT.run_bind,
        StateT.run_pure, bind_assoc, pure_bind]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun x _ => ih x σH lst rc2 hSync hCache)
    · dsimp only [hndlKioImplPrefix, hndlKioImplGen, StateT.run_mk]
      have ⟨hRunEq, hInv⟩ := hndlKioKeyInd_tagImpl_sync P kq σH lst hSync rc2
      rw [hRunEq]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨⟨r, σH'⟩, l1⟩ hMem => ?_
      obtain ⟨hSync', hl1_rc⟩ := hInv r σH' l1 hMem
      exact ih r σH' l1 rc2 hSync' (by rw [hl1_rc, hCache])
    · dsimp only [hndlKioImplPrefix, hndlKioImplGen, StateT.run_mk]
      cases hG : bhE2EGuard σH.1 sid with
      | none =>
        unfold hndlKioStartGen
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hG, StateT.run_pure]
        exact ih none σH lst rc2 hSync hCache
      | some val =>
        rcases val with ⟨hdr, bnd, ⟨u, j'⟩⟩
        have hTestEq : pqxdhKeyIndTagImpl1KeyHndl false false S P (.testSession sid) =
            pqxdhKeyIndTagImpl1KeyReal false false S P (.testSession sid) := rfl
        have hRevEq : pqxdhKeyIndTagImpl1KeyHndl false false S P (.revealSpkSk u j') =
            pqxdhKeyIndTagImpl1KeyReal false false S P (.revealSpkSk u j') := rfl
        cases hNotFresh : (!SignalPqxdh.isKeyIndSessionTestable lst.base sid) with
        | true =>
          have hStepNotFresh : ∀ (mkKB : ModelDriverKeyBitGen)
              (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)),
              ((hndlKioStartGen initTrack C K (pqxdhKeyIndTagImpl1KeyHndl false false S P)
                  mkKB sid).run σH).run { lst with randCache := rc } =
                pure ((none, σH), { lst with randCache := rc }) := by
            intro mkKB rc
            unfold hndlKioStartGen
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hG, StateT.run_lift, bind_assoc,
              hTestEq, pqxdhKeyIndTagImpl1KeyReal_testSession_of_not_fresh false P sid lst
                hNotFresh rc, StateT.run_pure]
          have hL := hStepNotFresh (bhMkPrefixLazy k b_k σH.1.insts.length) lst.randCache
          have hR := hStepNotFresh (bhMkPrefixExact k b_k σH.1.insts.length) rc2
          rw [show { lst with randCache := lst.randCache } = lst from rfl] at hL
          rw [hL, hR]
          simp only [pure_bind]
          exact ih none σH lst rc2 hSync hCache
        | false =>
          rcases bhE2EGuard_eq_some_props_hndl hG with ⟨hsend, hbnd, hinst⟩
          rcases tagImpl1KeyReal_startDR_steps P sid (hndlToDrvState σH.1) lst hSync hsend hbnd
              hinst hNotFresh with ⟨rootKey, spkSk, base_t, base_after, hSpkLen, hTestRun, hRevRun, hSyncAfter⟩
          have hRun : ∀ (mkKB : ModelDriverKeyBitGen)
              (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)),
              lst.randCache.map Prod.fst = rc.map Prod.fst →
              ((hndlKioStartGen initTrack C K (pqxdhKeyIndTagImpl1KeyHndl false false S P)
                  mkKB sid).run σH).run { lst with randCache := rc } =
                (do
                  let dk ← SignalPqxdh.sampleDRKey96
                  let kb ← mkKB (.drKeyResp dk) (.spkSkResp spkSk)
                  let (res, σ') := hndlFinishStartSpkSucc C K σH.1 sid hdr bnd (u, j') spkSk kb
                  pure ((res, (σ', σH.2 ++ [initTrack kb.1])),
                    { base := base_after, randCache := (rootKey, dk) :: rc })) := by
            intro mkKB rc hrc
            unfold hndlKioStartGen
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hG, StateT.run_lift, bind_assoc,
              hTestEq, hRevEq, hTestRun rc hrc]
            refine prob_bind_congr_of_support SignalPqxdh.sampleDRKey96 _ _ fun dk hdk => ?_
            simp only [hRevRun ((rootKey, dk) :: rc), StateT.run_bind, StateT.run_monadLift,
              monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
            refine bind_congr fun kb => ?_
            rw [hndlFinishStartSpkGen_eq_succ C K σH.1 sid hG hdk hSpkLen kb]
            simp [hndlFinishStartSpkSucc]
          have hSyncStep : ∀ dk ∈ support SignalPqxdh.sampleDRKey96, ∀ (kb : SampledSessionKey × Bool),
              DrvTagSyncInv1KeyReal P
                (hndlToDrvState (hndlFinishStartSpkSucc C K σH.1 sid hdr bnd (u, j') spkSk kb).2)
                { base := base_after, randCache := (rootKey, dk) :: lst.randCache } := by
            intro dk hdk kb
            let inst_new : BHModelInst S ℓ :=
              { sid := sid, hdr := hdr, idA := bhIdKeyOf hdr.ikAPk, idB := bhIdKeyOf bnd.ikB,
                spkCoins := bhBytesWord spkSk,
                gs := some (initState (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
                    (bhIdKeyOf hdr.ikAPk) (bhIdKeyOf bnd.ikB)) ℓ
                  (bhBytesWord spkSk)).sendPart kb.1 kb.2) }
            exact hSyncAfter dk hdk
              (hndlToDrvState (hndlFinishStartSpkSucc C K σH.1 sid hdr bnd (u, j') spkSk kb).2)
              (hndlToDrvInst inst_new) rfl rfl
              (by dsimp [hndlToDrvState, hndlFinishStartSpkSucc, inst_new]
                  rw [List.map_append, List.map_singleton]) rfl
          have hL := hRun (bhMkPrefixLazy k b_k σH.1.insts.length) lst.randCache rfl
          have hR := hRun (bhMkPrefixExact k b_k σH.1.insts.length) rc2 hCache
          rw [show { lst with randCache := lst.randCache } = lst from rfl] at hL
          rw [hL, hR]
          simp only [bind_assoc, pure_bind]
          by_cases hSlot : (σH.1.insts.length == k) = true
          · have hLazyDk : ∀ dk ∈ support SignalPqxdh.sampleDRKey96,
                bhMkPrefixLazy k b_k σH.1.insts.length (.drKeyResp dk) (.spkSkResp spkSk) =
                  (do
                    let _ ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                    let k_fresh ← ($ᵗ SampledSessionKey : ProbComp SampledSessionKey)
                    return (k_fresh, b_k)) := by
              intro dk hdk
              rcases lengths_of_mem_support_sampleDRKey96 hdk with ⟨hrk, hck, hpqr⟩
              unfold bhMkPrefixLazy; simp [hrk, hck, hpqr, hSpkLen, hSlot]
            have hExactDk : ∀ dk : SignalPqxdh.DRKey,
                bhMkPrefixExact k b_k σH.1.insts.length (.drKeyResp dk) (.spkSkResp spkSk) =
                  (do
                    let ac ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                    return (bhKeySOf dk ac, b_k)) := by
              intro dk; unfold bhMkPrefixExact; simp [hSlot]
            let cont : SampledSessionKey → ProbComp Bool := fun k_fresh =>
              let p := hndlFinishStartSpkSucc C K σH.1 sid hdr bnd (u, j') spkSk (k_fresh, b_k)
              (((simulateQ (hndlKioImplPrefix initTrack smImpl P C K
                (pqxdhKeyIndTagImpl1KeyHndl false false S P)
                (bhMkPrefixExact k b_k)) (mx p.1)).run (p.2, σH.2 ++ [initTrack k_fresh])).run
                  { base := base_after, randCache := (rootKey, default) :: rc2 }) >>= obs
            let stepRun (mkP : BHDrvPrefixKeyBitGen) (kb : SampledSessionKey × Bool)
                (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)) : ProbComp Bool :=
              let p := hndlFinishStartSpkSucc C K σH.1 sid hdr bnd (u, j') spkSk kb
              (((simulateQ (hndlKioImplPrefix initTrack smImpl P C K
                (pqxdhKeyIndTagImpl1KeyHndl false false S P) mkP) (mx p.1)).run
                  (p.2, σH.2 ++ [initTrack kb.1])).run
                  { base := base_after, randCache := rc }) >>= obs
            have hL_step : ∀ dk ∈ support SignalPqxdh.sampleDRKey96,
                𝒟[bhMkPrefixLazy k b_k σH.1.insts.length (.drKeyResp dk) (.spkSkResp spkSk) >>=
                  fun kb => stepRun (bhMkPrefixLazy k b_k) kb ((rootKey, dk) :: lst.randCache)] =
                𝒟[($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= cont] := by
              intro dk hdk; rw [hLazyDk dk hdk]
              simp only [bind_assoc, pure_bind, OracleComp.evalDist_bind_const]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun k_fresh _ => ?_
              exact ih _ _ { base := base_after, randCache := (rootKey, dk) :: lst.randCache }
                ((rootKey, default) :: rc2) (hSyncStep dk hdk (k_fresh, b_k)) (by simp [hCache])
            have hLHS :
                𝒟[SignalPqxdh.sampleDRKey96 >>= fun dk =>
                  bhMkPrefixLazy k b_k σH.1.insts.length (.drKeyResp dk) (.spkSkResp spkSk) >>=
                  fun kb => stepRun (bhMkPrefixLazy k b_k) kb ((rootKey, dk) :: lst.randCache)] =
                𝒟[($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= cont] := by
              rw [OracleComp.evalDist_bind_congr_of_support _ _ _ hL_step,
                OracleComp.evalDist_bind_const]
            have hR_step : ∀ dk ∈ support SignalPqxdh.sampleDRKey96,
                𝒟[bhMkPrefixExact k b_k σH.1.insts.length (.drKeyResp dk) (.spkSkResp spkSk) >>=
                  fun kb => stepRun (bhMkPrefixExact k b_k) kb ((rootKey, dk) :: rc2)] =
                𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ac => cont (bhKeySOf dk ac)] := by
              intro dk hdk; rw [hExactDk dk]; simp only [bind_assoc, pure_bind]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ac _ => ?_
              let p := hndlFinishStartSpkSucc C K σH.1 sid hdr bnd (u, j') spkSk (bhKeySOf dk ac, b_k)
              have h1 := ih p.1 (p.2, σH.2 ++ [initTrack (bhKeySOf dk ac)])
                { base := base_after, randCache := (rootKey, dk) :: lst.randCache }
                ((rootKey, dk) :: rc2) (hSyncStep dk hdk _) (by simp [hCache])
              have h2 := ih p.1 (p.2, σH.2 ++ [initTrack (bhKeySOf dk ac)])
                { base := base_after, randCache := (rootKey, dk) :: lst.randCache }
                ((rootKey, default) :: rc2) (hSyncStep dk hdk _) (by simp [hCache])
              exact h1.symm.trans h2
            change 𝒟[SignalPqxdh.sampleDRKey96 >>= fun dk =>
                bhMkPrefixLazy k b_k σH.1.insts.length (.drKeyResp dk) (.spkSkResp spkSk) >>=
                fun kb => stepRun (bhMkPrefixLazy k b_k) kb ((rootKey, dk) :: lst.randCache)] =
              𝒟[SignalPqxdh.sampleDRKey96 >>= fun dk =>
                bhMkPrefixExact k b_k σH.1.insts.length (.drKeyResp dk) (.spkSkResp spkSk) >>=
                fun kb => stepRun (bhMkPrefixExact k b_k) kb ((rootKey, dk) :: rc2)]
            rw [hLHS, OracleComp.evalDist_bind_congr_of_support _ _ _ hR_step]
            have hKeySOf : bhKeySOf = keySOf := rfl
            change 𝒟[($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= cont] =
              𝒟[SignalPqxdh.sampleDRKey96 >>= fun dk =>
                ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ac => cont (bhKeySOf dk ac)]
            rw [hKeySOf]
            have hAssoc :
                (SignalPqxdh.sampleDRKey96 >>= fun dk =>
                  ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ac => cont (keySOf dk ac)) =
                ((do
                  let dk ← SignalPqxdh.sampleDRKey96
                  let ac ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                  return keySOf dk ac) >>= cont) := by
              simp only [bind_assoc, pure_bind]
            rw [hAssoc, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
              evalDist_sampleDRKey96_keySOf_eq_select_keyS, bind_pure]
          · have hSlotF : (σH.1.insts.length == k) = false := Bool.eq_false_iff.mpr hSlot
            have hEqNotSlot : ∀ dk : SignalPqxdh.DRKey,
                bhMkPrefixLazy k b_k σH.1.insts.length (.drKeyResp dk) (.spkSkResp spkSk) =
                  bhMkPrefixExact k b_k σH.1.insts.length (.drKeyResp dk) (.spkSkResp spkSk) := by
              intro dk; unfold bhMkPrefixLazy bhMkPrefixExact; simp [hSlotF]
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dk hdk => ?_
            rw [hEqNotSlot dk]
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun kb _ => ?_
            exact ih _ _ { base := base_after, randCache := (rootKey, dk) :: lst.randCache }
              ((rootKey, dk) :: rc2) (hSyncStep dk hdk kb) (by simp [hCache])
    · dsimp only [hndlKioImplPrefix, hndlKioImplGen, hndlKioSm, StateT.run_mk]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨sr, σH'⟩ hSm => ?_
      exact ih (bhUnpackSmResp sq sr) σH' lst rc2
        (bhE2EStepLocalSmTracked_preserves_tagSync_hndl initTrack smImpl P i sq σH lst hSync hSm)
        hCache

private def bhNormSigPkGenH (P : SignalPqxdh.Primitives) : SignalPqxdh.Primitives :=
  { P with sigPkGen := P.x25519Base }

private theorem pqxdhKeyIndImpl1KeyHndl_normSigPkGen
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives) :
    pqxdhKeyIndImpl1KeyHndl S P = pqxdhKeyIndImpl1KeyHndlE2E S (bhNormSigPkGenH P) := by
  have h1 : SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P =
      SignalPqxdh.pqxdhKeyIndImpl1KeyReal S (bhNormSigPkGenH P) := by
    funext q'; cases q' <;> rfl
  have hEq := h1.trans (signalPqxdh_pqxdhKeyIndImpl1KeyReal_eq S (bhNormSigPkGenH P) rfl)
  funext q
  cases q with
  | revealDhSecrets => rfl
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
  | testSession _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ | roQuery _ =>
    dsimp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl1KeyHndlE2E]
    exact congrFun hEq _

private theorem bhHndlE2EDrvImplPrefix_normSigPkGen {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mkP : BHDrvPrefixKeyBitGen) :
    bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT mkP =
      bhHndlE2EDrvImplPrefixWithSessionTracked T ki (bhNormSigPkGenH P) C K qep decT encT mkP := by
  have hOk : bhHndlDrvKiQueryOk (S := S) P = bhHndlDrvKiQueryOk (S := S) (bhNormSigPkGenH P) := by
    funext base kq; cases kq <;> rfl
  funext q; unfold bhHndlE2EDrvImplPrefixWithSessionTracked bhHndlE2EDrvImplGenWithSessionTracked
  simp only [hOk]

/-- Unconditional lazy-vs-exact prefix equivalence for `pqxdhKeyIndImpl1KeyHndl S P` on the
HNDL session-tracked prefix experiments. -/
theorem evalDist_bhHndlPrefixLazyFullExp_eq_Exact {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (b_k : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    𝒟[bhHndlPrefixLazyFullExpWithSessionTracked T S (pqxdhKeyIndImpl1KeyHndl S P) P C K qep
        decT encT k b_k B] =
      𝒟[bhHndlPrefixExactFullExpWithSessionTracked T S (pqxdhKeyIndImpl1KeyHndl S P) P C K qep
        decT encT k b_k B] := by
  have hObs : bhHndlComposedPostObsSessionTracked (τ := τ) (S := S) (ℓ := ℓ) P =
      bhHndlComposedPostObsSessionTracked (bhNormSigPkGenH P) := rfl
  have hL_norm :
      bhHndlPrefixLazyFullExpWithSessionTracked T S (pqxdhKeyIndImpl1KeyHndl S P) P C K qep
          decT encT k b_k B =
        bhHndlPrefixLazyFullExpWithSessionTracked T S
          (pqxdhKeyIndImpl1KeyHndlE2E S (bhNormSigPkGenH P)) (bhNormSigPkGenH P) C K qep
          decT encT k b_k B := by
    unfold bhHndlPrefixLazyFullExpWithSessionTracked
    rw [pqxdhKeyIndImpl1KeyHndl_normSigPkGen, bhHndlE2EDrvImplPrefix_normSigPkGen, hObs]
  have hR_norm :
      bhHndlPrefixExactFullExpWithSessionTracked T S (pqxdhKeyIndImpl1KeyHndl S P) P C K qep
          decT encT k b_k B =
        bhHndlPrefixExactFullExpWithSessionTracked T S
          (pqxdhKeyIndImpl1KeyHndlE2E S (bhNormSigPkGenH P)) (bhNormSigPkGenH P) C K qep
          decT encT k b_k B := by
    unfold bhHndlPrefixExactFullExpWithSessionTracked
    rw [pqxdhKeyIndImpl1KeyHndl_normSigPkGen, bhHndlE2EDrvImplPrefix_normSigPkGen, hObs]
  rw [hL_norm, hR_norm]
  let P' := bhNormSigPkGenH P
  let smImpl := fun d : BHModelInst S ℓ => oracleImplRSessionTracked T
    (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
      d.idA d.idB) ℓ d.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
  let g : (Bool × (BHE2EDrvState S ℓ × List τ)) → Bool → ProbComp Bool :=
    fun ⟨b', σH⟩ clean =>
      if !clean then $ᵗ Bool
      else return (if bhE2EDrvWon σH.1 true then true
        else if bhE2EDrvWon σH.1 false then false else b')
  let oa_lazy :=
    (simulateQ (hndlKioImplPrefix T.init smImpl P' C K (kioKind S)
      (bhMkPrefixLazy k b_k)) B).run ({}, [])
  let oa_exact :=
    (simulateQ (hndlKioImplPrefix T.init smImpl P' C K (kioKind S)
      (bhMkPrefixExact k b_k)) B).run ({}, [])
  have h1 :
      𝒟[bhHndlPrefixLazyFullExpWithSessionTracked T S (pqxdhKeyIndImpl1KeyHndlE2E S P') P' C K
          qep decT encT k b_k B] =
        𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndImpl1KeyHndlE2E S P')) oa_lazy).run
            (SignalPqxdh.KeyIndState.empty S false) >>= fun (a, st) =>
              g a (allTestedSessionsFreshHndl P' st)] := by
    unfold bhHndlPrefixLazyFullExpWithSessionTracked bhHndlComposedPostObsSessionTracked
      bhHndlComposedPostObs
    have hRun := simulateQ_bhHndlDrvImplPrefix_eq_hndlKio T (pqxdhKeyIndImpl1KeyHndlE2E S P')
      P' C K qep decT encT (bhMkPrefixLazy k b_k) B ({}, [])
      (SignalPqxdh.KeyIndState.empty S false)
    dsimp only at hRun
    rw [hRun, ← simulateQ_hndlKioImplPrefix_kioKind_run]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    rfl
  have h2 := evalDist_simulateQ_pqxdhKeyIndImpl1KeyHndlE2E_false_eq_tagImpl P' oa_lazy g
  have h3 :
      𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndTagImpl1KeyHndl false false S P')) oa_lazy).run
          (KeyInd1KeyLazyState.empty S) >>= fun (a, lst) =>
            g a (allTestedSessionsFreshHndl P' lst.base)] =
        𝒟[(((simulateQ (hndlKioImplPrefix T.init smImpl P' C K
            (pqxdhKeyIndTagImpl1KeyHndl false false S P') (bhMkPrefixLazy k b_k)) B).run ({}, [])).run
              (KeyInd1KeyLazyState.empty S)) >>= fun (a, lst) =>
                g a (allTestedSessionsFreshHndl P' lst.base)] := by
    rw [simulateQ_hndlKioImplPrefix_kioKind_run]
  have h4 := evalDist_hndlKioImplPrefix_tagImpl_Lazy_eq_Exact T.init smImpl P' C K k b_k B
    ({}, []) (KeyInd1KeyLazyState.empty S) (KeyInd1KeyLazyState.empty S).randCache
    (DrvTagSyncInv1KeyReal.empty P') rfl
    (fun (a, lst) => g a (allTestedSessionsFreshHndl P' lst.base)) (fun _ _ _ => rfl)
  have h5 :
      𝒟[(((simulateQ (hndlKioImplPrefix T.init smImpl P' C K
          (pqxdhKeyIndTagImpl1KeyHndl false false S P') (bhMkPrefixExact k b_k)) B).run ({}, [])).run
            (KeyInd1KeyLazyState.empty S)) >>= fun (a, lst) =>
              g a (allTestedSessionsFreshHndl P' lst.base)] =
        𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndTagImpl1KeyHndl false false S P')) oa_exact).run
            (KeyInd1KeyLazyState.empty S) >>= fun (a, lst) =>
              g a (allTestedSessionsFreshHndl P' lst.base)] := by
    rw [simulateQ_hndlKioImplPrefix_kioKind_run]
  have h6 := (evalDist_simulateQ_pqxdhKeyIndImpl1KeyHndlE2E_false_eq_tagImpl P' oa_exact g).symm
  have h7 :
      𝒟[(simulateQ (kioFullImpl (pqxdhKeyIndImpl1KeyHndlE2E S P')) oa_exact).run
          (SignalPqxdh.KeyIndState.empty S false) >>= fun (a, st) =>
            g a (allTestedSessionsFreshHndl P' st)] =
        𝒟[bhHndlPrefixExactFullExpWithSessionTracked T S (pqxdhKeyIndImpl1KeyHndlE2E S P') P' C K
          qep decT encT k b_k B] := by
    unfold bhHndlPrefixExactFullExpWithSessionTracked bhHndlComposedPostObsSessionTracked
      bhHndlComposedPostObs
    have hRun := simulateQ_bhHndlDrvImplPrefix_eq_hndlKio T (pqxdhKeyIndImpl1KeyHndlE2E S P')
      P' C K qep decT encT (bhMkPrefixExact k b_k) B ({}, [])
      (SignalPqxdh.KeyIndState.empty S false)
    dsimp only at hRun
    rw [hRun, ← simulateQ_hndlKioImplPrefix_kioKind_run]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    rfl
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

end HndlPrefixLazy

end Computational.Proofs.Hndl.CompCli.HndlLazy1Key
