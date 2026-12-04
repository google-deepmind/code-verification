/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval  -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.HndlInSec
public import Computational.Proofs.Hndl.CompCli.Defs  -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.Hndl.Pqxdh.Hop4Base
import VCVio.EvalDist.Monad.Basic

/-!
# Active Creation-Order HNDL Game Modes, `M = 0` Case, Hybrid Definitions, & Hop 0 (`ActiveHops0`)

Untrusted, proof-side only (`std3` axioms only). Establishes the entry point of the active
creation-order post-quantum HNDL security proof:

1. **Unified 3-mode real handshake game (`hndlModeImpl`, `hndlModeExp`, §1):**
   Parameterizes the real-HKDF one-key handshake game by `(roMode, allowRevealDh, hybridCheck)` and
   proves exact `ProbComp` equality with:
   - `(false, true, false)` = `SignalPqxdh.Hndl.pqxdhKeyInd1KeyHndlExp` (`KeyInd1KeyHndl`),
   - `(true, false, true)` = `SignalPqxdh.Security.Abstract.pqxdhKeyInd1KeyHybridExp` (`KeyInd1KeyHybrid`),
   - `(true, true, false)` = `Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp` (`CompCli`).
2. **Degenerate `M = 0` zero-advantage theorem (§2):**
   Proves `hndlMode_boolBias_eq_zero_of_M_eq_zero` whenever `activeMSpk S b * activeMSend S b = 0`.
3. **Creation-order hybrid definitions (`H_k` and `F_k`, §3):**
   Defines `activeKemHybridExp` (`0 ≤ k ≤ M`) and `activePrfHybridExp` (`0 ≤ k ≤ M`) directly over
   `ActiveEval.ActiveCoreState S` and `ActiveEval.activeDispatch`.
4. **Hop 0 (`hndlModeExp =ᵈ H_0`, §4):**
   Proves exact lazy-to-eager KEM slot pre-sampling equivalence (`evalDist_hndlModeExp_eq_activeKemHybrid0`)
   under `CryptoWellFormedPrimitivesδ P` (zero error).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.SignalPqxdh (AcceptKeysInput BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey
  HandshakeHdr KeyIndAdversary KeyIndInitiatorEntry KeyIndQuery KeyIndRespEntry KeyIndResponse
  KeyIndState OpkEntry PreKeyBundleInput Primitives PrincipalEntry QueryBudget SessionId Setup
  SpkBundleEntry buildSecrets checkAndMarkKyberBaseKeySeen checkBundleProvenance dhOptNonZero
  encodeEC encodeKEM evalHkdfOrRo findHonestPrincipal isAdvRegistered isGameIdKey isGameOpk
  isGameQuery isGameSpk isHonestUncorruptedPeer isKeyIndInitStillFresh isKeyIndOnlineQuery
  isKeyIndRecvQuery isKeyIndRespStillFresh isKeyIndSendQuery isKeyIndSessionTestable isSpkRevealed
  keyIndPartner keyIndPartnerRandKey? keyIndSpec koskBundleOk koskSenderOk kyberCtLen kyberPkLen
  pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal recordKeyIndResp registerAdvKey resolveSigPk
  runKeyIndInitiate sampleBytes32 sampleCoins32 sampleDRKey96 sampleKemKeyGen sampleRandom64
  sampleScalar32)
open _root_.SignalPqxdh.Hndl (KeyInd1KeyHndl pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake
  pqxdhKeyIndImpl1KeyHndl)
open _root_.SignalPqxdh.Security.Abstract (KeyInd1KeyHybrid pqxdhKeyInd1KeyHybridExp
  pqxdhKeyInd1KeyHybridExpForHandshake)
open Computational.Proofs.GameHop.Advantage (boolBias_eq_zero_of_apply_true_eq_half boolBias_uniformBool)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support evalDistEq_uniformBool_beq)
open Computational.Proofs.Hndl.Pqxdh.Hop4Base (evalDistEq_bind_bind_swap evalDistEq_bind_const)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (length_of_mem_support_sampleBytes32)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMSend activeMSpk)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (ActiveCoreState ActiveInitSess
  ActiveKemSlot ActiveOpk ActivePKeys ActivePrfEntry ActivePrin ActiveRespSess ActiveSpk DhTuple
  activeAcceptCore activeAllTestedClean activeAllTestedCleanMode activeCheckBundleProv
  activeDispatch activeFindHonestPrin activeFindPrfCache activeFirstSlot activeFirstSlotBelow
  activeInitiateCore activeIsAdvReg activeIsHonestUncorrupted activeIsSpkRevealed
  activeKoskBundleOk activeKoskSenderOk activeResolveSigPk genNormalSlotsLean
  genNormalSlotsLean_support)

/-! ## §1. Unified 3-Mode Real Handshake Game -/

/-- Unified 1-key real-HKDF handshake oracle parameterized by `(roMode, allowRevealDh)`:
- `roMode = false`: `.roQuery` returns `.noneResp`; `roMode = true`: `.roQuery` returns `P.hkdfDerive96`.
- `allowRevealDh = true`: `.revealDhSecrets` exposes all X25519 scalars; `false`: returns `.noneResp`. -/
@[expose] def hndlModeImpl (S : Setup) (P : Primitives) (roMode allowRevealDh : Bool) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := fun q =>
  match q with
  | .revealDhSecrets =>
      if allowRevealDh then pqxdhKeyIndImpl false S P .revealDhSecrets else pure .noneResp
  | .roQuery secrets =>
      if roMode then pqxdhKeyIndImpl1KeyReal S P (.roQuery secrets) else pure .noneResp
  | q => pqxdhKeyIndImpl1KeyReal S P q

/-- Post-game freshness check on `KeyIndState S` for `useRo : Bool`. -/
@[expose] def modeCleanSingle {S : Setup} (P : Primitives) (useRo : Bool)
    (st : KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
      !s.tested || isKeyIndInitStillFresh P useRo st.principals st.spkBundles st.respSessions s) &&
  st.respSessions.all (fun r =>
      !r.tested || isKeyIndRespStillFresh P useRo st.principals st.spkBundles st.sessions r)

/-- Post-game freshness check on `KeyIndState S` for `hybridCheck : Bool`. -/
@[expose] def modeAllTestedClean {S : Setup} (P : Primitives) (hybridCheck : Bool)
    (st : KeyIndState S) : Bool :=
  if hybridCheck then modeCleanSingle P true st && modeCleanSingle P false st
  else modeCleanSingle P false st

/-- Unified 3-mode real-HKDF 1-key handshake experiment. -/
@[expose] def hndlModeExp (S : Setup) (P : Primitives) (roMode allowRevealDh hybridCheck : Bool)
    (A : KeyIndAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
    hndlModeImpl S P roMode allowRevealDh
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  if !modeAllTestedClean P hybridCheck finalSt then
    let coin ← $ᵗ Bool
    return coin
  else
    return (b' == secb)

theorem hndlModeImpl_eq_keyInd1KeyHndl (S : Setup) (P : Primitives) :
    hndlModeImpl S P false true = pqxdhKeyIndImpl1KeyHndl S P := by
  funext q
  cases q <;> rfl

theorem hndlModeExp_eq_keyInd1KeyHndl (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    hndlModeExp S P false true false A = pqxdhKeyInd1KeyHndlExp S P A := by
  unfold hndlModeExp pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake
  rw [hndlModeImpl_eq_keyInd1KeyHndl]
  rfl

theorem hndlModeImpl_eq_keyInd1KeyReal (S : Setup) (P : Primitives) :
    hndlModeImpl S P true false = pqxdhKeyIndImpl1KeyReal S P := by
  funext q
  cases q <;> rfl

theorem hndlModeExp_eq_keyInd1KeyHybrid (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    hndlModeExp S P true false true A = pqxdhKeyInd1KeyHybridExp S P A := by
  unfold hndlModeExp pqxdhKeyInd1KeyHybridExp pqxdhKeyInd1KeyHybridExpForHandshake
  rw [hndlModeImpl_eq_keyInd1KeyReal]
  rfl

theorem hndlModeImpl_eq_compCliHndl (S : Setup) (P : Primitives) :
    hndlModeImpl S P true true =
      Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P := by
  funext q
  cases q <;> rfl

theorem hndlModeExp_eq_compCliHndl (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    hndlModeExp S P true true false A =
      Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp S P A := by
  unfold hndlModeExp Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp
    Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExpForHandshake
  rw [hndlModeImpl_eq_compCliHndl]
  rfl

/-! ## §2. Degenerate `M = 0` (`activeMSpk S b * activeMSend S b = 0`) Zero-Advantage Proof -/

private def anyTestedState {S : Setup} (st : KeyIndState S) : Bool :=
  st.sessions.any (·.tested) || st.respSessions.any (·.tested)

private def noPqHonestInv {S : Setup} (st : KeyIndState S) : Prop :=
  st.spkBundles = [] ∧ ∀ s ∈ st.sessions, s.pqspkHonest = false

private def degInv {S : Setup} (noSpk noSend : Bool) (st : KeyIndState S) : Prop :=
  (noSpk = true → noPqHonestInv st) ∧ (noSend = true → st.sessions = [])

private def isKeyIndSpkQuery {S : Setup} : (Nat ⊕ KeyIndQuery S) → Prop
  | .inr (.genSPK _ _) => True
  | _ => False

private instance {S : Setup} : DecidablePred (@isKeyIndSpkQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isKeyIndSpkQuery]; infer_instance
  · cases q <;> simp only [isKeyIndSpkQuery] <;> infer_instance

private theorem modeAllTestedClean_eq_false_of_anyTested {S : Setup} (P : Primitives)
    (hybridCheck noSpk noSend : Bool) (hOne : noSpk = true ∨ noSend = true)
    {st : KeyIndState S} (hInv : degInv noSpk noSend st)
    (hT : anyTestedState st = true) :
    modeAllTestedClean P hybridCheck st = false := by
  have hFalse : modeCleanSingle P false st = false := by
    unfold anyTestedState at hT
    rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hT
    unfold modeCleanSingle
    rcases hOne with rfl | rfl
    · obtain ⟨hSpkNil, hNoPq⟩ := hInv.1 rfl
      rcases hT with ⟨s, hs, hst⟩ | ⟨r, hr, hrt⟩
      · have hNotAll : st.sessions.all (fun s =>
            !s.tested || isKeyIndInitStillFresh P false st.principals st.spkBundles
              st.respSessions s) = false := by
          rw [List.all_eq_false]
          refine ⟨s, hs, ?_⟩
          simp [hst, isKeyIndInitStillFresh, SignalPqxdh.keyIndInitCorruptionClause, hNoPq s hs]
        simp [hNotAll]
      · have hNotAll : st.respSessions.all (fun r =>
            !r.tested || isKeyIndRespStillFresh P false st.principals st.spkBundles
              st.sessions r) = false := by
          rw [List.all_eq_false]
          refine ⟨r, hr, ?_⟩
          simp only [hrt, Bool.not_true, Bool.false_or, isKeyIndRespStillFresh]
          cases hAny : st.sessions.any fun s => keyIndPartner P s r with
          | false => simp
          | true =>
              rcases List.any_eq_true.mp hAny with ⟨s, hs, hPart⟩
              have hS : st.sessions.all (fun s =>
                  !keyIndPartner P s r ||
                    (!s.revealed &&
                      SignalPqxdh.keyIndInitCorruptionClause P false st.principals st.spkBundles s)) = false := by
                rw [List.all_eq_false]
                exact ⟨s, hs, by simp [hPart, SignalPqxdh.keyIndInitCorruptionClause, hNoPq s hs]⟩
              simp [hS]
        simp [hNotAll]
    · have hSessNil := hInv.2 rfl
      rcases hT with ⟨s, hs, _⟩ | ⟨r, hr, hrt⟩
      · simp [hSessNil] at hs
      · have hNotAll : st.respSessions.all (fun r =>
            !r.tested || isKeyIndRespStillFresh P false st.principals st.spkBundles
              st.sessions r) = false := by
          rw [List.all_eq_false]
          refine ⟨r, hr, ?_⟩
          simp [hrt, isKeyIndRespStillFresh, hSessNil]
        simp [hNotAll]
  unfold modeAllTestedClean
  cases hybridCheck <;> simp [hFalse]

private theorem recordKeyIndResp_preserves {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) (st : KeyIndState S) (p : Unit × KeyIndState S)
    (hp : p ∈ support ((recordKeyIndResp S P r).run st)) :
    p.2.principals = st.principals ∧ p.2.spkBundles = st.spkBundles ∧
    p.2.opkEntries = st.opkEntries ∧ p.2.advKeys = st.advKeys ∧
    p.2.sessions = st.sessions ∧
    (anyTestedState st = true → anyTestedState p.2 = true) := by
  simp only [recordKeyIndResp, StateT.run_bind, StateT.run_get, pure_bind] at hp
  split at hp
  · simp only [StateT.run_set, mem_support_pure_iff] at hp
    subst hp
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun hT => by
      simp only [anyTestedState, List.any_cons, Bool.or_eq_true] at hT ⊢
      rcases hT with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]⟩
  · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc,
      pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun hT => by
      simp only [anyTestedState, List.any_cons, Bool.or_eq_true] at hT ⊢
      rcases hT with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]⟩

private theorem recordKeyIndResp_secb_indep {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) (st : KeyIndState S) (sb : Bool) :
    (recordKeyIndResp S P r).run { st with secb := sb } =
      ((recordKeyIndResp S P r).run st >>= fun p => pure (p.1, { p.2 with secb := sb })) := by
  simp only [recordKeyIndResp, StateT.run_bind, StateT.run_get, pure_bind]
  cases st.sessions.find? (fun s => keyIndPartner P s r) with
  | some s => simp [StateT.run_set]
  | none =>
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        bind_assoc, pure_bind]

private theorem runKeyIndInitiate_preserves {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (st : KeyIndState S)
    (p : KeyIndResponse × KeyIndState S)
    (hp : p ∈ support ((runKeyIndInitiate false S P sid u bu).run st)) :
    (anyTestedState st = true → anyTestedState p.2 = true) ∧
    (noPqHonestInv st → noPqHonestInv p.2) := by
  simp only [runKeyIndInitiate, StateT.run_bind, StateT.run_get, pure_bind] at hp
  split at hp
  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩
  · split at hp
    · split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
          mem_support_bind_iff] at hp
        rcases hp with ⟨ekASk, _, kemCoins, _, hp⟩
        split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩
        · split at hp
          · simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
              StateT.run_monadLift, monadLift_self, pure_bind] at hp
            have hProv : ∀ (hSpkNil : st.spkBundles = []),
                (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.2 = false := by
              intro hSpkNil; unfold checkBundleProvenance; rw [hSpkNil]
              cases findHonestPrincipal P st.principals bu.ikB <;> rfl
            split at hp
            · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hp
              split at hp <;>
                (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                 refine ⟨fun hT => by
                   simp only [anyTestedState, List.any_cons, Bool.or_eq_true] at hT ⊢
                   rcases hT with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr h],
                   fun ⟨h1, h2⟩ => ⟨h1, fun s hs => ?_⟩⟩
                 rcases List.mem_cons.mp hs with rfl | hs'
                 · exact hProv h1
                 · exact h2 s hs')
            · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                bind_assoc, pure_bind, mem_support_bind_iff] at hp
              rcases hp with ⟨_, _, hp⟩
              split at hp <;>
                (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                 refine ⟨fun hT => by
                   simp only [anyTestedState, List.any_cons, Bool.or_eq_true] at hT ⊢
                   rcases hT with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr h],
                   fun ⟨h1, h2⟩ => ⟨h1, fun s hs => ?_⟩⟩
                 rcases List.mem_cons.mp hs with rfl | hs'
                 · exact hProv h1
                 · exact h2 s hs')
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩

private theorem hndlModeImpl_step_preserves {S : Setup} (P : Primitives)
    (roMode allowRevealDh : Bool) (q : KeyIndQuery S) (st : KeyIndState S)
    (p : KeyIndResponse × KeyIndState S)
    (hp : p ∈ support ((hndlModeImpl S P roMode allowRevealDh q).run st)) :
    (anyTestedState st = true → anyTestedState p.2 = true) ∧
    (noPqHonestInv st → (∀ u j, q ≠ .genSPK u j) → noPqHonestInv p.2) ∧
    (st.sessions = [] → (∀ u i bu, q ≠ .initiateOPK u i bu) →
      (∀ u i bu, q ≠ .initiateNoOPK u i bu) → p.2.sessions = []) := by
  have hMapT : ∀ (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
      (hf : ∀ s, s.tested = true → (f s).tested = true) (xs : List (KeyIndInitiatorEntry S)),
      xs.any (·.tested) = true → (xs.map f).any (·.tested) = true := by
    intro f hf xs hx
    rcases List.any_eq_true.mp hx with ⟨s, hs, ht⟩
    exact List.any_eq_true.mpr ⟨f s, List.mem_map.mpr ⟨s, hs, rfl⟩, hf s ht⟩
  have hMapTR : ∀ (f : KeyIndRespEntry S → KeyIndRespEntry S)
      (hf : ∀ r, r.tested = true → (f r).tested = true) (xs : List (KeyIndRespEntry S)),
      xs.any (·.tested) = true → (xs.map f).any (·.tested) = true := by
    intro f hf xs hx
    rcases List.any_eq_true.mp hx with ⟨r, hr, ht⟩
    exact List.any_eq_true.mpr ⟨f r, List.mem_map.mpr ⟨r, hr, rfl⟩, hf r ht⟩
  cases q with
  | initPrin u =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, StateT.run_bind, StateT.run_get,
        pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨_, _, rfl⟩
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
  | corruptIK u =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
  | genSPK u j =>
      refine ⟨?_, fun _ hNe => absurd rfl (hNe u j), ?_⟩
      · simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
          StateT.run_get, pure_bind] at hp
        split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact id
        · split at hp
          · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff,
              mem_support_pure_iff] at hp
            rcases hp with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact id
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact id
      · intro hNil _ _
        simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
          StateT.run_get, pure_bind] at hp
        split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hNil
        · split at hp
          · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff,
              mem_support_pure_iff] at hp
            rcases hp with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact hNil
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hNil
  | genOPK u j l =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨_, _, rfl⟩
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
  | initiateOPK u i bu =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun _ hNe _ => absurd rfl (hNe u i bu)⟩
      · obtain ⟨h1, h2⟩ := runKeyIndInitiate_preserves P (.sendOPK u i) u bu st p hp
        exact ⟨h1, fun h _ => h2 h, fun _ hNe _ => absurd rfl (hNe u i bu)⟩
  | initiateNoOPK u i bu =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun _ _ hNe => absurd rfl (hNe u i bu)⟩
      · obtain ⟨h1, h2⟩ := runKeyIndInitiate_preserves P (.sendNoOPK u i) u bu st p hp
        exact ⟨h1, fun h _ => h2 h, fun _ _ hNe => absurd rfl (hNe u i bu)⟩
  | acceptOPK k j o hdr =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
          exact ⟨id, fun h _ => h, fun h _ _ => h⟩
        · split at hp
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
            exact ⟨id, fun h _ => h, fun h _ _ => h⟩
          · split at hp
            · split at hp
              · split at hp
                · split at hp
                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                    exact ⟨id, fun h _ => h, fun h _ _ => h⟩
                  · split at hp
                    · split at hp
                      · simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                          StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind,
                          mem_support_bind_iff] at hp
                        rcases hp with ⟨qRec, hRec, hp⟩
                        obtain ⟨_, hSpk, _, _, hSess, hT⟩ := recordKeyIndResp_preserves P _ _ qRec hRec
                        split at hp <;>
                          (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                           exact ⟨hT, fun ⟨h1, h2⟩ _ => ⟨hSpk ▸ h1, hSess ▸ h2⟩,
                             fun h _ _ => hSess ▸ h⟩)
                      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
                    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                      exact ⟨id, fun h _ => h, fun h _ _ => h⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                  exact ⟨id, fun h _ => h, fun h _ _ => h⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                exact ⟨id, fun h _ => h, fun h _ _ => h⟩
            · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
              exact ⟨id, fun h _ => h, fun h _ _ => h⟩
  | acceptNoOPK k j l hdr =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
          exact ⟨id, fun h _ => h, fun h _ _ => h⟩
        · split at hp
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
            exact ⟨id, fun h _ => h, fun h _ _ => h⟩
          · split at hp
            · split at hp
              · split at hp
                · split at hp
                  · simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                      StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind,
                      mem_support_bind_iff] at hp
                    rcases hp with ⟨qRec, hRec, hp⟩
                    obtain ⟨_, hSpk, _, _, hSess, hT⟩ := recordKeyIndResp_preserves P _ _ qRec hRec
                    split at hp <;>
                      (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                       exact ⟨hT, fun ⟨h1, h2⟩ _ => ⟨hSpk ▸ h1, hSess ▸ h2⟩,
                         fun h _ _ => hSess ▸ h⟩)
                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                    exact ⟨id, fun h _ => h, fun h _ _ => h⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                  exact ⟨id, fun h _ => h, fun h _ _ => h⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                exact ⟨id, fun h _ => h, fun h _ _ => h⟩
            · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
              exact ⟨id, fun h _ => h, fun h _ _ => h⟩
  | revealSessionKey sid =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
          exact ⟨id, fun h _ => h, fun h _ _ => h⟩
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp; subst hp
          refine ⟨fun hT => ?_, fun ⟨h1, h2⟩ _ => ⟨h1, fun s hs => ?_⟩, fun hNil _ _ => by simp [hNil]⟩
          · simp only [anyTestedState, Bool.or_eq_true] at hT ⊢
            rcases hT with hL | hR
            · exact Or.inl (hMapT _ (fun s ht => by split_ifs <;> simpa using ht) _ hL)
            · exact Or.inr hR
          · rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            split_ifs <;> exact h2 s0 hs0
      · split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
          exact ⟨id, fun h _ => h, fun h _ _ => h⟩
        · split at hp
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
            exact ⟨id, fun h _ => h, fun h _ _ => h⟩
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hp; subst hp
            refine ⟨fun hT => ?_, fun h _ => h, fun h _ _ => h⟩
            simp only [anyTestedState, Bool.or_eq_true] at hT ⊢
            rcases hT with hL | hR
            · exact Or.inl hL
            · exact Or.inr (hMapTR _ (fun r ht => by split_ifs <;> simpa using ht) _ hR)
  | testSession sid =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · split at hp
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp; subst hp
          refine ⟨fun hT => ?_, fun ⟨h1, h2⟩ _ => ⟨h1, fun s hs => ?_⟩, fun hNil _ _ => by simp [hNil]⟩
          · simp only [anyTestedState, Bool.or_eq_true] at hT ⊢
            rcases hT with hL | hR
            · exact Or.inl (hMapT _ (fun s ht => by split_ifs <;> simp [ht]) _ hL)
            · exact Or.inr hR
          · rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            split_ifs <;> exact h2 s0 hs0
        · split at hp
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
            exact ⟨id, fun h _ => h, fun h _ _ => h⟩
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hp; subst hp
            refine ⟨fun hT => ?_, fun h _ => h, fun h _ _ => h⟩
            simp only [anyTestedState, Bool.or_eq_true] at hT ⊢
            rcases hT with hL | hR
            · exact Or.inl hL
            · exact Or.inr (hMapTR _ (fun r ht => by split_ifs <;> simp [ht]) _ hR)
  | revealSpkSk u j =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun ⟨h1, h2⟩ _ => ⟨by simp [h1], h2⟩, fun h _ _ => h⟩
  | registerKey sk =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
  | roQuery secrets =>
      cases roMode with
      | false =>
          simp only [hndlModeImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hp; subst hp
          exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      | true =>
          simp only [hndlModeImpl, ↓reduceIte, pqxdhKeyIndImpl1KeyReal, evalHkdfOrRo,
            Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
            monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp; subst hp
          exact ⟨id, fun h _ => h, fun h _ _ => h⟩
  | revealDhSecrets =>
      cases allowRevealDh with
      | false =>
          simp only [hndlModeImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hp; subst hp
          exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      | true =>
          simp only [hndlModeImpl, ↓reduceIte, pqxdhKeyIndImpl, Bool.false_eq_true, StateT.run_bind,
            StateT.run_get, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; subst hp
          exact ⟨id, fun h _ => h, fun h _ _ => h⟩

private theorem runKeyIndInitiate_secb_indep {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput)
    (st : KeyIndState S) (sb : Bool) :
    (runKeyIndInitiate false S P sid u bu).run { st with secb := sb } =
      ((runKeyIndInitiate false S P sid u bu).run st >>= fun p => pure (p.1, { p.2 with secb := sb })) := by
  simp only [runKeyIndInitiate, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · simp [StateT.run_pure]
  · cases st.principals.find? fun x => x.1 == u.val with
    | none => simp [StateT.run_pure]
    | some _ =>
        dsimp only
        split
        · simp [StateT.run_pure]
        · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
          congr 1; funext ekASk; congr 1; funext kemCoins
          split
          · simp [StateT.run_pure]
          · cases P.kemEncaps bu.pqspkB kemCoins with
            | none => simp [StateT.run_pure]
            | some _ =>
                dsimp only
                simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                  StateT.run_monadLift, monadLift_self, pure_bind]
                cases keyIndPartnerRandKey? P st.respSessions _ with
                | none =>
                    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                      StateT.run_set, bind_assoc, pure_bind]
                    congr 1; funext dk
                    cases findHonestPrincipal P st.principals bu.ikB <;>
                      simp only [StateT.run_pure, pure_bind]
                | some _ =>
                    simp only [StateT.run_bind, StateT.run_set, pure_bind]
                    cases findHonestPrincipal P st.principals bu.ikB <;>
                      simp only [StateT.run_pure, pure_bind]

private theorem hndlModeImpl_secb_indep {S : Setup} (P : Primitives)
    (roMode allowRevealDh : Bool) (q : KeyIndQuery S) (hNe : ∀ sid, q ≠ .testSession sid)
    (st : KeyIndState S) (sb : Bool) :
    (hndlModeImpl S P roMode allowRevealDh q).run { st with secb := sb } =
      ((hndlModeImpl S P roMode allowRevealDh q).run st >>= fun p => pure (p.1, { p.2 with secb := sb })) := by
  cases q with
  | initPrin u =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, StateT.run_bind, StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure, pure_bind]
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind]
  | corruptIK u =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      cases st.principals.find? fun x => x.1 == u.val <;>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
  | genSPK u j =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure, pure_bind]
      · cases st.principals.find? fun x => x.1 == u.val with
        | none => simp only [StateT.run_pure, pure_bind]
        | some _ =>
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind]
  | genOPK u j o =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure, pure_bind]
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind]
  | initiateOPK u i bu =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure, pure_bind]
      · exact runKeyIndInitiate_secb_indep P (.sendOPK u i) u bu st sb
  | initiateNoOPK u i bu =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure, pure_bind]
      · exact runKeyIndInitiate_secb_indep P (.sendNoOPK u i) u bu st sb
  | acceptOPK k j o hdr =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure, pure_bind]
      · split
        · simp only [StateT.run_pure, pure_bind]
        · split
          · simp only [StateT.run_pure, pure_bind]
          · cases st.principals.find? fun x => x.1 == k.val with
            | none => simp only [StateT.run_pure, pure_bind]
            | some uPair =>
                cases st.spkBundles.find? fun x => x.1 == (k.val, j.val) with
                | none => simp only [StateT.run_pure, pure_bind]
                | some bPair =>
                    cases st.opkEntries.find? fun x => x.1 == (k.val, j.val, o.val) with
                    | none => simp only [StateT.run_pure, pure_bind]
                    | some oPair =>
                        dsimp only
                        split
                        · simp only [StateT.run_pure, pure_bind]
                        · cases SignalPqxdh.Model.acceptKeys P _ with
                          | none => simp only [StateT.run_pure, pure_bind]
                          | some _ =>
                              cases P.kemDecaps bPair.2.pqspkSk hdr.kemCt with
                              | none => simp only [StateT.run_pure, pure_bind]
                              | some ss =>
                                  dsimp only
                                  simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte,
                                    StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                    StateT.run_set, bind_assoc, pure_bind]
                                  let st1 : KeyIndState S := { st with
                                    opkEntries := st.opkEntries.map fun (idx, e) =>
                                      if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true })
                                      else (idx, e),
                                    usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK,
                                    seenKyberBaseKeys :=
                                      (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId
                                        hdr.spkId hdr.ekAPk).2 }
                                  let dk := P.hkdfDerive96 (buildSecrets (P.x25519 bPair.2.spkSk hdr.ikAPk)
                                    (P.x25519 uPair.2.secIKA0 hdr.ekAPk) (P.x25519 bPair.2.spkSk hdr.ekAPk)
                                    (some (P.x25519 oPair.2.opkSk hdr.ekAPk)) ss)
                                  let ent : KeyIndRespEntry S :=
                                    { sid := .recvOPK k j o, respIkPk := uPair.2.ikAPk,
                                      spkPk := bPair.2.spkPk, opkPk? := some oPair.2.opkPk,
                                      pqspkPk := bPair.2.pqspkPk, hdr := hdr,
                                      senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
                                      drKeyReal := dk, drKeyRand := dk }
                                  have hRec := recordKeyIndResp_secb_indep P ent st1 sb
                                  change (recordKeyIndResp S P ent).run { st1 with secb := sb } >>= _ = _
                                  rw [hRec]
                                  simp only [bind_assoc, pure_bind]
                                  congr 1; funext p
                                  cases findHonestPrincipal P st.principals hdr.ikAPk <;>
                                    simp only [StateT.run_pure, pure_bind]
  | acceptNoOPK k j l hdr =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure, pure_bind]
      · split
        · simp only [StateT.run_pure, pure_bind]
        · split
          · simp only [StateT.run_pure, pure_bind]
          · cases st.principals.find? fun x => x.1 == k.val with
            | none => simp only [StateT.run_pure, pure_bind]
            | some uPair =>
                cases st.spkBundles.find? fun x => x.1 == (k.val, j.val) with
                | none => simp only [StateT.run_pure, pure_bind]
                | some bPair =>
                    dsimp only
                    cases SignalPqxdh.Model.acceptKeys P _ with
                    | none => simp only [StateT.run_pure, pure_bind]
                    | some _ =>
                        cases P.kemDecaps bPair.2.pqspkSk hdr.kemCt with
                        | none => simp only [StateT.run_pure, pure_bind]
                        | some ss =>
                            dsimp only
                            simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                              StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc,
                              pure_bind]
                            let st1 : KeyIndState S := { st with
                              usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK,
                              seenKyberBaseKeys :=
                                (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId
                                  hdr.spkId hdr.ekAPk).2 }
                            let dk := P.hkdfDerive96 (buildSecrets (P.x25519 bPair.2.spkSk hdr.ikAPk)
                              (P.x25519 uPair.2.secIKA0 hdr.ekAPk) (P.x25519 bPair.2.spkSk hdr.ekAPk)
                              none ss)
                            let ent : KeyIndRespEntry S :=
                              { sid := .recvNoOPK k j l, respIkPk := uPair.2.ikAPk,
                                spkPk := bPair.2.spkPk, opkPk? := none,
                                pqspkPk := bPair.2.pqspkPk, hdr := hdr,
                                senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
                                drKeyReal := dk, drKeyRand := dk }
                            have hRec := recordKeyIndResp_secb_indep P ent st1 sb
                            change (recordKeyIndResp S P ent).run { st1 with secb := sb } >>= _ = _
                            rw [hRec]
                            simp only [bind_assoc, pure_bind]
                            congr 1; funext p
                            cases findHonestPrincipal P st.principals hdr.ikAPk <;>
                              simp only [StateT.run_pure, pure_bind]
  | testSession sid => exact absurd rfl (hNe sid)
  | revealSessionKey sid =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      cases st.sessions.find? fun s => s.sid == sid with
      | some e =>
          cases he : e.tested <;>
            simp only [he, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind]
      | none =>
          cases st.respSessions.find? fun r => r.sid == sid with
          | none => simp only [StateT.run_pure, pure_bind]
          | some r =>
              cases hr : r.tested <;>
                simp only [hr, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                  StateT.run_pure, pure_bind]
  | revealSpkSk u j =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      cases st.spkBundles.find? fun x => x.1 == (u.val, j.val) <;>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
  | registerKey sk =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      cases registerAdvKey P st.advKeys sk <;>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
  | roQuery secrets =>
      cases roMode with
      | false => simp only [hndlModeImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      | true =>
          simp only [hndlModeImpl, ↓reduceIte, pqxdhKeyIndImpl1KeyReal, evalHkdfOrRo,
            Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
            monadLift_self, StateT.run_set, StateT.run_pure, pure_bind]
  | revealDhSecrets =>
      cases allowRevealDh with
      | false => simp only [hndlModeImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      | true =>
          simp only [hndlModeImpl, ↓reduceIte, pqxdhKeyIndImpl, Bool.false_eq_true, StateT.run_bind,
            StateT.run_get, StateT.run_pure, pure_bind]

private def modeOutcome (S : Setup) (P : Primitives) (roMode allowRevealDh hybridCheck : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : KeyIndState S) : ProbComp (Option Bool) :=
  (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      hndlModeImpl S P roMode allowRevealDh) oa).run st >>= fun (b', finalSt) =>
    if modeAllTestedClean P hybridCheck finalSt then pure (some b') else pure none

private theorem modeOutcome_eq_pure_none_of_anyTested {S : Setup} (P : Primitives)
    (roMode allowRevealDh hybridCheck noSpk noSend : Bool) (hOne : noSpk = true ∨ noSend = true)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ (st : KeyIndState S),
      degInv noSpk noSend st →
      anyTestedState st = true →
      (noSpk = true → oa.IsQueryBoundP isKeyIndSpkQuery 0) →
      (noSend = true → oa.IsQueryBoundP isKeyIndSendQuery 0) →
      modeOutcome S P roMode allowRevealDh hybridCheck oa st =ᵈ (pure none : ProbComp (Option Bool)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st hInv hT _ _
      simp only [modeOutcome, simulateQ_pure, StateT.run_pure, pure_bind,
        modeAllTestedClean_eq_false_of_anyTested P hybridCheck noSpk noSend hOne hInv hT,
        Bool.false_eq_true, ↓reduceIte]
      rfl
  | query_bind q k ih =>
      intro st hInv hT hSpkB hSendB
      cases q with
      | inl u =>
          unfold modeOutcome
          rw [simulateQ_bind, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, QueryImpl.add_apply_inl,
            QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind]
          refine EvalDistEq.trans (EvalDistEq.bind_right _ fun v => ?_) (evalDistEq_bind_const _ _)
          have hSpk' : noSpk = true → (k v).IsQueryBoundP isKeyIndSpkQuery 0 := fun h => by
            have hb := hSpkB h; rw [isQueryBoundP_query_bind_iff] at hb
            simpa [isKeyIndSpkQuery] using hb.2 v
          have hSend' : noSend = true → (k v).IsQueryBoundP isKeyIndSendQuery 0 := fun h => by
            have hb := hSendB h; rw [isQueryBoundP_query_bind_iff] at hb
            simpa [isKeyIndSendQuery] using hb.2 v
          exact ih v st hInv hT hSpk' hSend'
      | inr kq =>
          unfold modeOutcome
          rw [simulateQ_bind, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, QueryImpl.add_apply_inr,
            StateT.run_bind, bind_assoc]
          refine EvalDistEq.trans (evalDistEq_bind_right_of_mem_support _ fun p hp => ?_)
            (evalDistEq_bind_const _ _)
          obtain ⟨hPresT, hPresSpk, hPresSend⟩ :=
            hndlModeImpl_step_preserves P roMode allowRevealDh kq st p hp
          have hInv' : degInv noSpk noSend p.2 :=
            ⟨fun hNS => hPresSpk (hInv.1 hNS) (fun u j hEq => by
              subst hEq; have hb := hSpkB hNS; rw [isQueryBoundP_query_bind_iff] at hb
              exact absurd (hb.1.resolve_left (by simp [isKeyIndSpkQuery])) (Nat.lt_irrefl 0)),
             fun hNS => hPresSend (hInv.2 hNS)
              (fun u i bu hEq => by
                subst hEq; have hb := hSendB hNS; rw [isQueryBoundP_query_bind_iff] at hb
                exact absurd (hb.1.resolve_left (by simp [isKeyIndSendQuery])) (Nat.lt_irrefl 0))
              (fun u i bu hEq => by
                subst hEq; have hb := hSendB hNS; rw [isQueryBoundP_query_bind_iff] at hb
                exact absurd (hb.1.resolve_left (by simp [isKeyIndSendQuery])) (Nat.lt_irrefl 0))⟩
          have hSpk' : noSpk = true → (k p.1).IsQueryBoundP isKeyIndSpkQuery 0 := fun h => by
            have hb := hSpkB h; rw [isQueryBoundP_query_bind_iff] at hb
            have hNot : ¬ isKeyIndSpkQuery (.inr kq) := fun hQ =>
              absurd (hb.1.resolve_left (not_not.mpr hQ)) (Nat.lt_irrefl 0)
            simpa [hNot] using hb.2 p.1
          have hSend' : noSend = true → (k p.1).IsQueryBoundP isKeyIndSendQuery 0 := fun h => by
            have hb := hSendB h; rw [isQueryBoundP_query_bind_iff] at hb
            have hNot : ¬ isKeyIndSendQuery (.inr kq) := fun hQ =>
              absurd (hb.1.resolve_left (not_not.mpr hQ)) (Nat.lt_irrefl 0)
            simpa [hNot] using hb.2 p.1
          exact ih p.1 p.2 hInv' (hPresT hT) hSpk' hSend'

private theorem modeOutcome_secb_indep {S : Setup} (P : Primitives)
    (roMode allowRevealDh hybridCheck noSpk noSend : Bool) (hOne : noSpk = true ∨ noSend = true)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ (st : KeyIndState S) (sb : Bool),
      degInv noSpk noSend st →
      (noSpk = true → oa.IsQueryBoundP isKeyIndSpkQuery 0) →
      (noSend = true → oa.IsQueryBoundP isKeyIndSendQuery 0) →
      modeOutcome S P roMode allowRevealDh hybridCheck oa { st with secb := sb } =ᵈ
        modeOutcome S P roMode allowRevealDh hybridCheck oa st := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st sb _ _ _
      simp only [modeOutcome, simulateQ_pure, StateT.run_pure, pure_bind, modeAllTestedClean,
        modeCleanSingle]
      rfl
  | query_bind q k ih =>
      intro st sb hInv hSpkB hSendB
      cases q with
      | inl u =>
          unfold modeOutcome
          rw [simulateQ_bind, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, QueryImpl.add_apply_inl,
            QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind]
          refine EvalDistEq.bind_right _ fun v => ?_
          have hSpk' : noSpk = true → (k v).IsQueryBoundP isKeyIndSpkQuery 0 := fun h => by
            have hb := hSpkB h; rw [isQueryBoundP_query_bind_iff] at hb
            simpa [isKeyIndSpkQuery] using hb.2 v
          have hSend' : noSend = true → (k v).IsQueryBoundP isKeyIndSendQuery 0 := fun h => by
            have hb := hSendB h; rw [isQueryBoundP_query_bind_iff] at hb
            simpa [isKeyIndSendQuery] using hb.2 v
          exact ih v st sb hInv hSpk' hSend'
      | inr kq =>
          have hSpk' : ∀ resp, noSpk = true → (k resp).IsQueryBoundP isKeyIndSpkQuery 0 := fun resp h => by
            have hb := hSpkB h; rw [isQueryBoundP_query_bind_iff] at hb
            have hNot : ¬ isKeyIndSpkQuery (.inr kq) := fun hQ =>
              absurd (hb.1.resolve_left (not_not.mpr hQ)) (Nat.lt_irrefl 0)
            simpa [hNot] using hb.2 resp
          have hSend' : ∀ resp, noSend = true → (k resp).IsQueryBoundP isKeyIndSendQuery 0 := fun resp h => by
            have hb := hSendB h; rw [isQueryBoundP_query_bind_iff] at hb
            have hNot : ¬ isKeyIndSendQuery (.inr kq) := fun hQ =>
              absurd (hb.1.resolve_left (not_not.mpr hQ)) (Nat.lt_irrefl 0)
            simpa [hNot] using hb.2 resp
          by_cases hTest : ∃ sid, kq = .testSession sid
          · rcases hTest with ⟨sid, rfl⟩
            unfold modeOutcome
            rw [simulateQ_bind, simulateQ_query]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
              QueryImpl.add_apply_inr, StateT.run_bind, hndlModeImpl, pqxdhKeyIndImpl1KeyReal,
              pqxdhKeyIndImpl, StateT.run_get, pure_bind]
            have hTestEq : isKeyIndSessionTestable { st with secb := sb } sid =
                isKeyIndSessionTestable st sid := rfl
            rw [hTestEq]
            cases hTestable : isKeyIndSessionTestable st sid with
            | false =>
                simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
                exact ih .noneResp st sb hInv (hSpk' .noneResp) (hSend' .noneResp)
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hFindS : st.sessions.find? fun s => s.sid == sid with
                | some e =>
                    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                    have hMemE := List.mem_of_find?_eq_some hFindS
                    have hSidE : (e.sid == sid) = true :=
                      List.find?_some (p := fun (s : KeyIndInitiatorEntry S) => s.sid == sid) hFindS
                    let sessions' := st.sessions.map fun s =>
                      if s.sid == sid then { s with tested := true } else s
                    have hAnyT : anyTestedState { st with sessions := sessions' } = true := by
                      simp only [anyTestedState, Bool.or_eq_true]
                      refine Or.inl (List.any_eq_true.mpr ?_)
                      refine ⟨{ e with tested := true }, List.mem_map.mpr ⟨e, hMemE, by simp [hSidE]⟩, rfl⟩
                    have hInv' : degInv noSpk noSend { st with sessions := sessions' } :=
                      ⟨fun hNS => ⟨(hInv.1 hNS).1, fun s hs => by
                        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
                        split_ifs <;> exact (hInv.1 hNS).2 s0 hs0⟩,
                       fun hNS => by simp [sessions', hInv.2 hNS]⟩
                    have hL := modeOutcome_eq_pure_none_of_anyTested P roMode allowRevealDh
                      hybridCheck noSpk noSend hOne (k (.drKeyResp (if sb then e.drKeyReal else e.drKeyRand)))
                      { st with secb := sb, sessions := sessions' } hInv' hAnyT (hSpk' _) (hSend' _)
                    have hR := modeOutcome_eq_pure_none_of_anyTested P roMode allowRevealDh
                      hybridCheck noSpk noSend hOne (k (.drKeyResp (if st.secb then e.drKeyReal else e.drKeyRand)))
                      { st with sessions := sessions' } hInv' hAnyT (hSpk' _) (hSend' _)
                    exact EvalDistEq.trans hL hR.symm
                | none =>
                    cases hFindR : st.respSessions.find? fun r => r.sid == sid with
                    | none =>
                        simp only [StateT.run_pure, pure_bind]
                        exact ih .noneResp st sb hInv (hSpk' .noneResp) (hSend' .noneResp)
                    | some r =>
                        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                        have hMemR := List.mem_of_find?_eq_some hFindR
                        have hSidR : (r.sid == sid) = true :=
                          List.find?_some (p := fun (r : KeyIndRespEntry S) => r.sid == sid) hFindR
                        let resp' := st.respSessions.map fun x =>
                          if x.sid == sid then { x with tested := true } else x
                        have hAnyT : anyTestedState { st with respSessions := resp' } = true := by
                          simp only [anyTestedState, Bool.or_eq_true]
                          refine Or.inr (List.any_eq_true.mpr ?_)
                          refine ⟨{ r with tested := true }, List.mem_map.mpr ⟨r, hMemR, by simp [hSidR]⟩, rfl⟩
                        have hInv' : degInv noSpk noSend { st with respSessions := resp' } := hInv
                        have hL := modeOutcome_eq_pure_none_of_anyTested P roMode allowRevealDh
                          hybridCheck noSpk noSend hOne (k (.drKeyResp (if sb then r.drKeyReal else r.drKeyRand)))
                          { st with secb := sb, respSessions := resp' } hInv' hAnyT (hSpk' _) (hSend' _)
                        have hR := modeOutcome_eq_pure_none_of_anyTested P roMode allowRevealDh
                          hybridCheck noSpk noSend hOne (k (.drKeyResp (if st.secb then r.drKeyReal else r.drKeyRand)))
                          { st with respSessions := resp' } hInv' hAnyT (hSpk' _) (hSend' _)
                        exact EvalDistEq.trans hL hR.symm
          · have hNe : ∀ sid, kq ≠ .testSession sid := fun sid h => hTest ⟨sid, h⟩
            unfold modeOutcome
            rw [simulateQ_bind, simulateQ_query]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
              QueryImpl.add_apply_inr, StateT.run_bind]
            rw [hndlModeImpl_secb_indep P roMode allowRevealDh kq hNe st sb]
            simp only [bind_assoc, pure_bind]
            refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
            obtain ⟨_, hPresSpk, hPresSend⟩ :=
              hndlModeImpl_step_preserves P roMode allowRevealDh kq st p hp
            have hInv' : degInv noSpk noSend p.2 :=
              ⟨fun hNS => hPresSpk (hInv.1 hNS) (fun u j hEq => by
                subst hEq; have hb := hSpkB hNS; rw [isQueryBoundP_query_bind_iff] at hb
                exact absurd (hb.1.resolve_left (by simp [isKeyIndSpkQuery])) (Nat.lt_irrefl 0)),
               fun hNS => hPresSend (hInv.2 hNS)
                (fun u i bu hEq => by
                  subst hEq; have hb := hSendB hNS; rw [isQueryBoundP_query_bind_iff] at hb
                  exact absurd (hb.1.resolve_left (by simp [isKeyIndSendQuery])) (Nat.lt_irrefl 0))
                (fun u i bu hEq => by
                  subst hEq; have hb := hSendB hNS; rw [isQueryBoundP_query_bind_iff] at hb
                  exact absurd (hb.1.resolve_left (by simp [isKeyIndSendQuery])) (Nat.lt_irrefl 0))⟩
            exact ih p.1 p.2 sb hInv' (hSpk' p.1) (hSend' p.1)

private theorem isQueryBoundP_zero_of_imp {ι : Type} {G : OracleSpec ι} {α : Type}
    {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (hImp : ∀ q, P q → Q q) (oa : OracleComp G α) (hQ : oa.IsQueryBoundP Q 0) :
    oa.IsQueryBoundP P 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff] at hQ ⊢
      have hNotQ : ¬ Q q := fun h => absurd (hQ.1.resolve_left (not_not.mpr h)) (Nat.lt_irrefl 0)
      have hNotP : ¬ P q := fun h => hNotQ (hImp q h)
      refine ⟨Or.inl hNotP, fun r => ?_⟩
      simp only [hNotP, ↓reduceIte]
      exact ih r (by simpa [hNotQ] using hQ.2 r)

private theorem isQueryBoundP_zero_of_false {ι : Type} {G : OracleSpec ι} {α : Type}
    {P : ι → Prop} [DecidablePred P]
    (hFalse : ∀ q, ¬ P q) (oa : OracleComp G α) :
    oa.IsQueryBoundP P 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (hFalse q), fun r => ?_⟩
      simp only [hFalse q, ↓reduceIte]
      exact ih r

/-- **Degenerate `M = 0` zero-advantage theorem:**
whenever `activeMSpk S b * activeMSend S b = 0`, the real 3-mode experiment has bias `0`. -/
theorem hndlMode_boolBias_eq_zero_of_M_eq_zero {S : Setup} {P : Primitives} {b : QueryBudget}
    (roMode allowRevealDh hybridCheck : Bool)
    (hM : activeMSpk S b * activeMSend S b = 0)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[hndlModeExp S P roMode allowRevealDh hybridCheck A.1].boolBias = 0 := by
  have hCase : A.1.run.IsQueryBoundP isKeyIndSpkQuery 0 ∨ A.1.run.IsQueryBoundP isKeyIndSendQuery 0 := by
    rcases Nat.mul_eq_zero.mp hM with hSpk0 | hSend0
    · left
      unfold activeMSpk at hSpk0
      rcases Nat.min_eq_zero_iff.mp hSpk0 with hMin | hProd
      · rcases Nat.min_eq_zero_iff.mp hMin with hOn | hTot
        · exact isQueryBoundP_zero_of_imp (fun q hq => by
            rcases q with _ | kq
            · simp [isKeyIndSpkQuery] at hq
            · cases kq <;> simp [isKeyIndSpkQuery, isKeyIndOnlineQuery] at hq ⊢)
            A.1.run (hOn ▸ A.2.2.2.2.2)
        · exact isQueryBoundP_zero_of_imp (fun q hq => by
            rcases q with _ | kq
            · simp [isKeyIndSpkQuery] at hq
            · simp [isGameQuery])
            A.1.run (hTot ▸ A.2.2.2.2.1)
      · rcases Nat.mul_eq_zero.mp hProd with hId | hRecv
        · exact isQueryBoundP_zero_of_false (fun q hq => by
            rcases q with _ | kq
            · simp [isKeyIndSpkQuery] at hq
            · cases kq with
              | genSPK u _ => exact absurd (Nat.lt_of_lt_of_eq u.isLt hId) (Nat.not_lt_zero _)
              | _ => simp [isKeyIndSpkQuery] at hq) A.1.run
        · exact isQueryBoundP_zero_of_false (fun q hq => by
            rcases q with _ | kq
            · simp [isKeyIndSpkQuery] at hq
            · cases kq with
              | genSPK _ j => exact absurd (Nat.lt_of_lt_of_eq j.isLt hRecv) (Nat.not_lt_zero _)
              | _ => simp [isKeyIndSpkQuery] at hq) A.1.run
    · right
      unfold activeMSend at hSend0
      rcases Nat.min_eq_zero_iff.mp hSend0 with hMin | hNSend
      · rcases Nat.min_eq_zero_iff.mp hMin with hOn | hTot
        · exact isQueryBoundP_zero_of_imp (fun q hq => by
            rcases q with _ | kq
            · simp [isKeyIndSendQuery] at hq
            · cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hq ⊢)
            A.1.run (hOn ▸ A.2.2.2.2.2)
        · exact isQueryBoundP_zero_of_imp (fun q hq => by
            rcases q with _ | kq
            · simp [isKeyIndSendQuery] at hq
            · simp [isGameQuery])
            A.1.run (hTot ▸ A.2.2.2.2.1)
      · exact hNSend ▸ A.2.2.1
  have hEqUnif : hndlModeExp S P roMode allowRevealDh hybridCheck A.1 =ᵈ ($ᵗ Bool : ProbComp Bool) := by
    have hExp : hndlModeExp S P roMode allowRevealDh hybridCheck A.1 =
        (do
          let secb ← $ᵗ Bool
          let r ← modeOutcome S P roMode allowRevealDh hybridCheck A.1.run (KeyIndState.empty S secb)
          match r with
          | none => $ᵗ Bool
          | some b' => pure (b' == secb)) := by
      unfold hndlModeExp modeOutcome
      simp only [bind_assoc]
      congr 1; funext secb; congr 1; funext ⟨b', finalSt⟩
      cases modeAllTestedClean P hybridCheck finalSt <;> simp
    rw [hExp]
    have hIndep : ∀ secb : Bool,
        modeOutcome S P roMode allowRevealDh hybridCheck A.1.run (KeyIndState.empty S secb) =ᵈ
          modeOutcome S P roMode allowRevealDh hybridCheck A.1.run (KeyIndState.empty S false) := by
      intro secb
      rcases hCase with hSpk0 | hSend0
      · exact modeOutcome_secb_indep P roMode allowRevealDh hybridCheck true false (Or.inl rfl)
          A.1.run (KeyIndState.empty S false) secb
          ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun h => nomatch h⟩
          (fun _ => hSpk0) (fun h => nomatch h)
      · exact modeOutcome_secb_indep P roMode allowRevealDh hybridCheck false true (Or.inr rfl)
          A.1.run (KeyIndState.empty S false) secb
          ⟨(fun h => by cases h), fun _ => rfl⟩
          (fun h => by cases h) (fun _ => hSend0)
    refine EvalDistEq.trans (EvalDistEq.bind_right ($ᵗ Bool) fun secb =>
      EvalDistEq.bind_left (hIndep secb) _) ?_
    refine EvalDistEq.trans (evalDistEq_bind_bind_swap ($ᵗ Bool) _ _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => ?_) (evalDistEq_bind_const _ _)
    cases r with
    | none => exact evalDistEq_bind_const ($ᵗ Bool) ($ᵗ Bool)
    | some b' =>
        have hComm : (($ᵗ Bool : ProbComp Bool) >>= fun a => pure (b' == a)) =
            (fun a => a == b') <$> ($ᵗ Bool : ProbComp Bool) := by
          rw [map_eq_bind_pure_comp]
          congr 1; funext a; simp [Bool.beq_comm]
        simpa only [hComm] using evalDistEq_uniformBool_beq b'
  rw [hEqUnif.evalDist_eq]
  exact boolBias_uniformBool

/-! ## §3. Creation-Order Hybrid Definitions (`H_k` and `F_k`) -/

/-- Single step of the creation-order KEM hybrid `H_k` (`0 ≤ k ≤ activeMSpk S b * activeMSend S b`):
- `genSPK` pre-samples `M_send` normal KEM slots `(ct, ss0, randSs)` per bundle.
- `initiate` on an honest PQSPK bundle uses slot `sIdx = st.sendCnt`, replacing `ss0` with
  `hit.randSs` whenever the earliest slot matching `slot.ct` has linear index `< kCutoff`.
- `accept` replaces `kemDecaps` with `hit.randSs` whenever the earliest slot matching `hdr.kemCt`
  has linear index `< kCutoff`. -/
@[expose] def activeKemHybridStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat)
    (q : KeyIndQuery S) (st : ActiveCoreState S) :
    ProbComp (KeyIndResponse × ActiveCoreState S) :=
  let genKem : ActiveCoreState S → StateT Unit ProbComp (Bytes × Bytes × List ActiveKemSlot) :=
    fun _ => do
      let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
      let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
      return (pqPk, pqSk, slots)
  let initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT Unit ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
    fun st' bu dh1 dh2 dh3 dh4? => do
      match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) =>
              return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
      | some (_, bE) =>
          match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
          | none => return none
          | some slot =>
              let ss := match activeFirstSlotBelow M_send bE.revSlots bE.bIdx kCutoff slot.ct with
                | none => slot.ss0
                | some hit => hit.randSs
              return some (slot.ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
  let decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT Unit ProbComp (Option DRKey × List ActivePrfEntry) :=
    fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
      match activeFirstSlotBelow M_send bEntry.revSlots bEntry.bIdx kCutoff hdr.kemCt with
      | some hit =>
          return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? hit.randSs)), st'.prfCache)
      | none =>
          match P.kemDecaps bEntry.pqSk hdr.kemCt with
          | none => return (none, st'.prfCache)
          | some ss =>
              return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
  (activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st).run () >>= fun p => pure p.1

/-- `QueryImpl` for creation-order KEM hybrid `H_k`. -/
@[expose] def activeKemHybridImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) +
    (fun q => StateT.mk fun st => activeKemHybridStep P M_send roMode allowRevealDh kCutoff q st :
      QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S) ProbComp))

/-- Creation-order KEM hybrid experiment `H_k` (`kCutoff ∈ [0, M]`). -/
@[expose] def activeKemHybridExp (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) (kCutoff : Nat) :
    ProbComp Bool := do
  let secb ← $ᵗ Bool
  let (b', finalSt) ←
    (simulateQ (activeKemHybridImpl P (activeMSend S b) roMode allowRevealDh kCutoff) A.run).run
      (ActiveCoreState.empty S secb)
  if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool

/-- Single step of the creation-order HKDF-PRF hybrid `F_k` (`0 ≤ k ≤ activeMSpk S b * activeMSend S b`):
all honest-bundle slots use their earliest-slot `randSs`, and every earliest slot with linear index
`< kCutoff` replaces `P.hkdfDerive96 (buildSecrets dhTuple randSs)` by a lazy uniform `DRKey`
keyed by `(bIdx, sMin, dhTuple)` stored in `st.prfCache`. -/
@[expose] def activePrfHybridStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat)
    (q : KeyIndQuery S) (st : ActiveCoreState S) :
    ProbComp (KeyIndResponse × ActiveCoreState S) :=
  let genKem : ActiveCoreState S → StateT Unit ProbComp (Bytes × Bytes × List ActiveKemSlot) :=
    fun _ => do
      let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
      let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
      return (pqPk, pqSk, slots)
  let evalSlot : ActiveCoreState S → Nat → Nat → Bytes → Bytes → Bytes → Bytes → Option Bytes →
      StateT Unit ProbComp (DRKey × List ActivePrfEntry) :=
    fun st' bIdx sMin randSs dh1 dh2 dh3 dh4? => do
      if bIdx * M_send + sMin < kCutoff then
        match activeFindPrfCache st'.prfCache bIdx sMin (dh1, dh2, dh3, dh4?) with
        | some dk => pure (dk, st'.prfCache)
        | none =>
            let dk ← StateT.lift sampleDRKey96
            pure (dk, ((bIdx, sMin), ((dh1, dh2, dh3, dh4?), dk)) :: st'.prfCache)
      else
        pure (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? randSs), st'.prfCache)
  let initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT Unit ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
    fun st' bu dh1 dh2 dh3 dh4? => do
      match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) =>
              return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
      | some (_, bE) =>
          match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
          | none => return none
          | some slot =>
              match activeFirstSlot bE.revSlots slot.ct with
              | none => return none
              | some slotMin =>
                  let (dk, cache') ← evalSlot st' bE.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
                  return some (slot.ct, dk, cache')
  let decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT Unit ProbComp (Option DRKey × List ActivePrfEntry) :=
    fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
      match activeFirstSlot bEntry.revSlots hdr.kemCt with
      | none =>
          match P.kemDecaps bEntry.pqSk hdr.kemCt with
          | none => return (none, st'.prfCache)
          | some ss =>
              return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
      | some slotMin =>
          let (dk, cache') ← evalSlot st' bEntry.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
          return (some dk, cache')
  (activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st).run () >>= fun p => pure p.1

/-- `QueryImpl` for creation-order HKDF-PRF hybrid `F_k`. -/
@[expose] def activePrfHybridImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) +
    (fun q => StateT.mk fun st => activePrfHybridStep P M_send roMode allowRevealDh kCutoff q st :
      QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S) ProbComp))

/-- Creation-order HKDF-PRF hybrid experiment `F_k` (`kCutoff ∈ [0, M]`). -/
@[expose] def activePrfHybridExp (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) (kCutoff : Nat) :
    ProbComp Bool := do
  let secb ← $ᵗ Bool
  let (b', finalSt) ←
    (simulateQ (activePrfHybridImpl P (activeMSend S b) roMode allowRevealDh kCutoff) A.run).run
      (ActiveCoreState.empty S secb)
  if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool

/-! ## §4. Hop 0: Exact Equivalence `hndlModeExp =ᵈ activeKemHybridExp ... 0` -/

private theorem activeFirstSlotBelow_zero (M_send : Nat) (revSlots : List ActiveKemSlot)
    (bIdx : Nat) (ct : Bytes) :
    activeFirstSlotBelow M_send revSlots bIdx 0 ct = none := by
  unfold activeFirstSlotBelow
  rw [List.find?_eq_none]
  intro sl _
  simp

private def RealStateWf {S : Setup} (P : Primitives) (st : KeyIndState S) : Prop :=
  (∀ p ∈ st.principals, p.2.secIKA0.length = 32 ∧ p.2.ikAPk = P.x25519Base p.2.secIKA0 ∧
    p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk) ∧
  (∀ p ∈ st.spkBundles, p.2.spkSk.length = 32 ∧ p.2.spkPk = P.x25519Base p.2.spkSk ∧
    p.2.pqspkPk.length = kyberPkLen ∧ p.2.pqspkSk.length = 3168) ∧
  (∀ p ∈ st.opkEntries, p.2.opkSk.length = 32 ∧ p.2.opkPk = P.x25519Base p.2.opkSk) ∧
  (∀ p ∈ st.advKeys, p.1.length = 32 ∧ p.2 = P.x25519Base p.1)

private def zipSpks (P : Primitives) :
    List ((Nat × Nat) × SpkBundleEntry) → List (List ActiveKemSlot) →
    List ((Nat × Nat) × ActiveSpk)
  | [], _ => []
  | (k, b) :: bs, slots :: ss =>
      (k, { bIdx := bs.length, spkSk := b.spkSk, spkPk := b.spkPk, spkPkP8 := P.pow8 b.spkPk,
            pqSk := b.pqspkSk, pqPk := b.pqspkPk, revealed := b.revealed, revSlots := slots }) ::
        zipSpks P bs ss
  | (k, b) :: bs, [] =>
      (k, { bIdx := bs.length, spkSk := b.spkSk, spkPk := b.spkPk, spkPkP8 := P.pow8 b.spkPk,
            pqSk := b.pqspkSk, pqPk := b.pqspkPk, revealed := b.revealed, revSlots := [] }) ::
        zipSpks P bs []

private def liftInitSess {S : Setup} (P : Primitives) (s : KeyIndInitiatorEntry S) :
    ActiveInitSess S :=
  { sid := s.sid, fresh := s.fresh, spkHon := s.spkHonest, opkHon := s.opkHonest,
    pqspkHon := s.pqspkHonest, tested := s.tested, revealed := s.revealed,
    pKeys :=
      { ikAP8 := P.pow8 s.hdr.ikAPk, peerIkP8 := P.pow8 s.peerIkPk,
        peerSpkP8 := P.pow8 s.peerSpkPk, peerOpkP8? := s.peerOpkPk?.map P.pow8,
        ekAPk := s.hdr.ekAPk, peerPqspk := s.peerPqspkPk, kemCt := s.hdr.kemCt },
    ekASk := s.ekASk, drKeyReal := s.drKeyReal, drKeyRand := s.drKeyRand }

private def liftRespSess {S : Setup} (P : Primitives) (r : KeyIndRespEntry S) :
    ActiveRespSess S :=
  { sid := r.sid, senderHon := r.senderHonest, tested := r.tested, revealed := r.revealed,
    pKeys :=
      { ikAP8 := P.pow8 r.hdr.ikAPk, peerIkP8 := P.pow8 r.respIkPk,
        peerSpkP8 := P.pow8 r.spkPk, peerOpkP8? := r.opkPk?.map P.pow8,
        ekAPk := r.hdr.ekAPk, peerPqspk := r.pqspkPk, kemCt := r.hdr.kemCt },
    drKeyReal := r.drKeyReal, drKeyRand := r.drKeyRand }

private def liftActiveState {S : Setup} (P : Primitives) (st : KeyIndState S)
    (slotLists : List (List ActiveKemSlot)) : ActiveCoreState S :=
  { principals := st.principals.map fun (u, e) => (u, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩),
    spkBundles := zipSpks P st.spkBundles slotLists,
    opkEntries := st.opkEntries.map fun (k, o) => (k, ⟨o.opkSk, o.opkPk, P.pow8 o.opkPk, o.consumed⟩),
    advKeysP8 := st.advKeys.map fun (_, pk) => P.pow8 pk,
    sessions := st.sessions.map (liftInitSess P),
    respSessions := st.respSessions.map (liftRespSess P),
    usedRecvOPK := st.usedRecvOPK,
    usedRecvNoOPK := st.usedRecvNoOPK,
    seenTriples := st.seenKyberBaseKeys,
    secb := st.secb,
    spkCnt := st.spkBundles.length,
    sendCnt := st.sessions.length,
    recvCnt := st.respSessions.length,
    prfCache := [] }

private theorem liftActiveState_empty {S : Setup} (P : Primitives) (secb : Bool) :
    liftActiveState P (KeyIndState.empty S secb) [] = ActiveCoreState.empty S secb := rfl

private theorem list_any_map_eq {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).any p = l.any fun x => p (f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem list_all_map_eq {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).all p = l.all fun x => p (f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem list_find?_map_eq {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).find? p = (l.find? fun x => p (f x)).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.find?_cons]; cases p (f x) <;> simp [ih]

private theorem zipSpks_any_key (P : Primitives)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (ss : List (List ActiveKemSlot))
    (p : Nat × Nat → Bool) :
    (zipSpks P bs ss).any (fun x => p x.1) = bs.any (fun x => p x.1) := by
  induction bs generalizing ss with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      cases ss <;> simp [zipSpks, ih]

private theorem zipSpks_any_spk (P : Primitives)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (ss : List (List ActiveKemSlot))
    (p : (Nat × Nat) → Bytes → Bytes → Bytes → Bool → Bool) :
    (zipSpks P bs ss).any (fun x => p x.1 x.2.spkPk x.2.spkPkP8 x.2.pqPk x.2.revealed) =
      bs.any (fun x => p x.1 x.2.spkPk (P.pow8 x.2.spkPk) x.2.pqspkPk x.2.revealed) := by
  induction bs generalizing ss with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      cases ss <;> simp [zipSpks, ih]

private theorem zipSpks_find?_key (P : Primitives)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (ss : List (List ActiveKemSlot))
    (p : Nat × Nat → Bool) :
    (zipSpks P bs ss).find? (fun x => p x.1) = none ↔ bs.find? (fun x => p x.1) = none := by
  induction bs generalizing ss with
  | nil => simp [zipSpks]
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      cases ss <;> (simp only [zipSpks, List.find?_cons]; cases p k <;> simp [ih])

private theorem zipSpks_find?_key_some (P : Primitives)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (ss : List (List ActiveKemSlot))
    (k0 : Nat × Nat) (bE : SpkBundleEntry)
    (hFind : bs.find? (fun x => x.1 == k0) = some (k0, bE)) :
    ∃ (bIdx : Nat) (sl : List ActiveKemSlot),
      (zipSpks P bs ss).find? (fun x => x.1 == k0) =
        some (k0, { bIdx, spkSk := bE.spkSk, spkPk := bE.spkPk, spkPkP8 := P.pow8 bE.spkPk,
                    pqSk := bE.pqspkSk, pqPk := bE.pqspkPk, revealed := bE.revealed, revSlots := sl }) := by
  induction bs generalizing ss with
  | nil => simp at hFind
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      simp only [List.find?_cons] at hFind
      cases hEq : (k == k0) with
      | true =>
          simp only [hEq] at hFind
          have hK : k = k0 := beq_iff_eq.mp hEq
          injection hFind with hPair
          have hB : b = bE := congrArg Prod.snd hPair
          subst hK hB
          cases ss with
          | nil => exact ⟨tl.length, [], by simp [zipSpks]⟩
          | cons s0 sr => exact ⟨tl.length, s0, by simp [zipSpks]⟩
      | false =>
          simp only [hEq] at hFind
          cases ss with
          | nil => simpa [zipSpks, hEq] using ih [] hFind
          | cons s0 sr => simpa [zipSpks, hEq] using ih sr hFind

private theorem zipSpks_map_reveal (P : Primitives)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (ss : List (List ActiveKemSlot))
    (k0 : Nat × Nat) :
    (zipSpks P bs ss).map (fun (idx, b) => if idx == k0 then (idx, { b with revealed := true }) else (idx, b)) =
      zipSpks P (bs.map fun (idx, b) => if idx == k0 then (idx, { b with revealed := true }) else (idx, b)) ss := by
  induction bs generalizing ss with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      cases ss with
      | nil =>
          simp only [zipSpks, List.map_cons, List.length_map]
          cases (k == k0) <;> simp only [Bool.false_eq_true, ↓reduceIte, ih]
      | cons s0 sr =>
          simp only [zipSpks, List.map_cons, List.length_map]
          cases (k == k0) <;> simp only [Bool.false_eq_true, ↓reduceIte, ih]

private theorem bytes_beq_comm (a b : Bytes) : (a == b) = (b == a) := by
  by_cases h : a = b <;> simp [h, eq_comm]

private theorem not_any_eq_all_not {α : Type} (l : List α) (f : α → Bool) :
    (!l.any f) = l.all (fun x => !f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem lift_findHonestPrin {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (pk : Bytes) :
    activeFindHonestPrin (liftActiveState P st ss).principals (P.pow8 pk) =
      (findHonestPrincipal P st.principals pk).map fun (u, e) =>
        (u, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) := by
  unfold activeFindHonestPrin findHonestPrincipal liftActiveState
  rw [list_find?_map_eq]

private theorem lift_isAdvReg {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (pk : Bytes) :
    activeIsAdvReg (liftActiveState P st ss).advKeysP8 (P.pow8 pk) =
      isAdvRegistered P st.advKeys pk := by
  unfold activeIsAdvReg isAdvRegistered liftActiveState
  rw [list_any_map_eq]

private theorem lift_koskBundleOk {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (bu : PreKeyBundleInput) :
    activeKoskBundleOk (liftActiveState P st ss).principals (liftActiveState P st ss).spkBundles
      (liftActiveState P st ss).opkEntries (liftActiveState P st ss).advKeysP8
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) =
    koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bu := by
  have hId : (activeFindHonestPrin (liftActiveState P st ss).principals (P.pow8 bu.ikB)).isSome =
      isGameIdKey P st.principals bu.ikB := by
    rw [lift_findHonestPrin]; simp [isGameIdKey]
  have hSpk : (liftActiveState P st ss).spkBundles.any (fun (_, b) => P.pow8 bu.spkB == b.spkPkP8) =
      isGameSpk P st.spkBundles bu.spkB := by
    unfold liftActiveState isGameSpk
    have h := zipSpks_any_spk P st.spkBundles ss (fun _ _ p8 _ _ => P.pow8 bu.spkB == p8)
    refine h.trans ?_
    congr 1; funext ⟨_, b⟩; exact bytes_beq_comm _ _
  have hOpk : ∀ opk,
      (liftActiveState P st ss).opkEntries.any (fun (_, o) => P.pow8 opk == o.opkPkP8) =
        isGameOpk P st.opkEntries opk := by
    intro opk; unfold liftActiveState isGameOpk; rw [list_any_map_eq]
    congr 1; funext ⟨_, o⟩; exact bytes_beq_comm _ _
  unfold activeKoskBundleOk koskBundleOk
  rw [hId, hSpk, lift_isAdvReg P st ss bu.ikB, lift_isAdvReg P st ss bu.spkB]
  cases hO : bu.opkB? with
  | none => rfl
  | some p =>
      rcases p with ⟨oid, opk⟩
      simp only [Option.map_some, hOpk, lift_isAdvReg P st ss opk]

private theorem lift_koskSenderOk {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (ikAPk : Bytes) :
    activeKoskSenderOk (liftActiveState P st ss).principals (liftActiveState P st ss).advKeysP8
      (P.pow8 ikAPk) = koskSenderOk P st.principals st.advKeys ikAPk := by
  unfold activeKoskSenderOk koskSenderOk isGameIdKey
  rw [lift_findHonestPrin P st ss ikAPk, Option.isSome_map, lift_isAdvReg P st ss ikAPk]

private theorem lift_resolveSigPk {S : Setup} (P : Primitives) (st : KeyIndState S)
    (hWf : RealStateWf P st) (ss : List (List ActiveKemSlot)) (ikB : Bytes) :
    activeResolveSigPk (liftActiveState P st ss).principals ikB (P.pow8 ikB) =
      resolveSigPk P st.principals ikB := by
  unfold activeResolveSigPk resolveSigPk
  rw [lift_findHonestPrin P st ss ikB]
  cases hF : findHonestPrincipal P st.principals ikB with
  | none => rfl
  | some hit =>
      have hMem : hit ∈ st.principals := List.mem_of_find?_eq_some hF
      exact (hWf.1 hit hMem).2.2.2.symm

private theorem lift_isHonestUncorrupted {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (ikB : Bytes) :
    activeIsHonestUncorrupted (liftActiveState P st ss).principals (P.pow8 ikB) =
      (isHonestUncorruptedPeer P st.principals ikB).isSome := by
  unfold activeIsHonestUncorrupted isHonestUncorruptedPeer
  rw [lift_findHonestPrin P st ss ikB]
  cases findHonestPrincipal P st.principals ikB with
  | none => rfl
  | some hit => cases hc : hit.2.corrupted <;> simp [hc]

private theorem lift_checkBundleProv {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (bu : PreKeyBundleInput) :
    activeCheckBundleProv (liftActiveState P st ss).principals
      (liftActiveState P st ss).spkBundles (liftActiveState P st ss).opkEntries
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB =
    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu := by
  unfold activeCheckBundleProv checkBundleProvenance
  rw [lift_findHonestPrin P st ss bu.ikB]
  cases findHonestPrincipal P st.principals bu.ikB with
  | none => rfl
  | some hit =>
      rcases hit with ⟨peerId, _⟩
      have hSpk : (liftActiveState P st ss).spkBundles.any (fun p =>
          p.1.1 == peerId && P.pow8 bu.spkB == p.2.spkPkP8) =
          st.spkBundles.any (fun ((u, _), b) => u == peerId && P.pow8 b.spkPk == P.pow8 bu.spkB) := by
        unfold liftActiveState
        have h := zipSpks_any_spk P st.spkBundles ss
          (fun idx _ p8 _ _ => idx.1 == peerId && P.pow8 bu.spkB == p8)
        refine h.trans ?_
        congr 1; funext ⟨⟨u, _⟩, b⟩; simp only [bytes_beq_comm]
      have hPq : (liftActiveState P st ss).spkBundles.any (fun p =>
          p.1.1 == peerId && bu.pqspkB == p.2.pqPk) =
          st.spkBundles.any (fun ((u, _), b) => u == peerId && b.pqspkPk == bu.pqspkB) := by
        unfold liftActiveState
        have h := zipSpks_any_spk P st.spkBundles ss
          (fun idx _ _ pq _ => idx.1 == peerId && bu.pqspkB == pq)
        refine h.trans ?_
        congr 1; funext ⟨⟨u, _⟩, b⟩; simp only [bytes_beq_comm]
      have hOpk : (match bu.opkB?.map fun (_, opk) => P.pow8 opk with
          | none => false
          | some opkP8 => (liftActiveState P st ss).opkEntries.any fun p =>
              p.1.1 == peerId && opkP8 == p.2.opkPkP8) =
          (match bu.opkB? with
          | none => false
          | some (_, opkPk) => st.opkEntries.any fun ((u, _, _), e) =>
              u == peerId && P.pow8 e.opkPk == P.pow8 opkPk) := by
        cases bu.opkB? with
        | none => rfl
        | some p =>
            rcases p with ⟨_, opkPk⟩
            unfold liftActiveState; simp only [Option.map_some, list_any_map_eq]
            congr 1; funext ⟨⟨u, _, _⟩, e⟩; simp only [bytes_beq_comm]
      simp only [Option.map_some]
      exact Prod.ext hSpk (Prod.ext hOpk hPq)

private theorem lift_pKeys_eq {S : Setup} (P : Primitives)
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    ((liftInitSess P s).pKeys == (liftRespSess P r).pKeys) = keyIndPartner P s r := by
  rw [Bool.eq_iff_iff]
  simp only [liftInitSess, liftRespSess, keyIndPartner, beq_iff_eq, Bool.and_eq_true,
    ActivePKeys.mk.injEq, and_assoc]

private theorem lift_isSpkRevealed {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (pk : Bytes) :
    activeIsSpkRevealed (liftActiveState P st ss).spkBundles (P.pow8 pk) =
      isSpkRevealed P st.spkBundles pk := by
  unfold activeIsSpkRevealed isSpkRevealed liftActiveState
  have h := zipSpks_any_spk P st.spkBundles ss (fun _ _ p8 _ rev => rev && (P.pow8 pk == p8))
  refine h.trans ?_
  congr 1; funext ⟨_, b⟩; simp only [bytes_beq_comm]

private theorem lift_allTestedClean {S : Setup} (P : Primitives) (hybridCheck : Bool)
    (st : KeyIndState S) (ss : List (List ActiveKemSlot)) :
    activeAllTestedClean hybridCheck (liftActiveState P st ss) =
      modeAllTestedClean P hybridCheck st := by
  have hNotAndNot : ∀ a b : Bool, (!(a && !b)) = (!a || b) := fun a b => by cases a <;> cases b <;> rfl
  have hSingle : ∀ useRo : Bool,
      activeAllTestedCleanMode useRo (liftActiveState P st ss) = modeCleanSingle P useRo st := by
    intro useRo
    unfold activeAllTestedCleanMode modeCleanSingle
    dsimp only
    congr 1
    · rw [not_any_eq_all_not]
      change (st.sessions.map (liftInitSess P)).all _ = _
      rw [list_all_map_eq]
      congr 1; funext s
      simp only [liftInitSess, isKeyIndInitStillFresh, SignalPqxdh.keyIndInitCorruptionClause, hNotAndNot]
      have hU : activeIsHonestUncorrupted (liftActiveState P st ss).principals (P.pow8 s.peerIkPk) =
          (isHonestUncorruptedPeer P st.principals s.peerIkPk).isSome :=
        lift_isHonestUncorrupted P st ss s.peerIkPk
      have hSR : activeIsSpkRevealed (liftActiveState P st ss).spkBundles (P.pow8 s.peerSpkPk) =
          isSpkRevealed P st.spkBundles s.peerSpkPk :=
        lift_isSpkRevealed P st ss s.peerSpkPk
      have hResp : (!(st.respSessions.map (liftRespSess P)).any
          (fun r => ((liftInitSess P s).pKeys == r.pKeys) && !(r.senderHon && !r.revealed))) =
          st.respSessions.all (fun r => !keyIndPartner P s r || (r.senderHonest && !r.revealed)) := by
        rw [not_any_eq_all_not, list_all_map_eq]
        congr 1; funext r
        rw [lift_pKeys_eq P s r]
        simp only [liftRespSess, hNotAndNot]
        cases keyIndPartner P s r <;> cases r.senderHonest <;> cases r.revealed <;> rfl
      have hResp' : ((liftActiveState P st ss).respSessions.any fun r =>
          (liftInitSess P s).pKeys == r.pKeys && (!r.senderHon || r.revealed)) =
          !st.respSessions.all (fun r => !keyIndPartner P s r || (r.senderHonest && !r.revealed)) := by
        have hEq1 : (liftActiveState P st ss).respSessions.any (fun r =>
            (liftInitSess P s).pKeys == r.pKeys && (!r.senderHon || r.revealed)) =
            (st.respSessions.map (liftRespSess P)).any (fun r =>
              (liftInitSess P s).pKeys == r.pKeys && !(r.senderHon && !r.revealed)) := by
          unfold liftActiveState
          congr 1; funext r; cases r.senderHon <;> cases r.revealed <;> rfl
        rw [hEq1, ← hResp, Bool.not_not]
      change (!(s.tested && ((!if useRo = true then
          s.fresh && (activeIsHonestUncorrupted (liftActiveState P st ss).principals (P.pow8 s.peerIkPk) ||
            s.spkHonest && !activeIsSpkRevealed (liftActiveState P st ss).spkBundles (P.pow8 s.peerSpkPk) ||
            s.opkHonest)
        else s.fresh && s.pqspkHonest) || s.revealed ||
          (liftActiveState P st ss).respSessions.any fun r =>
            (liftInitSess P s).pKeys == r.pKeys && (!r.senderHon || r.revealed)))) = _
      rw [hU, hSR, hResp']
      cases useRo <;> cases s.tested <;> cases s.fresh <;> cases s.revealed <;>
        cases (isHonestUncorruptedPeer P st.principals s.peerIkPk).isSome <;>
        cases s.spkHonest <;> cases isSpkRevealed P st.spkBundles s.peerSpkPk <;>
        cases s.opkHonest <;> cases s.pqspkHonest <;>
        cases (st.respSessions.all fun r => !keyIndPartner P s r || r.senderHonest && !r.revealed) <;> rfl
    · rw [not_any_eq_all_not]
      change (st.respSessions.map (liftRespSess P)).all _ = _
      rw [list_all_map_eq]
      congr 1; funext r
      simp only [liftRespSess, isKeyIndRespStillFresh, hNotAndNot]
      have hAny : (st.sessions.map (liftInitSess P)).any
          (fun s => s.pKeys == (liftRespSess P r).pKeys) =
          st.sessions.any (fun s => keyIndPartner P s r) := by
        rw [list_any_map_eq]; congr 1; funext s; exact lift_pKeys_eq P s r
      have hAll : (!(st.sessions.map (liftInitSess P)).any (fun s =>
          (s.pKeys == (liftRespSess P r).pKeys) &&
            !(!s.revealed &&
              (if useRo then
                s.fresh && (activeIsHonestUncorrupted (liftActiveState P st ss).principals s.pKeys.peerIkP8 ||
                  (s.spkHon && !activeIsSpkRevealed (liftActiveState P st ss).spkBundles s.pKeys.peerSpkP8) ||
                  s.opkHon)
               else s.fresh && s.pqspkHon)))) =
          st.sessions.all (fun s =>
            !keyIndPartner P s r ||
              (!s.revealed && SignalPqxdh.keyIndInitCorruptionClause P useRo st.principals st.spkBundles s)) := by
        rw [not_any_eq_all_not, list_all_map_eq]
        congr 1; funext s
        simp only [hNotAndNot, lift_pKeys_eq P s r]
        simp only [liftInitSess, SignalPqxdh.keyIndInitCorruptionClause,
          lift_isHonestUncorrupted P st ss s.peerIkPk, lift_isSpkRevealed P st ss s.peerSpkPk]
        cases useRo <;> rfl
      have hU2 := lift_isHonestUncorrupted P st ss r.hdr.ikAPk
      have hSR2 := lift_isSpkRevealed P st ss r.spkPk
      change (!r.tested || (!r.revealed && r.senderHonest &&
        (if (st.sessions.map (liftInitSess P)).any (fun s => s.pKeys == (liftRespSess P r).pKeys) then
          !(st.sessions.map (liftInitSess P)).any (fun s =>
            (s.pKeys == (liftRespSess P r).pKeys) &&
              !(!s.revealed &&
                (if useRo then
                  s.fresh && (activeIsHonestUncorrupted (liftActiveState P st ss).principals s.pKeys.peerIkP8 ||
                    (s.spkHon && !activeIsSpkRevealed (liftActiveState P st ss).spkBundles s.pKeys.peerSpkP8) ||
                    s.opkHon)
                 else s.fresh && s.pqspkHon)))
        else if useRo then
          activeIsHonestUncorrupted (liftActiveState P st ss).principals (P.pow8 r.hdr.ikAPk) &&
            !activeIsSpkRevealed (liftActiveState P st ss).spkBundles (P.pow8 r.spkPk)
        else false))) = _
      rw [hAny, hAll, hU2, hSR2]
      cases useRo <;> simp
  unfold activeAllTestedClean modeAllTestedClean
  cases hybridCheck <;> simp [hSingle]

private theorem koskBundleOk_lens {S : Setup} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {st : KeyIndState S} (hWf : RealStateWf P st) (bu : PreKeyBundleInput)
    (hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bu = true) :
    bu.ikB.length = 32 ∧ bu.spkB.length = 32 ∧
    (match bu.opkB? with | none => True | some (_, opk) => opk.length = 32) := by
  have hAdvLen : ∀ pk, isAdvRegistered P st.advKeys pk = true → pk.length = 32 := by
    intro pk hA
    rcases List.any_eq_true.mp hA with ⟨⟨sk, pk'⟩, hMem, hEq⟩
    have hBase : pk' = P.x25519Base sk := (hWf.2.2.2 (sk, pk') hMem).2
    exact hP.pow8_base_len pk sk (by rw [← hBase]; exact beq_iff_eq.mp hEq)
  unfold koskBundleOk at hKosk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hKosk
  obtain ⟨⟨hIk, hSpk⟩, hOpk⟩ := hKosk
  refine ⟨?_, ?_, ?_⟩
  · rcases hIk with hG | hA
    · unfold isGameIdKey at hG
      cases hF : findHonestPrincipal P st.principals bu.ikB with
      | none => simp [hF] at hG
      | some hit =>
          have hMem := List.mem_of_find?_eq_some hF
          unfold findHonestPrincipal at hF
          have hEq : P.pow8 bu.ikB = P.pow8 hit.2.ikAPk :=
            beq_iff_eq.mp (List.find?_some (p := fun (x : ℕ × PrincipalEntry) => P.pow8 bu.ikB == P.pow8 x.2.ikAPk) hF)
          exact hP.pow8_base_len bu.ikB hit.2.secIKA0 (by rw [hEq, (hWf.1 hit hMem).2.1])
    · exact hAdvLen bu.ikB hA
  · rcases hSpk with hG | hA
    · rcases List.any_eq_true.mp hG with ⟨⟨k, b⟩, hMem, hEq⟩
      exact hP.pow8_base_len bu.spkB b.spkSk
        (by rw [← beq_iff_eq.mp hEq, (hWf.2.1 (k, b) hMem).2.1])
    · exact hAdvLen bu.spkB hA
  · cases hO : bu.opkB? with
    | none => trivial
    | some p =>
        rcases p with ⟨oid, opk⟩
        rw [hO] at hOpk
        simp only [Bool.or_eq_true] at hOpk
        rcases hOpk with hG | hA
        · rcases List.any_eq_true.mp hG with ⟨⟨k, o⟩, hMem, hEq⟩
          exact hP.pow8_base_len opk o.opkSk
            (by rw [← beq_iff_eq.mp hEq, (hWf.2.2.1 (k, o) hMem).2])
        · exact hAdvLen opk hA

private theorem realStateWf_step {S : Setup} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (roMode allowRevealDh : Bool) (q : KeyIndQuery S) (st : KeyIndState S)
    (hWf : RealStateWf P st) (p : KeyIndResponse × KeyIndState S)
    (hp : p ∈ support ((hndlModeImpl S P roMode allowRevealDh q).run st)) :
    RealStateWf P p.2 := by
  cases q with
  | initPrin u =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, StateT.run_bind, StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨sk, hSk, rfl⟩
        refine ⟨fun x hx => ?_, hWf.2.1, hWf.2.2.1, hWf.2.2.2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨length_of_mem_support_sampleBytes32 hSk, rfl, rfl, rfl⟩
        · exact hWf.1 x hx'
  | corruptIK u =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp; subst hp
        refine ⟨fun x hx => ?_, hWf.2.1, hWf.2.2.1, hWf.2.2.2⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        split_ifs <;> exact hWf.1 y hy
  | genSPK u j =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
      · split at hp
        · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
          rcases hp with ⟨spkSk, hSpkSk, _, _, kp, hKp, _, _, rfl⟩
          simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at hKp
          rcases hKp with ⟨seed, _, rfl⟩
          refine ⟨hWf.1, fun x hx => ?_, hWf.2.2.1, hWf.2.2.2⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨length_of_mem_support_sampleBytes32 hSpkSk, rfl, (hP.kemKeyGen_valid seed).1,
              (hP.kemKeyGen_valid seed).2⟩
          · exact hWf.2.1 x hx'
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
  | genOPK u j o =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨sk, hSk, rfl⟩
        refine ⟨hWf.1, hWf.2.1, fun x hx => ?_, hWf.2.2.2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨length_of_mem_support_sampleBytes32 hSk, rfl⟩
        · exact hWf.2.2.1 x hx'
  | initiateOPK u i bu | initiateNoOPK u i bu =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
      · simp only [runKeyIndInitiate, StateT.run_bind, StateT.run_get, pure_bind] at hp
        split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
        · split at hp
          · split at hp
            · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
            · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
                pure_bind, mem_support_bind_iff] at hp
              rcases hp with ⟨_, _, _, _, hp⟩
              split at hp
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
              · split at hp
                · simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                    StateT.run_monadLift, monadLift_self, pure_bind] at hp
                  split at hp
                  · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hp
                    split at hp <;> (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf)
                  · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                      bind_assoc, pure_bind, mem_support_bind_iff] at hp
                    rcases hp with ⟨_, _, hp⟩
                    split at hp <;> (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf)
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
  | acceptOPK k j o hdr =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
      · split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
        · split at hp
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
          · split at hp
            · split at hp
              · split at hp
                · split at hp
                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
                  · split at hp
                    · split at hp
                      · simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                          StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind,
                          mem_support_bind_iff] at hp
                        rcases hp with ⟨qRec, hRec, hp⟩
                        obtain ⟨hPr, hSpk, hOpk, hAdv, _, _⟩ := recordKeyIndResp_preserves P _ _ qRec hRec
                        have hOpkPres : ∀ x ∈ st.opkEntries.map (fun (idx, e) =>
                            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true })
                            else (idx, e)),
                            x.2.opkSk.length = 32 ∧ x.2.opkPk = P.x25519Base x.2.opkSk := by
                          intro x hx; rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hy, rfl⟩
                          dsimp only; split_ifs <;> exact hWf.2.2.1 (idx, e) hy
                        split at hp <;>
                          (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                           exact ⟨hPr ▸ hWf.1, hSpk ▸ hWf.2.1, hOpk ▸ hOpkPres, hAdv ▸ hWf.2.2.2⟩)
                      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
                    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
            · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
  | acceptNoOPK k j l hdr =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
      · split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
        · split at hp
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
          · split at hp
            · split at hp
              · split at hp
                · split at hp
                  · simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                      StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind,
                      mem_support_bind_iff] at hp
                    rcases hp with ⟨qRec, hRec, hp⟩
                    obtain ⟨hPr, hSpk, hOpk, hAdv, _, _⟩ := recordKeyIndResp_preserves P _ _ qRec hRec
                    split at hp <;>
                      (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
                       exact ⟨hPr ▸ hWf.1, hSpk ▸ hWf.2.1, hOpk ▸ hWf.2.2.1, hAdv ▸ hWf.2.2.2⟩)
                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
            · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
  | testSession sid =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
      · split at hp
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp; subst hp; exact hWf
        · split at hp
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hp; subst hp; exact hWf
  | revealSessionKey sid =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp; subst hp; exact hWf
      · split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
        · split at hp
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hp; subst hp; exact hWf
  | revealSpkSk u j =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hWf
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp; subst hp
        refine ⟨hWf.1, fun x hx => ?_, hWf.2.2.1, hWf.2.2.2⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        split_ifs <;> exact hWf.2.1 y hy
  | registerKey sk =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, registerAdvKey,
        StateT.run_bind, StateT.run_get, pure_bind] at hp
      by_cases hLen : sk.length = 32
      · simp only [hLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; subst hp
        refine ⟨hWf.1, hWf.2.1, hWf.2.2.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hLen, rfl⟩
        · exact hWf.2.2.2 x hx'
      · have hBne : (sk.length != 32) = true := bne_iff_ne.mpr hLen
        simp only [hBne, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact hWf
  | roQuery _ =>
      cases roMode with
      | false =>
          simp only [hndlModeImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hp; subst hp; exact hWf
      | true =>
          simp only [hndlModeImpl, ↓reduceIte, pqxdhKeyIndImpl1KeyReal, evalHkdfOrRo,
            Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
            monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp; subst hp; exact hWf
  | revealDhSecrets =>
      cases allowRevealDh with
      | false =>
          simp only [hndlModeImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hp; subst hp; exact hWf
      | true =>
          simp only [hndlModeImpl, ↓reduceIte, pqxdhKeyIndImpl, Bool.false_eq_true, StateT.run_bind,
            StateT.run_get, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; subst hp; exact hWf

/-! ### Future-slot irrelevance for `H_0` (`kCutoff = 0`) -/

private def SlotsAgreeFrom (sendCnt : Nat) (s₁ s₂ : List ActiveKemSlot) : Prop :=
  ∀ i, sendCnt ≤ i → s₁.find? (fun sl => sl.sIdx == i) = s₂.find? (fun sl => sl.sIdx == i)

private def SpksAgreeFrom (sendCnt : Nat) (l₁ l₂ : List ((Nat × Nat) × ActiveSpk)) : Prop :=
  List.Forall₂ (fun p₁ p₂ =>
    p₁.1 = p₂.1 ∧ p₁.2.bIdx = p₂.2.bIdx ∧ p₁.2.spkSk = p₂.2.spkSk ∧ p₁.2.spkPk = p₂.2.spkPk ∧
    p₁.2.spkPkP8 = p₂.2.spkPkP8 ∧ p₁.2.pqSk = p₂.2.pqSk ∧ p₁.2.pqPk = p₂.2.pqPk ∧
    p₁.2.revealed = p₂.2.revealed ∧ SlotsAgreeFrom sendCnt p₁.2.revSlots p₂.2.revSlots) l₁ l₂

private def StateAgreeH0 {S : Setup} (st₁ st₂ : ActiveCoreState S) : Prop :=
  st₁.principals = st₂.principals ∧
  SpksAgreeFrom st₁.sendCnt st₁.spkBundles st₂.spkBundles ∧
  st₁.opkEntries = st₂.opkEntries ∧
  st₁.advKeysP8 = st₂.advKeysP8 ∧
  st₁.sessions = st₂.sessions ∧
  st₁.respSessions = st₂.respSessions ∧
  st₁.usedRecvOPK = st₂.usedRecvOPK ∧
  st₁.usedRecvNoOPK = st₂.usedRecvNoOPK ∧
  st₁.seenTriples = st₂.seenTriples ∧
  st₁.secb = st₂.secb ∧
  st₁.spkCnt = st₂.spkCnt ∧
  st₁.sendCnt = st₂.sendCnt ∧
  st₁.recvCnt = st₂.recvCnt ∧
  st₁.prfCache = st₂.prfCache

private theorem spksAgreeFrom_mono {c₁ c₂ : Nat} (hLe : c₁ ≤ c₂)
    {l₁ l₂ : List ((Nat × Nat) × ActiveSpk)} (h : SpksAgreeFrom c₁ l₁ l₂) :
    SpksAgreeFrom c₂ l₁ l₂ :=
  h.imp fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun i hi => h9 i (le_trans hLe hi)⟩

private theorem spksAgreeFrom_any {c : Nat} {l₁ l₂ : List ((Nat × Nat) × ActiveSpk)}
    (h : SpksAgreeFrom c l₁ l₂)
    (f : (Nat × Nat) × ActiveSpk → Bool)
    (hf : ∀ p₁ p₂, p₁.1 = p₂.1 → p₁.2.bIdx = p₂.2.bIdx → p₁.2.spkSk = p₂.2.spkSk →
      p₁.2.spkPk = p₂.2.spkPk → p₁.2.spkPkP8 = p₂.2.spkPkP8 → p₁.2.pqSk = p₂.2.pqSk →
      p₁.2.pqPk = p₂.2.pqPk → p₁.2.revealed = p₂.2.revealed → f p₁ = f p₂) :
    l₁.any f = l₂.any f := by
  induction h with
  | nil => rfl
  | cons hHd _ ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hHd
      simp only [List.any_cons, hf _ _ h1 h2 h3 h4 h5 h6 h7 h8, ih]

private theorem spksAgreeFrom_find? {c : Nat} {l₁ l₂ : List ((Nat × Nat) × ActiveSpk)}
    (h : SpksAgreeFrom c l₁ l₂)
    (f : (Nat × Nat) × ActiveSpk → Bool)
    (hf : ∀ p₁ p₂, p₁.1 = p₂.1 → p₁.2.bIdx = p₂.2.bIdx → p₁.2.spkSk = p₂.2.spkSk →
      p₁.2.spkPk = p₂.2.spkPk → p₁.2.spkPkP8 = p₂.2.spkPkP8 → p₁.2.pqSk = p₂.2.pqSk →
      p₁.2.pqPk = p₂.2.pqPk → p₁.2.revealed = p₂.2.revealed → f p₁ = f p₂) :
    (l₁.find? f = none ∧ l₂.find? f = none) ∨
    ∃ p₁ p₂, l₁.find? f = some p₁ ∧ l₂.find? f = some p₂ ∧
      p₁.1 = p₂.1 ∧ p₁.2.bIdx = p₂.2.bIdx ∧ p₁.2.spkSk = p₂.2.spkSk ∧ p₁.2.spkPk = p₂.2.spkPk ∧
      p₁.2.spkPkP8 = p₂.2.spkPkP8 ∧ p₁.2.pqSk = p₂.2.pqSk ∧ p₁.2.pqPk = p₂.2.pqPk ∧
      p₁.2.revealed = p₂.2.revealed ∧ SlotsAgreeFrom c p₁.2.revSlots p₂.2.revSlots := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hHd _ ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hHd
      simp only [List.find?_cons, hf _ _ h1 h2 h3 h4 h5 h6 h7 h8]
      cases f _ with
      | true => exact Or.inr ⟨_, _, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      | false => exact ih

private theorem stateAgreeH0_allTestedClean {S : Setup} (hybridCheck : Bool)
    {st₁ st₂ : ActiveCoreState S} (h : StateAgreeH0 st₁ st₂) :
    activeAllTestedClean hybridCheck st₁ = activeAllTestedClean hybridCheck st₂ := by
  have hRev : ∀ pk, activeIsSpkRevealed st₁.spkBundles pk = activeIsSpkRevealed st₂.spkBundles pk :=
    fun pk => spksAgreeFrom_any h.2.1 _ fun _ _ _ _ _ _ h5 _ _ h8 => by simp [h5, h8]
  have hM : ∀ u, activeAllTestedCleanMode u st₁ = activeAllTestedCleanMode u st₂ := fun u => by
    unfold activeAllTestedCleanMode
    rw [h.1, h.2.2.2.2.1, h.2.2.2.2.2.1]
    simp only [hRev]
  unfold activeAllTestedClean
  cases hybridCheck <;> simp [hM]

private theorem stateT_run_ite {σ α : Type} {m : Type → Type} (c : Prop) [Decidable c]
    (a b : StateT σ m α) (s : σ) :
    (if c then a else b).run s = if c then a.run s else b.run s := by
  split_ifs <;> rfl

private theorem stateT_run_option_match {σ α β : Type} {m : Type → Type}
    (o : Option β) (n : StateT σ m α) (s : β → StateT σ m α) (st : σ) :
    (match o with | none => n | some x => s x).run st =
      match o with | none => n.run st | some x => (s x).run st := by
  cases o <;> rfl

private theorem stateT_run_lift_unit {α : Type} (m : ProbComp α) :
    (StateT.lift m : StateT Unit ProbComp α).run () = m >>= fun a => pure (a, ()) := rfl

private theorem simulateQ_activeKemHybridImpl_inr {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat) (kq : KeyIndQuery S)
    (cont : (unifSpec + keyIndSpec S).Range (.inr kq) → OracleComp (unifSpec + keyIndSpec S) Bool)
    (st : ActiveCoreState S) :
    (simulateQ (activeKemHybridImpl P M_send roMode allowRevealDh kCutoff)
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= cont)).run st =
    (activeKemHybridStep P M_send roMode allowRevealDh kCutoff kq st >>= fun p =>
      (simulateQ (activeKemHybridImpl P M_send roMode allowRevealDh kCutoff) (cont p.1)).run p.2) := by
  rw [simulateQ_bind, simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, activeKemHybridImpl,
    QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_mk]
  rfl

set_option maxHeartbeats 600000 in
private theorem activeKemHybrid0_irrel_slots {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh hybridCheck : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ (st₁ st₂ : ActiveCoreState S), StateAgreeH0 st₁ st₂ →
      ((simulateQ (activeKemHybridImpl P M_send roMode allowRevealDh 0) oa).run st₁ >>=
        fun (b', st') => if activeAllTestedClean hybridCheck st' then pure (b' == st'.secb) else $ᵗ Bool) =
      ((simulateQ (activeKemHybridImpl P M_send roMode allowRevealDh 0) oa).run st₂ >>=
        fun (b', st') => if activeAllTestedClean hybridCheck st' then pure (b' == st'.secb) else $ᵗ Bool) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st₁ st₂ hA
      simp only [simulateQ_pure, StateT.run_pure, pure_bind,
        stateAgreeH0_allTestedClean hybridCheck hA, hA.2.2.2.2.2.2.2.2.2.1]
  | query_bind q cont ih =>
      intro st₁ st₂ hA
      cases q with
      | inl u =>
          rw [simulateQ_bind, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
            activeKemHybridImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
            QueryImpl.ofLift_apply, StateT.run_bind, StateT.run_monadLift, monadLift_self,
            bind_assoc, pure_bind]
          congr 1; funext v; exact ih v st₁ st₂ hA
      | inr kq =>
          rw [simulateQ_activeKemHybridImpl_inr, simulateQ_activeKemHybridImpl_inr]
          simp only [bind_assoc]
          have hPr := hA.1; have hSpk := hA.2.1; have hOpk := hA.2.2.1; have hAdv := hA.2.2.2.1
          have hSess := hA.2.2.2.2.1; have hResp := hA.2.2.2.2.2.1
          have hU1 := hA.2.2.2.2.2.2.1; have hU2 := hA.2.2.2.2.2.2.2.1
          have hSeen := hA.2.2.2.2.2.2.2.2.1; have hSec := hA.2.2.2.2.2.2.2.2.2.1
          have hSpkC := hA.2.2.2.2.2.2.2.2.2.2.1; have hSendC := hA.2.2.2.2.2.2.2.2.2.2.2.1
          have hRecvC := hA.2.2.2.2.2.2.2.2.2.2.2.2.1; have hPrf := hA.2.2.2.2.2.2.2.2.2.2.2.2.2
          cases kq with
          | initPrin u =>
              simp only [activeKemHybridStep, activeDispatch, hPr, stateT_run_ite]
              split_ifs
              · simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              · simp only [stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc,
                  pure_bind]
                congr 1; funext sk
                exact ih _ _ _ ⟨rfl, hSpk, hOpk, hAdv, hSess, hResp, hU1, hU2, hSeen, hSec,
                  hSpkC, hSendC, hRecvC, hPrf⟩
          | corruptIK u =>
              simp only [activeKemHybridStep, activeDispatch, hPr]
              cases st₂.principals.find? fun p => p.1 == u.val with
              | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              | some _ =>
                  simp only [StateT.run_pure, pure_bind]
                  exact ih _ _ _ ⟨rfl, hSpk, hOpk, hAdv, hSess, hResp, hU1, hU2, hSeen, hSec,
                    hSpkC, hSendC, hRecvC, hPrf⟩
          | genSPK u j =>
              have hAny : st₁.spkBundles.any (fun p => p.1 == (u.val, j.val)) =
                  st₂.spkBundles.any (fun p => p.1 == (u.val, j.val)) :=
                spksAgreeFrom_any hSpk _ fun _ _ h1 _ _ _ _ _ _ _ => by simp [h1]
              simp only [activeKemHybridStep, activeDispatch, hAny, hPr, hSpkC, stateT_run_ite]
              split_ifs
              · simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              · cases st₂.principals.find? fun p => p.1 == u.val with
                | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                | some _ =>
                    simp only [stateT_run_lift_unit, StateT.run_bind, StateT.run_pure,
                      bind_assoc, pure_bind]
                    congr 1; funext spkSk; congr 1; funext rSpk; congr 1; funext kp
                    congr 1; funext slots; congr 1; funext rPq
                    refine ih _ _ _ ⟨rfl, List.Forall₂.cons ?_ hSpk, hOpk, hAdv, hSess, hResp,
                      hU1, hU2, hSeen, hSec, rfl, hSendC, hRecvC, hPrf⟩
                    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
          | genOPK u j o =>
              simp only [activeKemHybridStep, activeDispatch, hOpk, stateT_run_ite]
              split_ifs
              · simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              · simp only [stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc,
                  pure_bind]
                congr 1; funext sk
                exact ih _ _ _ ⟨hPr, hSpk, rfl, hAdv, hSess, hResp, hU1, hU2, hSeen, hSec,
                  hSpkC, hSendC, hRecvC, hPrf⟩
          | initiateOPK u i bu | initiateNoOPK u i bu =>
              have hKosk : activeKoskBundleOk st₁.principals st₁.spkBundles st₁.opkEntries st₁.advKeysP8
                  (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) =
                activeKoskBundleOk st₂.principals st₂.spkBundles st₂.opkEntries st₂.advKeysP8
                  (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) := by
                unfold activeKoskBundleOk
                rw [hPr, hOpk, hAdv, spksAgreeFrom_any hSpk _ fun _ _ _ _ _ _ h5 _ _ _ => by simp [h5]]
              have hProv : activeCheckBundleProv st₁.principals st₁.spkBundles st₁.opkEntries
                  (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB =
                activeCheckBundleProv st₂.principals st₂.spkBundles st₂.opkEntries
                  (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB := by
                unfold activeCheckBundleProv
                rw [hPr, hOpk]
                cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) with
                | none => rfl
                | some hit =>
                    rcases hit with ⟨peerId, _⟩
                    dsimp only
                    rw [spksAgreeFrom_any hSpk
                          (fun ((u, _), b) => u == peerId && P.pow8 bu.spkB == b.spkPkP8)
                          (fun _ _ h1 _ _ _ h5 _ _ _ => by simp [h1, h5]),
                        spksAgreeFrom_any hSpk
                          (fun ((u, _), b) => u == peerId && bu.pqspkB == b.pqPk)
                          (fun _ _ h1 _ _ _ _ _ h7 _ => by simp [h1, h7])]
              simp only [activeKemHybridStep, activeDispatch, activeInitiateCore,
                Bool.false_eq_true, ↓reduceIte]
              rw [hKosk, hProv]
              simp only [hSess, hPr, hResp, hSendC, hPrf, stateT_run_ite]
              split_ifs
              all_goals
                try (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
              all_goals
                cases st₂.principals.find? fun p => p.1 == u.val with
                | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                | some uEntry =>
                    rcases uEntry with ⟨_, uE⟩
                    dsimp only
                    try (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
                    all_goals (
                      simp only [stateT_run_lift_unit, StateT.run_bind, bind_assoc, pure_bind]
                      congr 1; funext ekASk
                      rcases spksAgreeFrom_find? hSpk (fun p => bu.pqspkB == p.2.pqPk)
                        (fun _ _ _ _ _ _ _ _ h7 _ => by simp [h7]) with ⟨hN1, hN2⟩ | ⟨p1, p2, hF1, hF2, _, _, _, _, _, _, _, _, hSl⟩
                      · rw [hN1, hN2]
                        simp only [stateT_run_lift_unit, StateT.run_bind, bind_assoc, pure_bind]
                        congr 1; funext coins
                        cases P.kemEncaps bu.pqspkB coins with
                        | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                        | some pair =>
                            simp only [stateT_run_lift_unit, StateT.run_bind, StateT.run_pure,
                              bind_assoc, pure_bind]
                            cases st₂.respSessions.find? _ with
                            | none =>
                                congr 1; funext dkR
                                cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) <;>
                                  (simp only [StateT.run_pure, pure_bind]
                                   exact ih _ _ _ ⟨rfl, spksAgreeFrom_mono (Nat.le_succ _) (hSendC ▸ hSpk),
                                     hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, hSec, hSpkC, rfl, hRecvC, rfl⟩)
                            | some _ =>
                                cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) <;>
                                  (simp only [StateT.run_pure, pure_bind]
                                   exact ih _ _ _ ⟨rfl, spksAgreeFrom_mono (Nat.le_succ _) (hSendC ▸ hSpk),
                                     hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, hSec, hSpkC, rfl, hRecvC, rfl⟩)
                      · rw [hF1, hF2]
                        dsimp only
                        have hSlEq := hSl st₂.sendCnt (le_of_eq hSendC)
                        rw [hSlEq]
                        cases p2.2.revSlots.find? fun sl => sl.sIdx == st₂.sendCnt with
                        | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                        | some slot =>
                            simp only [activeFirstSlotBelow_zero, stateT_run_lift_unit,
                              StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
                            cases st₂.respSessions.find? _ with
                            | none =>
                                congr 1; funext dkR
                                cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) <;>
                                  (simp only [StateT.run_pure, pure_bind]
                                   exact ih _ _ _ ⟨rfl, spksAgreeFrom_mono (Nat.le_succ _) (hSendC ▸ hSpk),
                                     hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, hSec, hSpkC, rfl, hRecvC, rfl⟩)
                            | some _ =>
                                cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) <;>
                                  (simp only [StateT.run_pure, pure_bind]
                                   exact ih _ _ _ ⟨rfl, spksAgreeFrom_mono (Nat.le_succ _) (hSendC ▸ hSpk),
                                     hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, hSec, hSpkC, rfl, hRecvC, rfl⟩))
          | acceptOPK k j o hdr =>
              simp only [activeKemHybridStep, activeDispatch, activeAcceptCore, hU1, hU2, hPr, hAdv,
                hOpk, hSeen, hSess, hResp, hRecvC, hPrf, ↓reduceIte,
                activeFirstSlotBelow_zero]
              rcases spksAgreeFrom_find? hSpk (fun p => p.1 == (k.val, j.val))
                (fun _ _ h1 _ _ _ _ _ _ _ => by simp [h1]) with ⟨hN1, hN2⟩ | ⟨p1, p2, hF1, hF2, _, _, hSk, _, hP8, hPqSk, hPqPk, _, _⟩
              · rw [hN1, hN2]
                simp only [stateT_run_ite]
                split_ifs
                all_goals
                  try (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
                all_goals
                  cases st₂.principals.find? fun p => p.1 == k.val <;>
                    (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
              · rw [hF1, hF2]; dsimp only; rw [hSk, hP8, hPqSk, hPqPk]
                simp only [stateT_run_ite]
                split_ifs
                all_goals
                  try (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
                all_goals
                  cases st₂.principals.find? fun p => p.1 == k.val with
                  | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                  | some kPair =>
                      rcases kPair with ⟨_, kE⟩
                      dsimp only
                      cases st₂.opkEntries.find? fun p => p.1 == (k.val, j.val, o.val) with
                      | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                      | some oPair =>
                          rcases oPair with ⟨_, ⟨oSk, oPk, oP8, oCons⟩⟩
                          cases oCons with
                          | true =>
                              simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte, stateT_run_ite]
                              try split_ifs
                              all_goals
                                try (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
                              all_goals (
                                simp only [StateT.run_bind, bind_assoc, pure_bind]
                                cases P.kemDecaps p2.2.pqSk hdr.kemCt with
                                | none =>
                                    simp only [StateT.run_pure, pure_bind]
                                    exact ih _ _ _ ⟨rfl, hSpk, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                      hSec, hSpkC, hSendC, rfl, rfl⟩
                                | some ss =>
                                    simp only [stateT_run_lift_unit, StateT.run_bind,
                                      StateT.run_pure, bind_assoc, pure_bind]
                                    cases st₂.sessions.find? _ with
                                    | none =>
                                        congr 1; funext dkR
                                        exact ih _ _ _ ⟨rfl, hSpk, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                          hSec, hSpkC, hSendC, rfl, rfl⟩
                                    | some _ =>
                                        simp only [pure_bind]
                                        exact ih _ _ _ ⟨rfl, hSpk, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                          hSec, hSpkC, hSendC, rfl, rfl⟩)
          | acceptNoOPK k j o hdr =>
              simp only [activeKemHybridStep, activeDispatch, activeAcceptCore, hU1, hU2, hPr, hAdv,
                hOpk, hSeen, hSess, hResp, hRecvC, hPrf, Bool.false_eq_true, ↓reduceIte,
                activeFirstSlotBelow_zero]
              rcases spksAgreeFrom_find? hSpk (fun p => p.1 == (k.val, j.val))
                (fun _ _ h1 _ _ _ _ _ _ _ => by simp [h1]) with ⟨hN1, hN2⟩ | ⟨p1, p2, hF1, hF2, _, _, hSk, _, hP8, hPqSk, hPqPk, _, _⟩
              · rw [hN1, hN2]
                simp only [stateT_run_ite]
                split_ifs
                all_goals
                  try (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
                all_goals
                  cases st₂.principals.find? fun p => p.1 == k.val <;>
                    (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
              · rw [hF1, hF2]; dsimp only; rw [hSk, hP8, hPqSk, hPqPk]
                simp only [stateT_run_ite]
                split_ifs
                all_goals
                  try (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
                all_goals
                  cases st₂.principals.find? fun p => p.1 == k.val with
                  | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                  | some kPair =>
                      rcases kPair with ⟨_, kE⟩
                      dsimp only
                      try split_ifs
                      all_goals
                        try (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
                      all_goals (
                        simp only [StateT.run_bind, bind_assoc, pure_bind]
                        cases P.kemDecaps p2.2.pqSk hdr.kemCt with
                        | none =>
                            simp only [StateT.run_pure, pure_bind]
                            exact ih _ _ _ ⟨rfl, hSpk, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                              hSec, hSpkC, hSendC, rfl, rfl⟩
                        | some ss =>
                            simp only [stateT_run_lift_unit, StateT.run_bind,
                              StateT.run_pure, bind_assoc, pure_bind]
                            cases st₂.sessions.find? _ with
                            | none =>
                                congr 1; funext dkR
                                exact ih _ _ _ ⟨rfl, hSpk, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                  hSec, hSpkC, hSendC, rfl, rfl⟩
                            | some _ =>
                                simp only [pure_bind]
                                exact ih _ _ _ ⟨rfl, hSpk, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                  hSec, hSpkC, hSendC, rfl, rfl⟩)
          | testSession sid =>
              simp only [activeKemHybridStep, activeDispatch, hSess, hResp, hSec]
              cases st₂.sessions.find? fun s => s.sid == sid with
              | some e =>
                  simp only [stateT_run_ite]
                  split_ifs <;> simp only [StateT.run_pure, pure_bind]
                  · exact ih _ _ _ ⟨hPr, hSpk, hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, rfl,
                      hSpkC, hSendC, hRecvC, hPrf⟩
                  · exact ih _ _ _ ⟨hPr, hSpk, hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, rfl,
                      hSpkC, hSendC, hRecvC, hPrf⟩
                  · exact ih _ _ _ hA
              | none =>
                  cases st₂.respSessions.find? fun r => r.sid == sid with
                  | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                  | some r =>
                      simp only [stateT_run_ite]
                      split_ifs <;> simp only [StateT.run_pure, pure_bind]
                      · exact ih _ _ _ ⟨hPr, hSpk, hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, rfl,
                          hSpkC, hSendC, hRecvC, hPrf⟩
                      · exact ih _ _ _ ⟨hPr, hSpk, hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, rfl,
                          hSpkC, hSendC, hRecvC, hPrf⟩
                      · exact ih _ _ _ hA
          | roQuery sec =>
              cases roMode <;>
                (simp only [activeKemHybridStep, activeDispatch, Bool.false_eq_true, ↓reduceIte,
                  StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
          | revealDhSecrets =>
              have hSks : st₁.spkBundles.map (fun p => p.2.spkSk) =
                  st₂.spkBundles.map (fun p => p.2.spkSk) := by
                clear *- hSpk
                generalize st₁.sendCnt = sc, st₁.spkBundles = l1, st₂.spkBundles = l2 at hSpk ⊢
                induction hSpk with
                | nil => rfl
                | cons hHd _ ihL => simp [hHd.2.2.1, ihL]
              cases allowRevealDh with
              | false =>
                  simp only [activeKemHybridStep, activeDispatch, Bool.false_eq_true, ↓reduceIte,
                    StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              | true =>
                  simp only [activeKemHybridStep, activeDispatch, ↓reduceIte, hPr, hSks, hOpk,
                    hSess, StateT.run_pure, pure_bind]
                  exact ih _ _ _ hA
          | revealSessionKey sid =>
              simp only [activeKemHybridStep, activeDispatch, hSess, hResp]
              cases st₂.sessions.find? fun s => s.sid == sid with
              | some e =>
                  simp only [stateT_run_ite]
                  split_ifs <;> simp only [StateT.run_pure, pure_bind]
                  · exact ih _ _ _ hA
                  · exact ih _ _ _ ⟨hPr, hSpk, hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, hSec,
                      hSpkC, hSendC, hRecvC, hPrf⟩
              | none =>
                  cases st₂.respSessions.find? fun r => r.sid == sid with
                  | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                  | some r =>
                      simp only [stateT_run_ite]
                      split_ifs <;> simp only [StateT.run_pure, pure_bind]
                      · exact ih _ _ _ hA
                      · exact ih _ _ _ ⟨hPr, hSpk, hOpk, hAdv, rfl, rfl, hU1, hU2, hSeen, hSec,
                          hSpkC, hSendC, hRecvC, hPrf⟩
          | registerKey sk =>
              simp only [activeKemHybridStep, activeDispatch, stateT_run_ite]
              split_ifs <;> simp only [StateT.run_pure, pure_bind]
              · exact ih _ _ _ ⟨hPr, hSpk, hOpk, congrArg (P.pow8 (P.x25519Base sk) :: ·) hAdv,
                  hSess, hResp, hU1, hU2, hSeen, hSec, hSpkC, hSendC, hRecvC, hPrf⟩
              · exact ih _ _ _ hA
          | revealSpkSk u j =>
              simp only [activeKemHybridStep, activeDispatch]
              rcases spksAgreeFrom_find? hSpk (fun p => p.1 == (u.val, j.val))
                (fun _ _ h1 _ _ _ _ _ _ _ => by simp [h1]) with ⟨hN1, hN2⟩ | ⟨p1, p2, hF1, hF2, _, _, hSk, _, _, _, _, _, _⟩
              · rw [hN1, hN2]; simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              · rw [hF1, hF2]; dsimp only; rw [hSk]
                simp only [StateT.run_pure, pure_bind]
                have hSpkMap : SpksAgreeFrom st₁.sendCnt
                    (st₁.spkBundles.map fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))
                    (st₂.spkBundles.map fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) := by
                  clear *- hSpk
                  generalize st₁.sendCnt = sc, st₁.spkBundles = l1, st₂.spkBundles = l2 at hSpk ⊢
                  induction hSpk with
                  | nil => exact List.Forall₂.nil
                  | cons hHd _ ihL =>
                      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hHd
                      refine List.Forall₂.cons ?_ ihL
                      dsimp only; rw [h1]
                      split_ifs
                      · exact ⟨rfl, h2, h3, h4, h5, h6, h7, rfl, h9⟩
                      · exact ⟨rfl, h2, h3, h4, h5, h6, h7, h8, h9⟩
                exact ih _ _ _ ⟨hPr, hSpkMap, hOpk, hAdv, hSess, hResp, hU1, hU2, hSeen, hSec,
                  hSpkC, hSendC, hRecvC, hPrf⟩

/-! ### Algebraic splitting of `genNormalSlotsLean.go` and `sampleAllFutureSlots` -/

private theorem genNormalSlotsLean_go_add (P : Primitives) (pqPk : Bytes)
    (a b idx : Nat) (acc : List ActiveKemSlot) :
    genNormalSlotsLean.go P pqPk (a + b) idx acc =
      (genNormalSlotsLean.go P pqPk a idx acc >>= fun acc' =>
        genNormalSlotsLean.go P pqPk b (idx + a) acc') := by
  induction a generalizing idx acc with
  | zero => simp [genNormalSlotsLean.go]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [genNormalSlotsLean.go, bind_assoc]
      congr 1; funext coins; congr 1; funext randSs
      cases P.kemEncaps pqPk coins with
      | none =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (idx + 1) acc
      | some p =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc)

private theorem genNormalSlotsLean_go_append (P : Primitives) (pqPk : Bytes)
    (k idx : Nat) (acc₁ acc₂ : List ActiveKemSlot) :
    genNormalSlotsLean.go P pqPk k idx (acc₁ ++ acc₂) =
      (genNormalSlotsLean.go P pqPk k idx acc₁ >>= fun out => pure (out ++ acc₂)) := by
  induction k generalizing idx acc₁ with
  | zero => simp [genNormalSlotsLean.go]
  | succ k ih =>
      simp only [genNormalSlotsLean.go, bind_assoc]
      congr 1; funext coins; congr 1; funext randSs
      cases P.kemEncaps pqPk coins with
      | none => exact ih (idx + 1) acc₁
      | some p => exact ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc₁)

private theorem genNormalSlotsLean_go_sIdx_bounds (P : Primitives) (pqPk : Bytes)
    (idx_lo k idx : Nat) (acc out : List ActiveKemSlot)
    (hAcc : ∀ sl ∈ acc, idx_lo ≤ sl.sIdx ∧ sl.sIdx < idx)
    (hLo : idx_lo ≤ idx)
    (hOut : out ∈ support (genNormalSlotsLean.go P pqPk k idx acc)) :
    ∀ sl ∈ out, idx_lo ≤ sl.sIdx ∧ sl.sIdx < idx + k := by
  induction k generalizing idx acc with
  | zero =>
      simp only [genNormalSlotsLean.go, mem_support_pure_iff] at hOut
      subst hOut; simpa using hAcc
  | succ k ih =>
      simp only [genNormalSlotsLean.go, mem_support_bind_iff] at hOut
      rcases hOut with ⟨coins, _, randSs, _, hRest⟩
      cases hE : P.kemEncaps pqPk coins with
      | none =>
          rw [hE] at hRest
          have h := ih (idx + 1) acc (fun sl hsl => ⟨(hAcc sl hsl).1, Nat.lt_succ_of_lt (hAcc sl hsl).2⟩)
            (Nat.le_succ_of_le hLo) hRest
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      | some p =>
          rw [hE] at hRest
          have h := ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc)
            (fun sl hsl => by
              rcases List.mem_cons.mp hsl with rfl | hsl'
              · exact ⟨hLo, Nat.lt_succ_self _⟩
              · exact ⟨(hAcc sl hsl').1, Nat.lt_succ_of_lt (hAcc sl hsl').2⟩)
            (Nat.le_succ_of_le hLo) hRest
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem find?_append_left_of_lt {l₁ l₂ : List ActiveKemSlot} {c : Nat}
    (hL₂ : ∀ sl ∈ l₂, sl.sIdx < c) :
    SlotsAgreeFrom c (l₁ ++ l₂) l₁ := by
  intro i hi
  induction l₁ with
  | nil =>
      simp only [List.nil_append, List.find?_nil]
      rw [List.find?_eq_none]
      intro sl hsl
      have := hL₂ sl hsl
      simp [beq_iff_eq]; omega
  | cons x xs ih =>
      simp only [List.cons_append, List.find?_cons]
      cases x.sIdx == i <;> simp [ih]

private theorem find?_append_singleton_of_gt {l : List ActiveKemSlot} {sl : ActiveKemSlot}
    (hL : ∀ x ∈ l, sl.sIdx < x.sIdx) :
    (l ++ [sl]).find? (fun x => x.sIdx == sl.sIdx) = some sl := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hNe : (x.sIdx == sl.sIdx) = false := by
        have := hL x List.mem_cons_self; simp; omega
      simp [hNe, ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]

private def sampleAllFutureSlots (P : Primitives) (M_send sendCnt : Nat) :
    List ((Nat × Nat) × SpkBundleEntry) → ProbComp (List (List ActiveKemSlot))
  | [] => pure []
  | (_, b) :: bs => do
      let slots ← genNormalSlotsLean.go P b.pqspkPk (M_send - sendCnt) sendCnt []
      let rest ← sampleAllFutureSlots P M_send sendCnt bs
      pure (slots :: rest)

private def peelStep (P : Primitives) (sendCnt : Nat) (b : SpkBundleEntry) :
    ProbComp (List ActiveKemSlot) := do
  let coins ← sampleBytes32
  let randSs ← sampleBytes32
  match P.kemEncaps b.pqspkPk coins with
  | none => pure []
  | some (ss0, ct) => pure [⟨sendCnt, ct, ss0, randSs⟩]

private def samplePeelSteps (P : Primitives) (sendCnt : Nat) :
    List ((Nat × Nat) × SpkBundleEntry) → ProbComp (List (List ActiveKemSlot))
  | [] => pure []
  | (_, b) :: bs => do
      let h ← peelStep P sendCnt b
      let t ← samplePeelSteps P sendCnt bs
      pure (h :: t)

private theorem sampleAllFutureSlots_support (P : Primitives) (M_send sendCnt : Nat)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (ss : List (List ActiveKemSlot))
    (h : ss ∈ support (sampleAllFutureSlots P M_send sendCnt bs)) :
    ss.length = bs.length ∧ ∀ slots ∈ ss, ∀ sl ∈ slots, sendCnt ≤ sl.sIdx := by
  induction bs generalizing ss with
  | nil =>
      simp only [sampleAllFutureSlots, mem_support_pure_iff] at h; subst h
      exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons hd tl ih =>
      simp only [sampleAllFutureSlots, mem_support_bind_iff, mem_support_pure_iff] at h
      rcases h with ⟨slots, hSlots, rest, hRest, rfl⟩
      obtain ⟨hLen, hAll⟩ := ih rest hRest
      refine ⟨by simp [hLen], fun s hs sl hsl => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact (genNormalSlotsLean_go_sIdx_bounds P hd.2.pqspkPk sendCnt (M_send - sendCnt) sendCnt [] s
          (fun _ hm => nomatch hm) le_rfl hSlots sl hsl).1
      · exact hAll s hs' sl hsl

private theorem samplePeelSteps_support (P : Primitives) (sendCnt : Nat)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (hs : List (List ActiveKemSlot))
    (h : hs ∈ support (samplePeelSteps P sendCnt bs)) :
    hs.length = bs.length ∧ ∀ slots ∈ hs, ∀ sl ∈ slots, sl.sIdx = sendCnt := by
  induction bs generalizing hs with
  | nil =>
      simp only [samplePeelSteps, mem_support_pure_iff] at h; subst h
      exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons hd tl ih =>
      simp only [samplePeelSteps, mem_support_bind_iff, mem_support_pure_iff] at h
      rcases h with ⟨hdS, hHd, tlS, hTl, rfl⟩
      obtain ⟨hLen, hAll⟩ := ih tlS hTl
      refine ⟨by simp [hLen], fun s hs' sl hsl => ?_⟩
      rcases List.mem_cons.mp hs' with rfl | hMem
      · simp only [peelStep, mem_support_bind_iff] at hHd
        rcases hHd with ⟨c, _, r, _, hE⟩
        split at hE
        · simp only [mem_support_pure_iff] at hE; subst hE; cases hsl
        · simp only [mem_support_pure_iff] at hE; subst hE
          rcases List.mem_singleton.mp hsl with rfl; rfl
      · exact hAll s hMem sl hsl

private theorem sampleAllFutureSlots_peel (P : Primitives) (M_send sendCnt : Nat)
    (hLt : sendCnt < M_send) (bs : List ((Nat × Nat) × SpkBundleEntry)) :
    sampleAllFutureSlots P M_send sendCnt bs =ᵈ
      (do
        let heads ← samplePeelSteps P sendCnt bs
        let tails ← sampleAllFutureSlots P M_send (sendCnt + 1) bs
        pure (List.zipWith (· ++ ·) tails heads)) := by
  induction bs with
  | nil => simp [sampleAllFutureSlots, samplePeelSteps]
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      have hSub : M_send - sendCnt = 1 + (M_send - (sendCnt + 1)) := by omega
      have hOne : genNormalSlotsLean.go P b.pqspkPk (M_send - sendCnt) sendCnt [] =
          (do
            let hdS ← peelStep P sendCnt b
            let tlS ← genNormalSlotsLean.go P b.pqspkPk (M_send - (sendCnt + 1)) (sendCnt + 1) []
            pure (tlS ++ hdS)) := by
        rw [hSub, genNormalSlotsLean_go_add]
        simp only [genNormalSlotsLean.go, peelStep, bind_assoc]
        congr 1; funext coins; congr 1; funext randSs
        cases P.kemEncaps b.pqspkPk coins with
        | none => simp
        | some p =>
            have hA := genNormalSlotsLean_go_append P b.pqspkPk (M_send - (sendCnt + 1)) (sendCnt + 1)
              [] [⟨sendCnt, p.2, p.1, randSs⟩]
            simpa [Nat.add_comm] using hA
      simp only [sampleAllFutureSlots, samplePeelSteps, hOne, bind_assoc]
      refine EvalDistEq.bind_right (peelStep P sendCnt b) fun hdS => ?_
      refine EvalDistEq.trans (EvalDistEq.bind_right _ fun tlS =>
        EvalDistEq.bind_left ih _) ?_
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.trans (evalDistEq_bind_bind_swap _ (samplePeelSteps P sendCnt tl) _) ?_
      refine EvalDistEq.bind_right _ fun restH => ?_
      refine EvalDistEq.bind_right _ fun tlS => ?_
      refine EvalDistEq.bind_right _ fun restT => ?_
      simp only [List.zipWith_cons_cons]
      rfl

private theorem zipSpks_zipWith_agreeFrom (P : Primitives) (sendCnt : Nat)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (tails heads : List (List ActiveKemSlot))
    (hLenT : tails.length = bs.length) (hLenH : heads.length = bs.length)
    (hHeads : ∀ s ∈ heads, ∀ sl ∈ s, sl.sIdx = sendCnt) :
    SpksAgreeFrom (sendCnt + 1) (zipSpks P bs (List.zipWith (· ++ ·) tails heads))
      (zipSpks P bs tails) := by
  induction bs generalizing tails heads with
  | nil => exact List.Forall₂.nil
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      cases tails with
      | nil => simp at hLenT
      | cons t0 ts =>
          cases heads with
          | nil => simp at hLenH
          | cons h0 hs =>
              simp only [List.zipWith_cons_cons, zipSpks]
              refine List.Forall₂.cons ?_
                (ih ts hs (by simpa using hLenT) (by simpa using hLenH)
                  (fun s hMem => hHeads s (List.mem_cons_of_mem _ hMem)))
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
              exact find?_append_left_of_lt fun sl hsl => by
                rw [hHeads h0 List.mem_cons_self sl hsl]; exact Nat.lt_succ_self _

/-- When `bs.find? (fun p => pqPk == p.2.pqspkPk) = some (_, bHit)` and every bundle in `bs` has
well-formed `pqspkPk.length = kyberPkLen`, sampling `heads ← samplePeelSteps P sendCnt bs` and
reading only the matched bundle's slot at `sendCnt` (`(ct, ss0)`) has the exact same distribution as
sampling `coins ← sampleBytes32` and running `P.kemEncaps pqPk coins`. -/
private theorem evalDist_peel_find_matched {α : Type} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (sendCnt : Nat) (pqPk : Bytes)
    (bs : List ((Nat × Nat) × SpkBundleEntry))
    (hWfB : ∀ p ∈ bs, p.2.pqspkPk.length = kyberPkLen)
    (tails : List (List ActiveKemSlot))
    (hLenT : tails.length = bs.length)
    (hTails : ∀ s ∈ tails, ∀ sl ∈ s, sendCnt + 1 ≤ sl.sIdx)
    (k : Option ActiveKemSlot → ProbComp α)
    (hKIndep : ∀ s₁ s₂, (∀ sl₁, s₁ = some sl₁ → ∃ sl₂, s₂ = some sl₂ ∧ sl₁.ct = sl₂.ct ∧ sl₁.ss0 = sl₂.ss0) →
      (s₁ = none ↔ s₂ = none) → k s₁ = k s₂)
    (hHit : (bs.find? fun p => pqPk == p.2.pqspkPk).isSome = true) :
    (samplePeelSteps P sendCnt bs >>= fun heads =>
      k (match (zipSpks P bs (List.zipWith (· ++ ·) tails heads)).find? fun p => pqPk == p.2.pqPk with
         | none => none
         | some (_, bE) => bE.revSlots.find? fun sl => sl.sIdx == sendCnt)) =ᵈ
    (sampleBytes32 >>= fun coins =>
      k (match P.kemEncaps pqPk coins with
         | none => none
         | some (ss0, ct) => some ⟨sendCnt, ct, ss0, []⟩)) := by
  induction bs generalizing tails with
  | nil => simp at hHit
  | cons hd tl ih =>
      rcases hd with ⟨kIdx, b⟩
      cases tails with
      | nil => simp at hLenT
      | cons t0 ts =>
          simp only [List.find?_cons] at hHit
          simp only [samplePeelSteps, bind_assoc]
          cases hEq : (pqPk == b.pqspkPk) with
          | true =>
              have hPqEq : pqPk = b.pqspkPk := beq_iff_eq.mp hEq
              have hBlen : b.pqspkPk.length = kyberPkLen := hWfB (kIdx, b) List.mem_cons_self
              simp only [List.zipWith_cons_cons, zipSpks, List.find?_cons, hEq, pure_bind]
              refine EvalDistEq.trans (EvalDistEq.bind_right (peelStep P sendCnt b) fun hdS =>
                evalDistEq_bind_const (samplePeelSteps P sendCnt tl) _) ?_
              unfold peelStep
              simp only [bind_assoc]
              refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hCoins => ?_
              have hIsSome := hP.kemEncaps_isSome b.pqspkPk coins hBlen
                (length_of_mem_support_sampleBytes32 hCoins)
              rw [hPqEq]
              cases hEnc : P.kemEncaps b.pqspkPk coins with
              | none => simp [hEnc] at hIsSome
              | some p =>
                  rcases p with ⟨ss0, ct⟩
                  refine EvalDistEq.trans (EvalDistEq.bind_right sampleBytes32 fun randSs => ?_)
                    (evalDistEq_bind_const sampleBytes32 _)
                  have hF : (t0 ++ [(⟨sendCnt, ct, ss0, randSs⟩ : ActiveKemSlot)]).find? (fun sl => sl.sIdx == sendCnt) =
                      some (⟨sendCnt, ct, ss0, randSs⟩ : ActiveKemSlot) :=
                    find?_append_singleton_of_gt (sl := ⟨sendCnt, ct, ss0, randSs⟩) fun x hx =>
                      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hTails t0 List.mem_cons_self x hx)
                  simp only [pure_bind, hF]
                  rw [hKIndep (some ⟨sendCnt, ct, ss0, randSs⟩) (some ⟨sendCnt, ct, ss0, []⟩)
                    (fun _ h => by cases h; exact ⟨_, rfl, rfl, rfl⟩) (by simp)]
          | false =>
              simp only [hEq] at hHit
              simp only [List.zipWith_cons_cons, zipSpks, List.find?_cons, hEq, pure_bind]
              refine EvalDistEq.trans (evalDistEq_bind_const (peelStep P sendCnt b) _) ?_
              exact ih (fun p hp => hWfB p (List.mem_cons_of_mem _ hp)) ts
                (by simpa using hLenT) (fun s hs => hTails s (List.mem_cons_of_mem _ hs)) hHit

private theorem accept_guards_equiv {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (isOpk : Bool)
    (_k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (hHdrPre : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
      hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) = true)
    (replayOk : Bool) :
    let accInp : AcceptKeysInput := {
      ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
      spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
      opkBSk? := if isOpk then some oEntry.opkSk else none,
      pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
      trustedPeer := true, replayOk := replayOk, hdr := hdr }
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
    let z32 := List.replicate 32 (0 : UInt8)
    let dhOk := (dh1 != z32) && (dh2 != z32) && (dh3 != z32) &&
      match dh4? with | none => true | some d4 => d4 != z32
    ((SignalPqxdh.Model.acceptKeys P accInp).isSome && (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) =
      ((hdr.kemCt.length == kyberCtLen) && replayOk && P.isCanonical hdr.ekAPk && dhOk &&
        (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) := by
  simp only [Bool.and_eq_true] at hHdrPre
  obtain ⟨⟨⟨⟨_, _⟩, hOpkId⟩, hIkL⟩, hEkL⟩ := hHdrPre
  dsimp only
  unfold SignalPqxdh.Model.acceptKeys
  simp only [hIkL, hEkL, guard, ↓reduceIte, Option.pure_def]
  cases replayOk with
  | false => simp
  | true =>
      simp only [↓reduceIte, Bool.and_true]
      cases hCan : P.isCanonical hdr.ekAPk with
      | false => simp
      | true =>
          simp only [↓reduceIte, Bool.and_true]
          cases h1 : (P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) with
          | false => simp
          | true =>
              simp only [↓reduceIte, Bool.true_and]
              cases h2 : (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) with
              | false => simp
              | true =>
                  simp only [↓reduceIte, Bool.true_and]
                  cases h3 : (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0) with
                  | false => simp
                  | true =>
                      simp only [↓reduceIte, Bool.true_and]
                      cases isOpk with
                      | false =>
                          have hOpkNone : hdr.opkId? = none := by simpa using hOpkId
                          simp only [hOpkNone, Bool.false_eq_true, ↓reduceIte, dhOptNonZero,
                            Bool.and_true]
                          cases hCtL : (hdr.kemCt.length == kyberCtLen) with
                          | false =>
                              have hNone : P.kemDecaps bEntry.pqspkSk hdr.kemCt = none :=
                                hP.kemDecaps_len_reject bEntry.pqspkSk hdr.kemCt (by simpa [beq_iff_eq] using hCtL)
                              simp [hNone]
                          | true =>
                              simp only [↓reduceIte, Bool.true_and]
                              cases P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> simp
                      | true =>
                          have hOpkSome : hdr.opkId? = some (UInt32.ofNat ol) := by simpa using hOpkId
                          simp only [hOpkSome, ↓reduceIte, Bind.bind, Option.bind_some, dhOptNonZero]
                          by_cases h4 : (P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0) = true
                          · simp only [h4, ↓reduceIte, Bool.and_true, Option.bind_some]
                            cases hCtL : (hdr.kemCt.length == kyberCtLen) with
                            | false =>
                                have hNone : P.kemDecaps bEntry.pqspkSk hdr.kemCt = none :=
                                  hP.kemDecaps_len_reject bEntry.pqspkSk hdr.kemCt (by simpa [beq_iff_eq] using hCtL)
                                simp [hNone]
                            | true =>
                                simp only [↓reduceIte, Bool.true_and, Option.bind_some]
                                cases P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> simp
                          · have h4f : (P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0) = false :=
                              Bool.eq_false_iff.mpr h4
                            simp only [h4f, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
                              Bool.false_and, failure, Option.bind_none, Option.isSome_none]

private theorem hndlModeImpl_preserves_secb {S : Setup} (P : Primitives)
    (roMode allowRevealDh : Bool) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ (st : KeyIndState S) (b' : Bool) (st' : KeyIndState S),
      (b', st') ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          hndlModeImpl S P roMode allowRevealDh) oa).run st) →
      st'.secb = st.secb := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st b' st' h
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at h
      exact h.2.symm ▸ rfl
  | query_bind q cont ih =>
      intro st b' st' h
      rw [simulateQ_bind, simulateQ_query] at h
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind,
        mem_support_bind_iff] at h
      rcases h with ⟨⟨r, st1⟩, hStep, hCont⟩
      have hEq1 : st1.secb = st.secb := by
        cases q with
        | inl u =>
            simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
              StateT.run_monadLift, monadLift_self, mem_support_bind_iff, mem_support_pure_iff,
              Prod.mk.injEq] at hStep
            rcases hStep with ⟨_, _, _, rfl⟩; rfl
        | inr kq =>
            simp only [QueryImpl.add_apply_inr] at hStep
            by_cases hT : ∀ sid, kq ≠ .testSession sid
            · have hInd := hndlModeImpl_secb_indep P roMode allowRevealDh kq hT st st.secb
              have hEqSt : { st with secb := st.secb } = st := rfl
              rw [hEqSt] at hInd
              rw [hInd, mem_support_bind_iff] at hStep
              rcases hStep with ⟨⟨r0, st0⟩, _, hP⟩
              rw [mem_support_pure_iff] at hP
              injection hP with _ hSt1
              cases hSt1; rfl
            · push Not at hT
              rcases hT with ⟨sid, rfl⟩
              simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl,
                stateT_run_ite, StateT.run_bind, StateT.run_get, StateT.run_pure,
                pure_bind] at hStep
              split_ifs at hStep
              · rw [mem_support_pure_iff] at hStep; injection hStep with _ hS; exact hS ▸ rfl
              all_goals
                cases hFS : st.sessions.find? (fun e => e.sid == sid) with
                | some e =>
                    simp only [hFS, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                      mem_support_pure_iff, Prod.mk.injEq] at hStep
                    cases hStep.2; rfl
                | none =>
                    simp only [hFS] at hStep
                    cases hFR : st.respSessions.find? (fun r => r.sid == sid) with
                    | none =>
                        simp only [hFR, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hStep
                        cases hStep.2; rfl
                    | some r =>
                        simp only [hFR, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                          mem_support_pure_iff, Prod.mk.injEq] at hStep
                        cases hStep.2; rfl
      exact (ih r st1 b' st' hCont).trans hEq1

private theorem activeKemHybridImpl_preserves_secb {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ (st : ActiveCoreState S) (b' : Bool) (st' : ActiveCoreState S),
      (b', st') ∈ support ((simulateQ
        (activeKemHybridImpl P M_send roMode allowRevealDh kCutoff) oa).run st) →
      st'.secb = st.secb := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st b' st' h
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at h
      exact h.2.symm ▸ rfl
  | query_bind q cont ih =>
      intro st b' st' h
      rw [simulateQ_bind, simulateQ_query] at h
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind,
        mem_support_bind_iff] at h
      rcases h with ⟨⟨r, st1⟩, hStep, hCont⟩
      have hEq1 : st1.secb = st.secb := by
        cases q with
        | inl u =>
            simp only [activeKemHybridImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
              QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
              mem_support_pure_iff, Prod.mk.injEq] at hStep
            rcases hStep with ⟨_, _, _, rfl⟩; rfl
        | inr kq =>
            simp only [activeKemHybridImpl, QueryImpl.add_apply_inr, StateT.run_mk,
              activeKemHybridStep, mem_support_bind_iff, mem_support_pure_iff] at hStep
            rcases hStep with ⟨⟨⟨r0, st0⟩, u0⟩, hD, hEq⟩
            injection hEq with _ hSt1
            cases hSt1
            exact ActiveEval.activeDispatch_preserves_secb hD
      exact (ih r st1 b' st' hCont).trans hEq1

set_option maxHeartbeats 800000 in
/-- **Hop 0 (`hndlModeExp =ᵈ activeKemHybridExp ... 0`):**
Exact zero-error equivalence between the real 3-mode handshake experiment `hndlModeExp` and the
creation-order KEM hybrid `H_0` (`kCutoff = 0`), under `CryptoWellFormedPrimitivesδ P`. -/
theorem evalDist_hndlModeExp_eq_activeKemHybrid0 {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    hndlModeExp S P roMode allowRevealDh hybridCheck A.1 =ᵈ
      activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1 0 := by
  let M_send := activeMSend S b
  let realImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
    hndlModeImpl S P roMode allowRevealDh
  let h0Impl := activeKemHybridImpl (S := S) P M_send roMode allowRevealDh 0
  have hMain : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (qOn qTot qSend : Nat) (st : KeyIndState S),
      oa.IsQueryBoundP isKeyIndOnlineQuery qOn →
      oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot →
      oa.IsQueryBoundP isKeyIndSendQuery qSend →
      RealStateWf P st →
      st.sessions.length + min (min qOn qTot) qSend ≤ M_send →
      ((simulateQ realImpl oa).run st >>= fun (b', finalSt) =>
        if !modeAllTestedClean P hybridCheck finalSt then $ᵗ Bool else pure (b' == finalSt.secb)) =ᵈ
      (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun slotLists =>
        (simulateQ h0Impl oa).run (liftActiveState P st slotLists) >>= fun (b', finalSt) =>
          if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
        intro qOn qTot qSend st _ _ _ _ _
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        refine EvalDistEq.trans ?_
          (EvalDistEq.bind_right (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles)
            fun slotLists => by
              rw [lift_allTestedClean P hybridCheck st slotLists])
        refine (evalDistEq_bind_const (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles) _).symm.trans ?_
        cases modeAllTestedClean P hybridCheck st <;> rfl
    | query_bind q cont ih =>
        intro qOn qTot qSend st hBOn hBTot hBSend hWf hSendLe
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot hBSend
        cases q with
        | inl u =>
            rw [simulateQ_bind (impl := realImpl), simulateQ_query (impl := realImpl)]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, realImpl,
              QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
              StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
            have hR : (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun slotLists =>
                (simulateQ h0Impl (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= cont)).run (liftActiveState P st slotLists) >>=
                  fun (b', finalSt) =>
                    if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) =ᵈ
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
                  sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun slotLists =>
                    (simulateQ h0Impl (cont v)).run (liftActiveState P st slotLists) >>= fun (b', finalSt) =>
                      if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) := by
              have hStep : ∀ slotLists,
                  ((simulateQ h0Impl (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= cont)).run (liftActiveState P st slotLists) >>=
                    fun (b', finalSt) =>
                      if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) =
                  ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
                    (simulateQ h0Impl (cont v)).run (liftActiveState P st slotLists) >>= fun (b', finalSt) =>
                      if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) := by
                intro slotLists
                rw [simulateQ_bind (impl := h0Impl), simulateQ_query (impl := h0Impl)]
                simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, h0Impl,
                  activeKemHybridImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
                  QueryImpl.ofLift_apply, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                  bind_assoc, pure_bind]
                rfl
              simp only [hStep]
              exact evalDistEq_bind_bind_swap _ _ _
            refine EvalDistEq.trans (EvalDistEq.bind_right _ fun v => ?_) hR.symm
            exact ih v qOn qTot qSend st
              (by have h := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at h; exact h)
              (by have h := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h)
              (by have h := hBSend.2 v; simp only [isKeyIndSendQuery, ↓reduceIte] at h; exact h)
              hWf hSendLe
        | inr kq =>
            have hTotPos : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
            let qOn' := if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn
            let qTot' := qTot - 1
            let qSend' := if isKeyIndSendQuery (.inr kq) then qSend - 1 else qSend
            have hBO' : ∀ r, (cont r).IsQueryBoundP isKeyIndOnlineQuery qOn' := hBOn.2
            have hBT' : ∀ r, (cont r).IsQueryBoundP (fun q => isGameQuery q = true) qTot' := hBTot.2
            have hBS' : ∀ r, (cont r).IsQueryBoundP isKeyIndSendQuery qSend' := hBSend.2
            have hSendLeSame : st.sessions.length + min (min qOn' qTot') qSend' ≤ M_send := by
              dsimp only [qOn', qTot', qSend']; split_ifs <;> omega
            have hSendLt : isKeyIndSendQuery (.inr kq) → st.sessions.length < M_send := fun hS => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by
                cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hS ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hS)
              omega
            have hSendLeInc : isKeyIndSendQuery (.inr kq) →
                (st.sessions.length + 1) + min (min qOn' qTot') qSend' ≤ M_send := fun hS => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by
                cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hS ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hS)
              dsimp only [qOn', qTot', qSend']; simp only [hO, hS, ↓reduceIte]; omega
            -- Helper for pure-or-sampling queries that leave `st.spkBundles` and `st.sessions.length` unchanged
            rw [simulateQ_bind (impl := realImpl), simulateQ_query (impl := realImpl)]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, realImpl,
              QueryImpl.add_apply_inr, StateT.run_bind, bind_assoc]
            have hRStep : ∀ slotLists,
                ((simulateQ h0Impl (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= cont)).run (liftActiveState P st slotLists) >>=
                  fun (b', finalSt) =>
                    if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) =
                (activeKemHybridStep P M_send roMode allowRevealDh 0 kq (liftActiveState P st slotLists) >>=
                  fun (resp, st') =>
                    (simulateQ h0Impl (cont resp)).run st' >>= fun (b', finalSt) =>
                      if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) := by
              intro slotLists
              rw [simulateQ_activeKemHybridImpl_inr]
              simp only [bind_assoc]
              rfl
            simp only [hRStep]
            cases kq with
            | initPrin u =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, activeKemHybridStep,
                  stateT_run_ite, activeDispatch, liftActiveState, list_any_map_eq,
                  StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                split_ifs
                · simp only [StateT.run_pure, pure_bind]
                  exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                · simp only [stateT_run_lift_unit, StateT.run_monadLift,
                    monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                  refine EvalDistEq.trans (evalDistEq_bind_right_of_mem_support sampleBytes32 fun sk hSk => ?_)
                    (evalDistEq_bind_bind_swap _ sampleBytes32 _).symm
                  have hWf' : RealStateWf P { st with principals := (u.val, ⟨sk, P.x25519Base sk, sk, P.x25519Base sk, false⟩) :: st.principals } :=
                    ⟨fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact ⟨length_of_mem_support_sampleBytes32 hSk, rfl, rfl, rfl⟩
                      · exact hWf.1 x hx', hWf.2.1, hWf.2.2.1, hWf.2.2.2⟩
                  exact ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame
            | corruptIK u =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl,
                  activeKemHybridStep, activeDispatch, liftActiveState, list_find?_map_eq,
                  StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                cases hF : st.principals.find? fun p => p.1 == u.val with
                | none =>
                    simp only [Option.map_none, StateT.run_pure, pure_bind]
                    exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                | some hit =>
                    have hEqS := (hWf.1 hit (List.mem_of_find?_eq_some hF)).2.2.1
                    have hMapPr : (st.principals.map fun (idx, e) => (idx, ActivePrin.mk e.secIKA0 e.ikAPk (P.pow8 e.ikAPk) e.corrupted)).map
                        (fun (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) =
                        (st.principals.map fun (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)).map
                          (fun (idx, e) => (idx, ActivePrin.mk e.secIKA0 e.ikAPk (P.pow8 e.ikAPk) e.corrupted)) := by
                      rw [List.map_map, List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp; split_ifs <;> rfl
                    simp only [Option.map_some, hEqS, hMapPr, StateT.run_bind, StateT.run_set,
                      StateT.run_pure, pure_bind]
                    have hWf' : RealStateWf P { st with principals := st.principals.map fun (idx, e) =>
                        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e) } :=
                      ⟨fun x hx => by rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hy, rfl⟩; dsimp only; split_ifs <;> exact hWf.1 (idx, e) hy,
                       hWf.2.1, hWf.2.2.1, hWf.2.2.2⟩
                    exact ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame
            | genSPK u j =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl,
                  activeKemHybridStep, stateT_run_ite, activeDispatch, StateT.run_bind,
                  StateT.run_get, bind_assoc, pure_bind]
                have hAnyEq : ∀ ss, (liftActiveState P st ss).spkBundles.any (fun p => p.1 == (u.val, j.val)) =
                    st.spkBundles.any (fun p => p.1 == (u.val, j.val)) :=
                  fun ss => zipSpks_any_key P st.spkBundles ss (· == (u.val, j.val))
                have hFindEq : ∀ ss, (liftActiveState P st ss).principals.find? (fun p => p.1 == u.val) =
                    (st.principals.find? fun p => p.1 == u.val).map fun (idx, e) =>
                      (idx, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) :=
                  fun ss => list_find?_map_eq _ _ _
                simp only [hAnyEq, hFindEq]
                split_ifs
                · simp only [StateT.run_pure, pure_bind]
                  exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                · cases hF : st.principals.find? fun p => p.1 == u.val with
                  | none =>
                      simp only [Option.map_none, StateT.run_pure, pure_bind]
                      exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                  | some hit =>
                      rcases hit with ⟨uIdx, uEntry⟩
                      have hEqS := (hWf.1 (uIdx, uEntry) (List.mem_of_find?_eq_some hF)).2.2.1
                      simp only [Option.map_some, stateT_run_lift_unit, StateT.run_bind,
                        StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
                        bind_assoc, pure_bind]
                      have hSwapAll :
                          (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun slotLists =>
                            sampleBytes32 >>= fun spkSk => sampleRandom64 >>= fun rSpk =>
                            sampleKemKeyGen P >>= fun kp => genNormalSlotsLean P M_send kp.1 >>= fun slots =>
                            sampleRandom64 >>= fun rPq =>
                              (simulateQ h0Impl (cont (.bundleResp
                                { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
                                  spkSig := P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk,
                                  opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := kp.1,
                                  pqspkSig := P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq }))).run
                                { liftActiveState P st slotLists with
                                  spkBundles := ((u.val, j.val),
                                    { bIdx := st.spkBundles.length, spkSk, spkPk := P.x25519Base spkSk,
                                      spkPkP8 := P.pow8 (P.x25519Base spkSk), pqSk := kp.2, pqPk := kp.1,
                                      revealed := false, revSlots := slots }) :: (liftActiveState P st slotLists).spkBundles,
                                  spkCnt := st.spkBundles.length + 1 } >>= fun (b', finalSt) =>
                                if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) =ᵈ
                          (sampleBytes32 >>= fun spkSk => sampleRandom64 >>= fun rSpk =>
                            sampleKemKeyGen P >>= fun kp => sampleRandom64 >>= fun rPq =>
                            genNormalSlotsLean.go P kp.1 (M_send - st.sessions.length) st.sessions.length [] >>= fun fut =>
                            sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun slotLists =>
                              (simulateQ h0Impl (cont (.bundleResp
                                { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
                                  spkSig := P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk,
                                  opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := kp.1,
                                  pqspkSig := P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq }))).run
                                (liftActiveState P
                                  { st with spkBundles := ((u.val, j.val),
                                      { spkSk, spkPk := P.x25519Base spkSk,
                                        spkSig := P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk,
                                        pqspkSk := kp.2, pqspkPk := kp.1,
                                        pqspkSig := P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq }) :: st.spkBundles }
                                  (fut :: slotLists)) >>= fun (b', finalSt) =>
                                if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) := by
                        refine EvalDistEq.trans (evalDistEq_bind_bind_swap _ sampleBytes32 _) ?_
                        refine EvalDistEq.bind_right sampleBytes32 fun spkSk => ?_
                        refine EvalDistEq.trans (evalDistEq_bind_bind_swap _ sampleRandom64 _) ?_
                        refine EvalDistEq.bind_right sampleRandom64 fun rSpk => ?_
                        refine EvalDistEq.trans (evalDistEq_bind_bind_swap _ (sampleKemKeyGen P) _) ?_
                        refine EvalDistEq.bind_right (sampleKemKeyGen P) fun kp => ?_
                        have hSplit : genNormalSlotsLean P M_send kp.1 =
                            (genNormalSlotsLean.go P kp.1 st.sessions.length 0 [] >>= fun past =>
                              genNormalSlotsLean.go P kp.1 (M_send - st.sessions.length) st.sessions.length [] >>= fun fut =>
                                pure (fut ++ past)) := by
                          unfold genNormalSlotsLean
                          have hAdd : M_send = st.sessions.length + (M_send - st.sessions.length) := by omega
                          conv_lhs => rw [hAdd, genNormalSlotsLean_go_add]
                          simp only [Nat.zero_add]
                          congr 1; funext past
                          simpa using genNormalSlotsLean_go_append P kp.1 (M_send - st.sessions.length)
                            st.sessions.length [] past
                        have hMid :
                            (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun slotLists =>
                              genNormalSlotsLean P M_send kp.1 >>= fun slots =>
                              sampleRandom64 >>= fun rPq =>
                                (simulateQ h0Impl (cont (.bundleResp
                                  { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
                                    spkSig := P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk,
                                    opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := kp.1,
                                    pqspkSig := P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq }))).run
                                  { liftActiveState P st slotLists with
                                    spkBundles := ((u.val, j.val),
                                      { bIdx := st.spkBundles.length, spkSk, spkPk := P.x25519Base spkSk,
                                        spkPkP8 := P.pow8 (P.x25519Base spkSk), pqSk := kp.2, pqPk := kp.1,
                                        revealed := false, revSlots := slots }) :: (liftActiveState P st slotLists).spkBundles,
                                    spkCnt := st.spkBundles.length + 1 } >>= fun (b', finalSt) =>
                                  if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) =ᵈ
                            (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun slotLists =>
                              genNormalSlotsLean.go P kp.1 st.sessions.length 0 [] >>= fun _ =>
                              genNormalSlotsLean.go P kp.1 (M_send - st.sessions.length) st.sessions.length [] >>= fun fut =>
                              sampleRandom64 >>= fun rPq =>
                                (simulateQ h0Impl (cont (.bundleResp
                                  { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
                                    spkSig := P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk,
                                    opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := kp.1,
                                    pqspkSig := P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq }))).run
                                  (liftActiveState P
                                    { st with spkBundles := ((u.val, j.val),
                                        { spkSk, spkPk := P.x25519Base spkSk,
                                          spkSig := P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk,
                                          pqspkSk := kp.2, pqspkPk := kp.1,
                                          pqspkSig := P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq }) :: st.spkBundles }
                                    (fut :: slotLists)) >>= fun (b', finalSt) =>
                                  if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) := by
                          refine EvalDistEq.bind_right (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles) fun slotLists => ?_
                          rw [hSplit]; simp only [bind_assoc, pure_bind]
                          refine evalDistEq_bind_right_of_mem_support _ fun past hPast =>
                            EvalDistEq.bind_right _ fun fut =>
                            EvalDistEq.bind_right sampleRandom64 fun rPq => ?_
                          have hAgree : StateAgreeH0
                              { liftActiveState P st slotLists with
                                spkBundles := ((u.val, j.val),
                                  { bIdx := st.spkBundles.length, spkSk, spkPk := P.x25519Base spkSk,
                                    spkPkP8 := P.pow8 (P.x25519Base spkSk), pqSk := kp.2, pqPk := kp.1,
                                    revealed := false, revSlots := fut ++ past }) :: (liftActiveState P st slotLists).spkBundles,
                                spkCnt := st.spkBundles.length + 1 }
                              (liftActiveState P
                                { st with spkBundles := ((u.val, j.val),
                                    { spkSk, spkPk := P.x25519Base spkSk,
                                      spkSig := P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk,
                                      pqspkSk := kp.2, pqspkPk := kp.1,
                                      pqspkSig := P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq }) :: st.spkBundles }
                                (fut :: slotLists)) := by
                            refine ⟨rfl, List.Forall₂.cons ?_ (by
                              dsimp only [liftActiveState]
                              generalize zipSpks P st.spkBundles slotLists = l
                              induction l with
                              | nil => exact List.Forall₂.nil
                              | cons _ _ ihL =>
                                  exact List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ ihL),
                              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
                            exact find?_append_left_of_lt fun sl hsl => by
                              have hB := genNormalSlotsLean_go_sIdx_bounds P kp.1 0 st.sessions.length 0 [] past
                                (fun _ hm => nomatch hm) le_rfl hPast sl hsl
                              simpa [liftActiveState] using hB.2
                          rw [activeKemHybrid0_irrel_slots P M_send roMode allowRevealDh hybridCheck _ _ _ hAgree]
                        refine hMid.trans ?_
                        refine EvalDistEq.trans (EvalDistEq.bind_right _ fun slotLists =>
                            evalDistEq_bind_const _ _) ?_
                        refine EvalDistEq.trans (evalDistEq_bind_bind_swap _ _ _) ?_
                        refine EvalDistEq.trans (EvalDistEq.bind_right _ fun fut =>
                          evalDistEq_bind_bind_swap _ sampleRandom64 _) ?_
                        exact evalDistEq_bind_bind_swap _ sampleRandom64 _
                      refine EvalDistEq.trans ?_ hSwapAll.symm
                      refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun spkSk hSpkSk =>
                        EvalDistEq.bind_right sampleRandom64 fun rSpk =>
                        evalDistEq_bind_right_of_mem_support (sampleKemKeyGen P) fun kp hKp =>
                        EvalDistEq.bind_right sampleRandom64 fun rPq => ?_
                      have hKpV : kp.1.length = kyberPkLen ∧ kp.2.length = 3168 := by
                        simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at hKp
                        rcases hKp with ⟨seed, _, rfl⟩; exact hP.kemKeyGen_valid seed
                      have hWf' : RealStateWf P
                          { st with spkBundles := ((u.val, j.val),
                              { spkSk, spkPk := P.x25519Base spkSk,
                                spkSig := P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk,
                                pqspkSk := kp.2, pqspkPk := kp.1,
                                pqspkSig := P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq }) :: st.spkBundles } :=
                        ⟨hWf.1, fun x hx => by
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact ⟨length_of_mem_support_sampleBytes32 hSpkSk, rfl, hKpV.1, hKpV.2⟩
                          · exact hWf.2.1 x hx', hWf.2.2.1, hWf.2.2.2⟩
                      rw [hEqS]
                      simpa only [sampleAllFutureSlots, bind_assoc, pure_bind] using
                        ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame
            | genOPK u j o =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl,
                  activeKemHybridStep, stateT_run_ite, activeDispatch, liftActiveState,
                  list_any_map_eq, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                split_ifs
                · simp only [StateT.run_pure, pure_bind]
                  exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                · simp only [stateT_run_lift_unit, StateT.run_monadLift,
                    monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                  refine EvalDistEq.trans (evalDistEq_bind_right_of_mem_support sampleBytes32 fun sk hSk => ?_)
                    (evalDistEq_bind_bind_swap _ sampleBytes32 _).symm
                  have hWf' : RealStateWf P { st with opkEntries := ((u.val, j.val, o.val), ⟨sk, P.x25519Base sk, false⟩) :: st.opkEntries } :=
                    ⟨hWf.1, hWf.2.1, fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact ⟨length_of_mem_support_sampleBytes32 hSk, rfl⟩
                      · exact hWf.2.2.1 x hx', hWf.2.2.2⟩
                  exact ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame
            | initiateOPK u i bu | initiateNoOPK u i bu =>
                let mySid : SessionId S := by
                  first | exact SessionId.sendOPK u i | exact SessionId.sendNoOPK u i
                have hSendQ : isKeyIndSendQuery (.inr (by first | exact KeyIndQuery.initiateOPK u i bu | exact KeyIndQuery.initiateNoOPK u i bu)) := by
                  simp [isKeyIndSendQuery]
                have hLtM : st.sessions.length < M_send := hSendLt (by simp [isKeyIndSendQuery])
                have hIncLe : (st.sessions.length + 1) + min (min qOn' qTot') qSend' ≤ M_send :=
                  hSendLeInc (by simp [isKeyIndSendQuery])
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, runKeyIndInitiate,
                  activeKemHybridStep, stateT_run_ite, activeDispatch, activeInitiateCore,
                  StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                have hSessAny : ∀ ss (sid : SessionId S),
                    (liftActiveState P st ss).sessions.any (fun s => s.sid == sid) =
                      st.sessions.any (fun s => s.sid == sid) :=
                  fun ss sid => by unfold liftActiveState; rw [list_any_map_eq]; rfl
                have hPrinF : ∀ ss, (liftActiveState P st ss).principals.find? (fun p => p.1 == u.val) =
                    (st.principals.find? fun p => p.1 == u.val).map fun (idx, e) =>
                      (idx, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) :=
                  fun ss => list_find?_map_eq _ _ _
                simp only [hSessAny, hPrinF, lift_koskBundleOk, lift_resolveSigPk P st hWf,
                  lift_isHonestUncorrupted, lift_checkBundleProv]
                cases hOB : bu.opkB? <;>
                  simp only [Option.isSome_none, Option.isSome_some, Option.isNone_none,
                    Option.isNone_some, Bool.not_false,
                    Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
                all_goals
                  try (simp only [StateT.run_pure, pure_bind]
                       exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                all_goals
                  cases hDupS : st.sessions.any (fun s => s.sid == _) with
                    | true =>
                        simp only [Bool.not_true, Bool.and_false, Bool.not_false, ↓reduceIte,
                          StateT.run_pure, pure_bind]
                        exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                    | false =>
                        simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
                        cases hFindU : st.principals.find? fun p => p.1 == u.val with
                        | none =>
                            cases hLenOk : ((bu.ikB.length == 32) && (bu.spkB.length == 32) &&
                              (bu.pqspkB.length == kyberPkLen) &&
                              match bu.opkB? with | none => true | some (_, opk) => opk.length == 32) <;>
                              (simp only [hOB] at hLenOk
                               simp only [hLenOk, Bool.not_true, Bool.not_false,
                                 Bool.false_eq_true, ↓reduceIte, Option.map_none, StateT.run_pure,
                                 pure_bind, ite_self]
                               exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                        | some uPair =>
                            rcases uPair with ⟨uIdx, uEntry⟩
                            cases hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bu with
                            | false =>
                                cases hLenOk : ((bu.ikB.length == 32) && (bu.spkB.length == 32) &&
                                  (bu.pqspkB.length == kyberPkLen) &&
                                  match bu.opkB? with | none => true | some (_, opk) => opk.length == 32) <;>
                                  (simp only [hOB] at hLenOk
                                   simp only [hLenOk, Bool.not_true, Bool.not_false,
                                     Bool.false_eq_true, ↓reduceIte, Option.map_some,
                                     StateT.run_pure, pure_bind, ite_self]
                                   exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                            | true =>
                                obtain ⟨hIk32, hSpk32, hOpk32⟩ := koskBundleOk_lens hP hWf bu hKosk
                                simp only [hOB] at hOpk32
                                try simp only [hOpk32, beq_self_eq_true, Bool.and_true]
                                cases hPqLen : (bu.pqspkB.length == kyberPkLen) with
                                | false =>
                                    have hEncNone : ∀ c, P.kemEncaps bu.pqspkB c = none := fun c =>
                                      hP.kemEncaps_len_reject bu.pqspkB c (by simpa [beq_iff_eq] using hPqLen)
                                    simp only [hIk32, hSpk32, beq_self_eq_true,
                                      Bool.and_true, Bool.and_false,
                                      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                      hEncNone, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                      StateT.run_pure, bind_assoc, pure_bind]
                                    refine EvalDistEq.trans (EvalDistEq.bind_right sampleScalar32 fun _ =>
                                      EvalDistEq.bind_right sampleCoins32 fun _ => by
                                        cases hS : (P.sigVerify (resolveSigPk P st.principals bu.ikB) (encodeEC bu.spkB) bu.spkSig &&
                                          P.sigVerify (resolveSigPk P st.principals bu.ikB) (encodeKEM bu.pqspkB) bu.pqspkSig) <;>
                                          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                                            StateT.run_pure, pure_bind] <;> rfl) ?_
                                    refine EvalDistEq.trans (EvalDistEq.bind_right sampleScalar32 fun _ =>
                                      evalDistEq_bind_const sampleCoins32 _) ?_
                                    refine EvalDistEq.trans (evalDistEq_bind_const sampleScalar32 _) ?_
                                    exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                                | true =>
                                    simp only [hIk32, hSpk32, beq_self_eq_true,
                                      Bool.and_true, Bool.not_true, Bool.false_eq_true,
                                      ↓reduceIte, Option.map_some, Option.map_none, stateT_run_ite]
                                    cases hSig : (P.sigVerify (resolveSigPk P st.principals bu.ikB) (encodeEC bu.spkB) bu.spkSig &&
                                        P.sigVerify (resolveSigPk P st.principals bu.ikB) (encodeKEM bu.pqspkB) bu.pqspkSig) with
                                    | false =>
                                        simp only [Bool.not_false, ↓reduceIte, StateT.run_bind,
                                          StateT.run_monadLift, monadLift_self, StateT.run_pure,
                                          bind_assoc, pure_bind]
                                        refine EvalDistEq.trans (EvalDistEq.bind_right sampleScalar32 fun _ =>
                                          evalDistEq_bind_const sampleCoins32 _) ?_
                                        refine EvalDistEq.trans (evalDistEq_bind_const sampleScalar32 _) ?_
                                        exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                                    | true =>
                                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                          stateT_run_lift_unit, StateT.run_bind, StateT.run_monadLift,
                                          monadLift_self, bind_assoc, pure_bind]
                                        -- Swap `sampleScalar32` (`ekASk`) to the outside on the RHS as well!
                                        refine EvalDistEq.trans ?_
                                          (evalDistEq_bind_bind_swap _ sampleBytes32 _).symm
                                        refine EvalDistEq.bind_right sampleBytes32 fun ekASk => ?_
                                        -- Now split on whether `bu.pqspkB` matches any honest bundle in `st.spkBundles`
                                        cases hMatchB : st.spkBundles.find? fun p => bu.pqspkB == p.2.pqspkPk with
                                        | none =>
                                            have hNoHit : ∀ ss, (liftActiveState P st ss).spkBundles.find? (fun p => bu.pqspkB == p.2.pqPk) = none := by
                                              intro ss
                                              unfold liftActiveState
                                              rw [List.find?_eq_none]
                                              have hN := List.find?_eq_none.mp hMatchB
                                              clear *- hN
                                              generalize st.spkBundles = bs at hN ⊢
                                              induction bs generalizing ss with
                                              | nil => intro _ hm; cases hm
                                              | cons hd tl ihL =>
                                                  cases ss <;>
                                                    (intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
                                                     · exact hN hd List.mem_cons_self
                                                     · exact ihL _ (fun y hy => hN y (List.mem_cons_of_mem _ hy)) _ hx')
                                            simp only [hNoHit, stateT_run_lift_unit, StateT.run_bind,
                                              bind_assoc, pure_bind]
                                            refine EvalDistEq.trans ?_
                                              (evalDistEq_bind_bind_swap _ sampleBytes32 _).symm
                                            refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hCoins => ?_
                                            have hEncSome := hP.kemEncaps_isSome bu.pqspkB coins
                                              (beq_iff_eq.mp hPqLen) (length_of_mem_support_sampleBytes32 hCoins)
                                            cases hEnc : P.kemEncaps bu.pqspkB coins with
                                            | none => simp [hEnc] at hEncSome
                                            | some pair =>
                                                rcases pair with ⟨ss, kemCt⟩
                                                simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte,
                                                  stateT_run_lift_unit, StateT.run_bind, StateT.run_monadLift,
                                                  monadLift_self, StateT.run_pure, pure_bind, bind_assoc]
                                                -- Match `drKeyRand` lookup
                                                have hPartEq : ∀ (s0 : KeyIndInitiatorEntry S) ss',
                                                    ((liftActiveState P st ss').respSessions.find? fun r => (liftInitSess P s0).pKeys == r.pKeys) =
                                                      (st.respSessions.find? fun r => keyIndPartner P s0 r).map (liftRespSess P) := by
                                                  intro s0 ss'; unfold liftActiveState; rw [list_find?_map_eq]
                                                  congr 2; funext r; exact lift_pKeys_eq P s0 r
                                                have hFinH : ∀ ss', activeFindHonestPrin (liftActiveState P st ss').principals (P.pow8 bu.ikB) =
                                                    (findHonestPrincipal P st.principals bu.ikB).map fun (idx, e) =>
                                                      (idx, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) :=
                                                  fun ss' => lift_findHonestPrin P st ss' bu.ikB
                                                let dr0 := P.hkdfDerive96 (buildSecrets (P.x25519 uEntry.secIKA0 bu.spkB) (P.x25519 ekASk bu.ikB) (P.x25519 ekASk bu.spkB) (bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk) ss)
                                                let s0 : KeyIndInitiatorEntry S :=
                                                  { sid := mySid,
                                                    honestPeer := isHonestUncorruptedPeer P st.principals bu.ikB,
                                                    peerIkPk := bu.ikB, peerSpkPk := bu.spkB,
                                                    peerOpkPk? := bu.opkB?.map Prod.snd, peerPqspkPk := bu.pqspkB,
                                                    spkHonest := (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).1,
                                                    opkHonest := (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.1,
                                                    pqspkHonest := (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.2,
                                                    ekASk := ekASk, fresh := (isHonestUncorruptedPeer P st.principals bu.ikB).isSome,
                                                    drKeyReal := dr0, drKeyRand := dr0,
                                                    hdr := { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bu.spkId, opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt },
                                                    tested := false }
                                                have hPartRw : ∀ ss',
                                                    ((liftActiveState P st ss').respSessions.find? fun r =>
                                                      { ikAP8 := P.pow8 uEntry.ikAPk, peerIkP8 := P.pow8 bu.ikB,
                                                        peerSpkP8 := P.pow8 bu.spkB,
                                                        peerOpkP8? := bu.opkB?.map (fun x => P.pow8 x.2),
                                                        ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB,
                                                        kemCt := kemCt } == r.pKeys) =
                                                    (st.respSessions.find? fun r => keyIndPartner P s0 r).map (liftRespSess P) := by
                                                  intro ss'
                                                  simpa only [s0, liftInitSess, Option.map_map, Function.comp_def] using hPartEq s0 ss'
                                                simp only [s0, dr0, hOB, Option.map] at hPartRw
                                                simp only [hPartRw, hFinH, keyIndPartnerRandKey?]
                                                -- Peel 1 send step on the RHS (`st.sessions.length → st.sessions.length + 1`) and drop unused heads!
                                                have hPeelR : ∀ (dkR : DRKey) (resp : KeyIndResponse) (sessE : KeyIndInitiatorEntry S),
                                                    (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun slotLists =>
                                                      (simulateQ h0Impl (cont resp)).run
                                                        { liftActiveState P st slotLists with
                                                          sessions := liftInitSess P sessE :: (liftActiveState P st slotLists).sessions,
                                                          sendCnt := st.sessions.length + 1 } >>= fun (b', finalSt) =>
                                                        if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) =ᵈ
                                                    (sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles >>= fun tails =>
                                                      (simulateQ h0Impl (cont resp)).run
                                                        (liftActiveState P { st with sessions := sessE :: st.sessions } tails) >>= fun (b', finalSt) =>
                                                        if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) := by
                                                  intro dkR resp sessE
                                                  refine EvalDistEq.trans (EvalDistEq.bind_left
                                                    (sampleAllFutureSlots_peel P M_send st.sessions.length hLtM st.spkBundles) _) ?_
                                                  simp only [bind_assoc, pure_bind]
                                                  have hMid :
                                                      (samplePeelSteps P st.sessions.length st.spkBundles >>= fun heads =>
                                                        sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles >>= fun tails =>
                                                          (simulateQ h0Impl (cont resp)).run
                                                            { liftActiveState P st (List.zipWith (· ++ ·) tails heads) with
                                                              sessions := liftInitSess P sessE :: (liftActiveState P st (List.zipWith (· ++ ·) tails heads)).sessions,
                                                              sendCnt := st.sessions.length + 1 } >>= fun (b', finalSt) =>
                                                            if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) =ᵈ
                                                      (samplePeelSteps P st.sessions.length st.spkBundles >>= fun _ =>
                                                        sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles >>= fun tails =>
                                                          (simulateQ h0Impl (cont resp)).run
                                                            (liftActiveState P { st with sessions := sessE :: st.sessions } tails) >>= fun (b', finalSt) =>
                                                            if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) := by
                                                    refine evalDistEq_bind_right_of_mem_support _ fun heads hHeads =>
                                                      evalDistEq_bind_right_of_mem_support _ fun tails hTails => ?_
                                                    obtain ⟨hHLen, hHAll⟩ := samplePeelSteps_support P st.sessions.length st.spkBundles heads hHeads
                                                    obtain ⟨hTLen, _⟩ := sampleAllFutureSlots_support P M_send (st.sessions.length + 1) st.spkBundles tails hTails
                                                    have hAg : StateAgreeH0
                                                        { liftActiveState P st (List.zipWith (· ++ ·) tails heads) with
                                                          sessions := liftInitSess P sessE :: (liftActiveState P st (List.zipWith (· ++ ·) tails heads)).sessions,
                                                          sendCnt := st.sessions.length + 1 }
                                                        (liftActiveState P { st with sessions := sessE :: st.sessions } tails) :=
                                                      ⟨rfl, zipSpks_zipWith_agreeFrom P st.sessions.length st.spkBundles tails heads hTLen hHLen hHAll,
                                                       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                    rw [activeKemHybrid0_irrel_slots P M_send roMode allowRevealDh hybridCheck _ _ _ hAg]
                                                  exact hMid.trans (evalDistEq_bind_const _ _)
                                                cases st.respSessions.find? _ with
                                                | none =>
                                                    simp only [Option.map_none, StateT.run_bind, StateT.run_monadLift,
                                                      monadLift_self, StateT.run_set, bind_assoc, pure_bind]
                                                    refine EvalDistEq.trans ?_
                                                      (evalDistEq_bind_bind_swap _ sampleDRKey96 _).symm
                                                    refine EvalDistEq.bind_right sampleDRKey96 fun dkR => ?_
                                                    cases findHonestPrincipal P st.principals bu.ikB with
                                                    | none =>
                                                        simp only [Option.map_none, StateT.run_pure, pure_bind]
                                                        exact (ih _ qOn' qTot' qSend' { st with sessions := _ :: st.sessions }
                                                          (hBO' _) (hBT' _) (hBS' _) hWf hIncLe).trans
                                                          (hPeelR dkR _ _).symm
                                                    | some _ =>
                                                        simp only [Option.map_some, StateT.run_pure, pure_bind]
                                                        exact (ih _ qOn' qTot' qSend' { st with sessions := _ :: st.sessions }
                                                          (hBO' _) (hBT' _) (hBS' _) hWf hIncLe).trans
                                                          (hPeelR dkR _ _).symm
                                                | some rHit =>
                                                    simp only [Option.map_some, liftRespSess, StateT.run_bind,
                                                      StateT.run_set, pure_bind]
                                                    cases findHonestPrincipal P st.principals bu.ikB with
                                                    | none =>
                                                        simp only [Option.map_none, StateT.run_pure, pure_bind]
                                                        exact (ih _ qOn' qTot' qSend' { st with sessions := _ :: st.sessions }
                                                          (hBO' _) (hBT' _) (hBS' _) hWf hIncLe).trans
                                                          (hPeelR rHit.drKeyRand _ _).symm
                                                    | some _ =>
                                                        simp only [Option.map_some, StateT.run_pure, pure_bind]
                                                        exact (ih _ qOn' qTot' qSend' { st with sessions := _ :: st.sessions }
                                                          (hBO' _) (hBT' _) (hBS' _) hWf hIncLe).trans
                                                          (hPeelR rHit.drKeyRand _ _).symm
                                        | some bHit =>
                                            -- Matched honest bundle! Peel 1 step on RHS, swap tails outside, use `evalDist_peel_find_matched`!
                                            have hHitSome : (st.spkBundles.find? fun p => bu.pqspkB == p.2.pqspkPk).isSome = true := by
                                              simp [hMatchB]
                                            refine EvalDistEq.trans ?_
                                              (EvalDistEq.bind_left
                                                (sampleAllFutureSlots_peel P M_send st.sessions.length hLtM st.spkBundles) _).symm
                                            simp only [bind_assoc, pure_bind]
                                            -- Swap `tails` outside `heads` on the RHS
                                            refine EvalDistEq.trans ?_
                                              (evalDistEq_bind_bind_swap (samplePeelSteps P st.sessions.length st.spkBundles)
                                                (sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles) _).symm
                                            let kSlot : List (List ActiveKemSlot) → Option ActiveKemSlot → ProbComp Bool := fun tails sl? =>
                                              match sl? with
                                              | none => pure false
                                              | some slot =>
                                                  (match (liftActiveState P st tails).respSessions.find? fun r =>
                                                      ActivePKeys.mk (P.pow8 uEntry.ikAPk) (P.pow8 bu.ikB) (P.pow8 bu.spkB)
                                                        (bu.opkB?.map fun (_, opk) => P.pow8 opk) (P.x25519Base ekASk) bu.pqspkB slot.ct == r.pKeys with
                                                   | none => sampleDRKey96
                                                   | some r => pure r.drKeyRand) >>= fun dkR =>
                                                  (simulateQ h0Impl (cont (match findHonestPrincipal P st.principals bu.ikB with
                                                    | none => .initUnfreshResp (P.hkdfDerive96 (buildSecrets (P.x25519 uEntry.secIKA0 bu.spkB) (P.x25519 ekASk bu.ikB) (P.x25519 ekASk bu.spkB) (bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk) slot.ss0))
                                                        ⟨uEntry.ikAPk, P.x25519Base ekASk, bu.spkId, bu.opkB?.map Prod.fst, bu.pqspkId, slot.ct⟩
                                                    | some _ => .hdrResp ⟨uEntry.ikAPk, P.x25519Base ekASk, bu.spkId, bu.opkB?.map Prod.fst, bu.pqspkId, slot.ct⟩))).run
                                                    { liftActiveState P st tails with
                                                      sessions :=
                                                        { sid := mySid, fresh := (isHonestUncorruptedPeer P st.principals bu.ikB).isSome,
                                                          spkHon := (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).1,
                                                          opkHon := (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.1,
                                                          pqspkHon := (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.2,
                                                          tested := false, revealed := false,
                                                          pKeys := ⟨P.pow8 uEntry.ikAPk, P.pow8 bu.ikB, P.pow8 bu.spkB,
                                                            bu.opkB?.map fun (_, opk) => P.pow8 opk, P.x25519Base ekASk, bu.pqspkB, slot.ct⟩,
                                                          ekASk, drKeyReal := P.hkdfDerive96 (buildSecrets (P.x25519 uEntry.secIKA0 bu.spkB) (P.x25519 ekASk bu.ikB) (P.x25519 ekASk bu.spkB) (bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk) slot.ss0),
                                                          drKeyRand := dkR } :: (liftActiveState P st tails).sessions,
                                                      sendCnt := st.sessions.length + 1 } >>= fun (b', finalSt) =>
                                                    if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool
                                            refine EvalDistEq.trans (my := sampleBytes32 >>= fun coins =>
                                              sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles >>= fun tails =>
                                                kSlot tails (match P.kemEncaps bu.pqspkB coins with
                                                  | none => none
                                                  | some (ss0, ct) => some { sIdx := st.sessions.length, ct, ss0, randSs := [] })) ?_ ?_
                                            · refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hCoins => ?_
                                              have hEncSome := hP.kemEncaps_isSome bu.pqspkB coins
                                                (beq_iff_eq.mp hPqLen) (length_of_mem_support_sampleBytes32 hCoins)
                                              cases hEnc : P.kemEncaps bu.pqspkB coins with
                                              | none => simp [hEnc] at hEncSome
                                              | some pair =>
                                                  rcases pair with ⟨ss, kemCt⟩
                                                  dsimp only [kSlot]
                                                  simp only [hOB, Option.map_some, Option.map_none,
                                                    evalHkdfOrRo, Bool.not_false, ↓reduceIte,
                                                    StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                                    pure_bind]
                                                  have hPartEq : ∀ (s0 : KeyIndInitiatorEntry S) ss',
                                                      ((liftActiveState P st ss').respSessions.find? fun r => (liftInitSess P s0).pKeys == r.pKeys) =
                                                        (st.respSessions.find? fun r => keyIndPartner P s0 r).map (liftRespSess P) := by
                                                    intro s0 ss'; unfold liftActiveState; rw [list_find?_map_eq]
                                                    congr 2; funext r; exact lift_pKeys_eq P s0 r
                                                  let dr0 := P.hkdfDerive96 (buildSecrets (P.x25519 uEntry.secIKA0 bu.spkB) (P.x25519 ekASk bu.ikB) (P.x25519 ekASk bu.spkB) (bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk) ss)
                                                  let s0 : KeyIndInitiatorEntry S :=
                                                    { sid := mySid,
                                                      honestPeer := isHonestUncorruptedPeer P st.principals bu.ikB,
                                                      peerIkPk := bu.ikB, peerSpkPk := bu.spkB,
                                                      peerOpkPk? := bu.opkB?.map Prod.snd, peerPqspkPk := bu.pqspkB,
                                                      spkHonest := (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).1,
                                                      opkHonest := (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.1,
                                                      pqspkHonest := (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.2,
                                                      ekASk := ekASk, fresh := (isHonestUncorruptedPeer P st.principals bu.ikB).isSome,
                                                      drKeyReal := dr0, drKeyRand := dr0,
                                                      hdr := { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bu.spkId, opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt },
                                                      tested := false }
                                                  have hPartRw : ∀ ss',
                                                      ((liftActiveState P st ss').respSessions.find? fun r =>
                                                        { ikAP8 := P.pow8 uEntry.ikAPk, peerIkP8 := P.pow8 bu.ikB,
                                                          peerSpkP8 := P.pow8 bu.spkB,
                                                          peerOpkP8? := bu.opkB?.map (fun x => P.pow8 x.2),
                                                          ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB,
                                                          kemCt := kemCt } == r.pKeys) =
                                                      (st.respSessions.find? fun r => keyIndPartner P s0 r).map (liftRespSess P) := by
                                                    intro ss'
                                                    simpa only [s0, liftInitSess, Option.map_map, Function.comp_def] using hPartEq s0 ss'
                                                  simp only [s0, dr0, hOB, Option.map] at hPartRw
                                                  simp only [hPartRw, keyIndPartnerRandKey?]
                                                  cases st.respSessions.find? _ with
                                                  | none =>
                                                      simp only [Option.map_none, StateT.run_bind, StateT.run_monadLift,
                                                        monadLift_self, StateT.run_set, bind_assoc, pure_bind]
                                                      refine EvalDistEq.trans ?_
                                                        (evalDistEq_bind_bind_swap _ sampleDRKey96 _).symm
                                                      refine EvalDistEq.bind_right sampleDRKey96 fun dkR => ?_
                                                      cases findHonestPrincipal P st.principals bu.ikB <;>
                                                        (simp only [StateT.run_pure, pure_bind]
                                                         exact ih _ qOn' qTot' qSend' { st with sessions := _ :: st.sessions }
                                                           (hBO' _) (hBT' _) (hBS' _) hWf hIncLe)
                                                  | some rHit =>
                                                      simp only [Option.map_some, liftRespSess, StateT.run_bind, StateT.run_set,
                                                        pure_bind]
                                                      cases findHonestPrincipal P st.principals bu.ikB <;>
                                                        (simp only [StateT.run_pure, pure_bind]
                                                         exact ih _ qOn' qTot' qSend' { st with sessions := _ :: st.sessions }
                                                           (hBO' _) (hBT' _) (hBS' _) hWf hIncLe)
                                            · refine EvalDistEq.symm ?_
                                              refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap _ sampleBytes32 _)
                                              refine evalDistEq_bind_right_of_mem_support _ fun tails hTails => ?_
                                              obtain ⟨hTLen, hTAll⟩ := sampleAllFutureSlots_support P M_send (st.sessions.length + 1) st.spkBundles tails hTails
                                              refine EvalDistEq.trans ?_ (evalDist_peel_find_matched hP st.sessions.length bu.pqspkB
                                                st.spkBundles (fun p hp => (hWf.2.1 p hp).2.2.1) tails hTLen hTAll (kSlot tails)
                                                (fun s₁ s₂ hS hN => by
                                                  cases s₁ with
                                                  | none => rw [hN.mp rfl]
                                                  | some sl1 =>
                                                      obtain ⟨sl2, rfl, h1, h2⟩ := hS sl1 rfl
                                                      simp only [kSlot, h1, h2])
                                                hHitSome)
                                              refine evalDistEq_bind_right_of_mem_support _ fun heads hHeads => ?_
                                              obtain ⟨hHLen, hHAll⟩ := samplePeelSteps_support P st.sessions.length st.spkBundles heads hHeads
                                              have hFound : ∃ kB bE, (zipSpks P st.spkBundles (List.zipWith (· ++ ·) tails heads)).find? (fun p => bu.pqspkB == p.2.pqPk) = some (kB, bE) ∧
                                                  (bE.revSlots.find? fun sl => sl.sIdx == st.sessions.length).isSome = true := by
                                                have hWfSpk := hWf.2.1
                                                clear *- hP hWfSpk hTLen hHLen hTAll hMatchB hHeads
                                                generalize st.spkBundles = bs at hWfSpk hTLen hHLen hMatchB hHeads ⊢
                                                induction bs generalizing tails heads with
                                                | nil => simp at hMatchB
                                                | cons hd tl ihL =>
                                                    rcases hd with ⟨kB, b⟩
                                                    cases tails with | nil => simp at hTLen | cons t0 ts =>
                                                    cases heads with | nil => simp at hHLen | cons h0 hs =>
                                                    simp only [samplePeelSteps, mem_support_bind_iff, mem_support_pure_iff] at hHeads
                                                    rcases hHeads with ⟨h0', h0S, hs', hsS, hEqH⟩
                                                    injection hEqH with hEq0 hEqTl; subst hEq0 hEqTl
                                                    simp only [List.find?_cons] at hMatchB
                                                    cases hEq : (bu.pqspkB == b.pqspkPk) with
                                                    | true =>
                                                        simp only [List.zipWith_cons_cons, zipSpks, List.find?_cons, hEq]
                                                        refine ⟨kB, _, rfl, ?_⟩
                                                        simp only [peelStep, mem_support_bind_iff] at h0S
                                                        rcases h0S with ⟨c, hC, r, _, hE⟩
                                                        have hSome := hP.kemEncaps_isSome b.pqspkPk c
                                                          (hWfSpk (kB, b) List.mem_cons_self).2.2.1
                                                          (length_of_mem_support_sampleBytes32 hC)
                                                        cases hEnc : P.kemEncaps b.pqspkPk c with
                                                        | none => simp [hEnc] at hSome
                                                        | some pair =>
                                                            rw [hEnc, mem_support_pure_iff] at hE; subst hE
                                                            dsimp only
                                                            have hF0 := find?_append_singleton_of_gt (l := t0)
                                                              (sl := { sIdx := st.sessions.length, ct := pair.2, ss0 := pair.1, randSs := r })
                                                              (fun x hx => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hTAll t0 List.mem_cons_self x hx))
                                                            dsimp only at hF0
                                                            rw [hF0]
                                                            rfl
                                                    | false =>
                                                        simp only [hEq] at hMatchB
                                                        simp only [List.zipWith_cons_cons, zipSpks, List.find?_cons, hEq]
                                                        exact ihL ts (fun s hs => hTAll s (List.mem_cons_of_mem _ hs))
                                                          hs (fun p hp => hWfSpk p (List.mem_cons_of_mem _ hp))
                                                          (by simpa using hTLen) (by simpa using hHLen)
                                                          hMatchB hsS
                                              rcases hFound with ⟨kB, bE, hFE, hSlSome⟩
                                              have hFE' : (liftActiveState P st (List.zipWith (· ++ ·) tails heads)).spkBundles.find? (fun p => bu.pqspkB == p.2.pqPk) = some (kB, bE) := hFE
                                              have hSendEq : (liftActiveState P st (List.zipWith (· ++ ·) tails heads)).sendCnt = st.sessions.length := rfl
                                              rw [hFE, hFE', hSendEq]
                                              cases hSl : bE.revSlots.find? fun sl => sl.sIdx == st.sessions.length with
                                              | none => simp [hSl] at hSlSome
                                              | some slot =>
                                                  dsimp only [kSlot]
                                                  have hFinH : activeFindHonestPrin (liftActiveState P st (List.zipWith (· ++ ·) tails heads)).principals (P.pow8 bu.ikB) =
                                                      (findHonestPrincipal P st.principals bu.ikB).map fun (idx, e) =>
                                                        (idx, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) :=
                                                    lift_findHonestPrin P st (List.zipWith (· ++ ·) tails heads) bu.ikB
                                                  simp only [hSl, activeFirstSlotBelow_zero, stateT_run_lift_unit,
                                                    StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                                    hFinH, hOB, Option.map_some, Option.map_none]
                                                  refine EvalDistEq.bind_right _ fun dkR => ?_
                                                  cases findHonestPrincipal P st.principals bu.ikB <;>
                                                    (simp only [Option.map_none, Option.map_some, StateT.run_pure, pure_bind]
                                                     refine ((fun {x y : ProbComp Bool} (h : x = y) => by cases h; exact EvalDistEq.refl x) :
                                                       ∀ {x y : ProbComp Bool}, x = y → x =ᵈ y) ?_
                                                     exact activeKemHybrid0_irrel_slots P M_send roMode allowRevealDh hybridCheck _ _ _
                                                       ⟨rfl, zipSpks_zipWith_agreeFrom P st.sessions.length st.spkBundles tails heads hTLen hHLen hHAll,
                                                        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            | acceptOPK k j o hdr =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl,
                  activeKemHybridStep, stateT_run_ite, activeDispatch, activeAcceptCore,
                  Option.elim, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind,
                  activeFirstSlotBelow_zero, lift_koskSenderOk]
                have hLiftU : ∀ ss, (liftActiveState P st ss).usedRecvOPK = st.usedRecvOPK := fun _ => rfl
                have hLiftSeen : ∀ ss, (liftActiveState P st ss).seenTriples = st.seenKyberBaseKeys := fun _ => rfl
                have hPrinF : ∀ ss, (liftActiveState P st ss).principals.find? (fun p => p.1 == k.val) =
                    (st.principals.find? fun p => p.1 == k.val).map fun (idx, e) =>
                      (idx, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) :=
                  fun ss => list_find?_map_eq _ _ _
                have hOpkF : ∀ ss, (liftActiveState P st ss).opkEntries.find? (fun p => p.1 == (k.val, j.val, o.val)) =
                    (st.opkEntries.find? fun p => p.1 == (k.val, j.val, o.val)).map fun (idx, oe) =>
                      (idx, ⟨oe.opkSk, oe.opkPk, P.pow8 oe.opkPk, oe.consumed⟩) :=
                  fun ss => list_find?_map_eq _ _ _
                simp only [hLiftU, hLiftSeen, hPrinF, hOpkF]
                cases hHdr1 : ((hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
                    (hdr.opkId? == some (UInt32.ofNat o.val)) && (hdr.ikAPk.length == 32) &&
                    (hdr.ekAPk.length == 32)) with
                | false =>
                    simp only [↓reduceIte, hHdr1, Bool.false_and, Bool.not_false,
                      StateT.run_pure, pure_bind]
                    exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                | true =>
                    cases hUsed : st.usedRecvOPK.contains (k.val, j.val, o.val) with
                    | true =>
                        have hAnyU : st.usedRecvOPK.any (fun t => t == (k.val, j.val, o.val)) = true := by
                          simpa [List.contains_iff_exists_mem_beq, List.any_eq_true] using hUsed
                        simp only [↓reduceIte, hHdr1, hAnyU, Bool.not_true, Bool.and_false,
                          Bool.not_false, Bool.false_eq_true, StateT.run_pure, pure_bind]
                        exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                    | false =>
                        have hAnyU : st.usedRecvOPK.any (fun t => t == (k.val, j.val, o.val)) = false := by
                          cases hA : st.usedRecvOPK.any (fun t => t == (k.val, j.val, o.val)) with
                          | false => rfl
                          | true =>
                              have : st.usedRecvOPK.contains (k.val, j.val, o.val) = true := by
                                simpa [List.contains_iff_exists_mem_beq, List.any_eq_true] using hA
                              rw [this] at hUsed; cases hUsed
                        cases hKosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk with
                        | false =>
                            cases hCtL : (hdr.kemCt.length == kyberCtLen) <;>
                              (simp only [↓reduceIte, hHdr1, hAnyU,
                                Bool.and_true, Bool.and_false, Bool.not_false, Bool.not_true,
                                Bool.false_eq_true, StateT.run_pure, pure_bind]
                               exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                        | true =>
                            cases hFindK : st.principals.find? fun p => p.1 == k.val with
                            | none =>
                                cases hCtL : (hdr.kemCt.length == kyberCtLen) <;>
                                  (simp only [↓reduceIte, hHdr1, hAnyU, Option.map_none,
                                    Bool.and_true, Bool.and_false, Bool.not_false,
                                    Bool.not_true, Bool.false_eq_true, StateT.run_pure,
                                    pure_bind]
                                   exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                            | some kPair =>
                                rcases kPair with ⟨kIdx, kEntry⟩
                                cases hFindB : st.spkBundles.find? fun p => p.1 == (k.val, j.val) with
                                | none =>
                                    have hNoB : ∀ ss, (liftActiveState P st ss).spkBundles.find? (fun p => p.1 == (k.val, j.val)) = none :=
                                      fun ss => (zipSpks_find?_key P st.spkBundles ss (· == (k.val, j.val))).mpr hFindB
                                    cases hCtL : (hdr.kemCt.length == kyberCtLen) <;>
                                      (simp only [↓reduceIte, hHdr1, hAnyU,
                                        Option.map_some, hNoB, Bool.and_true, Bool.and_false,
                                        Bool.not_false, Bool.not_true, Bool.false_eq_true,
                                        StateT.run_pure, pure_bind]
                                       exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                                | some bPair =>
                                    rcases bPair with ⟨bKey, bEntry⟩
                                    have hBKey : bKey = (k.val, j.val) := beq_iff_eq.mp (List.find?_some (p := fun (p : (ℕ × ℕ) × SpkBundleEntry) => p.1 == (k.val, j.val)) hFindB)
                                    subst hBKey
                                    cases hFindO : st.opkEntries.find? fun p => p.1 == (k.val, j.val, o.val) with
                                    | none =>
                                        cases hCtL : (hdr.kemCt.length == kyberCtLen) with
                                        | false =>
                                            simp only [↓reduceIte, hHdr1, hAnyU,
                                              Bool.and_true,
                                              Bool.and_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
                                              StateT.run_pure, pure_bind]
                                            exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                                        | true =>
                                            simp only [↓reduceIte, hHdr1, hAnyU,
                                              Option.map_some, Option.map_none, Bool.and_true,
                                              Bool.not_false, Bool.not_true, Bool.false_eq_true,
                                              StateT.run_pure, pure_bind]
                                            refine EvalDistEq.trans (ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame) ?_
                                            refine EvalDistEq.bind_right _ fun ss => ?_
                                            rcases zipSpks_find?_key_some P st.spkBundles ss (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                            have hFB' : (liftActiveState P st ss).spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                            rw [hFB']
                                            simp only [StateT.run_pure, pure_bind]; rfl
                                    | some oPair =>
                                        rcases oPair with ⟨oKey, oEntry⟩
                                        cases hCons : oEntry.consumed with
                                        | true =>
                                            cases hCtL : (hdr.kemCt.length == kyberCtLen) with
                                            | false =>
                                                simp only [↓reduceIte, hHdr1, hAnyU,
                                                  hCons, Bool.and_true,
                                                  Bool.and_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
                                                  StateT.run_pure, pure_bind]
                                                exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                                            | true =>
                                                simp only [↓reduceIte, hHdr1, hAnyU,
                                                  Option.map_some, hCons, Bool.and_true,
                                                  Bool.not_false, Bool.not_true, Bool.false_eq_true,
                                                  StateT.run_pure, pure_bind]
                                                refine EvalDistEq.trans (ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame) ?_
                                                refine EvalDistEq.bind_right _ fun ss => ?_
                                                rcases zipSpks_find?_key_some P st.spkBundles ss (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                have hFB' : (liftActiveState P st ss).spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                rw [hFB']
                                                simp only [StateT.run_pure, pure_bind]; rfl
                                        | false =>
                                            have hContEq : st.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) =
                                                st.seenKyberBaseKeys.any (fun t =>
                                                  t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) := by
                                              rw [Bool.eq_iff_iff, List.contains_iff_exists_mem_beq, List.any_eq_true]
                                              constructor
                                              · rintro ⟨t, ht, hEq⟩
                                                rw [beq_iff_eq] at hEq; subst hEq; exact ⟨_, ht, by simp⟩
                                              · rintro ⟨⟨a, b, c, d⟩, ht, hEq⟩
                                                simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                                                obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hEq
                                                exact ⟨_, ht, by simp⟩
                                            have hRepEq : (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).1 =
                                                (!st.seenKyberBaseKeys.any fun t =>
                                                  t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) := by
                                              unfold checkAndMarkKyberBaseKeySeen
                                              dsimp only; rw [hContEq]
                                              cases st.seenKyberBaseKeys.any _ <;> rfl
                                            have hGuards := accept_guards_equiv hP true k j o.val hdr kEntry bEntry oEntry
                                              (by simpa [↓reduceIte] using hHdr1)
                                              (!st.seenKyberBaseKeys.any fun t =>
                                                t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2)
                                            simp only [↓reduceIte, hHdr1, hAnyU, hCons,
                                              Option.map_some, Bool.true_and, Bool.and_true, Bool.not_false,
                                              Bool.not_true, Bool.false_eq_true]
                                            by_cases hPass : ((hdr.kemCt.length == kyberCtLen) &&
                                                (!st.seenKyberBaseKeys.any fun t =>
                                                  t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) &&
                                                P.isCanonical hdr.ekAPk &&
                                                ((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                                 (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                                 (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0) &&
                                                 (P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0)) &&
                                                (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) = true
                                            · simp only [Bool.and_eq_true] at hPass
                                              obtain ⟨⟨⟨⟨hCtL, hRep⟩, hCan⟩, hDhOk⟩, hDecS⟩ := hPass
                                              have hAccSome : (SignalPqxdh.Model.acceptKeys P
                                                  { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
                                                    spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                                                    opkBSk? := some oEntry.opkSk,
                                                    pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
                                                    trustedPeer := true,
                                                    replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                                                    hdr := hdr }).isSome = true := by
                                                rw [hRepEq, hRep]
                                                have hG := hGuards
                                                simp only [hCtL, hRep, hCan, hDhOk, hDecS, ↓reduceIte, Bool.true_and, Bool.and_eq_true] at hG
                                                exact hG.1
                                              cases hAcc : SignalPqxdh.Model.acceptKeys P _ with
                                              | none => simp [hAcc] at hAccSome
                                              | some _ =>
                                                  cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                                                  | none => simp [hDec] at hDecS
                                                  | some ss =>
                                                      have hTriples : (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 =
                                                          (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.seenKyberBaseKeys := by
                                                        unfold checkAndMarkKyberBaseKeySeen
                                                        dsimp only; rw [hContEq]
                                                        have hAnyF : st.seenKyberBaseKeys.any (fun t =>
                                                            t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) = false := by
                                                          simpa using hRep
                                                        simp [hAnyF]
                                                      have hMapOpk : (st.opkEntries.map fun (idx, oe) => (idx, ActiveOpk.mk oe.opkSk oe.opkPk (P.pow8 oe.opkPk) oe.consumed)).map
                                                          (fun (idx, oe) => if idx == (k.val, j.val, o.val) then (idx, { oe with consumed := true }) else (idx, oe)) =
                                                          (st.opkEntries.map fun (idx, oe) => if idx == (k.val, j.val, o.val) then (idx, { oe with consumed := true }) else (idx, oe)).map
                                                            (fun (idx, oe) => (idx, ActiveOpk.mk oe.opkSk oe.opkPk (P.pow8 oe.opkPk) oe.consumed)) := by
                                                        rw [List.map_map, List.map_map]; congr 1; funext ⟨idx, oe⟩; dsimp; split_ifs <;> rfl
                                                      have hWf' : RealStateWf P
                                                          { st with
                                                            opkEntries := st.opkEntries.map fun (idx, e) =>
                                                              if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e),
                                                            usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK,
                                                            seenKyberBaseKeys := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.seenKyberBaseKeys } :=
                                                        ⟨hWf.1, hWf.2.1, fun x hx => by
                                                          rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hy, rfl⟩
                                                          dsimp only; split_ifs <;> exact hWf.2.2.1 (idx, e) hy, hWf.2.2.2⟩
                                                      simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte,
                                                        recordKeyIndResp, hCtL, Bool.not_true,
                                                        Bool.false_eq_true, StateT.run_bind,
                                                        StateT.run_get, StateT.run_monadLift, monadLift_self,
                                                        StateT.run_set, pure_bind, bind_assoc, hTriples]
                                                      let ent0 : KeyIndRespEntry S :=
                                                        { sid := .recvOPK k j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
                                                          opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
                                                          senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
                                                          drKeyReal := P.hkdfDerive96 (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk) (some (P.x25519 oEntry.opkSk hdr.ekAPk)) ss),
                                                          drKeyRand := P.hkdfDerive96 (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk) (some (P.x25519 oEntry.opkSk hdr.ekAPk)) ss) }
                                                      have hPartS : ∀ ss', (liftActiveState P st ss').sessions.find? (fun s =>
                                                          s.pKeys == ⟨P.pow8 hdr.ikAPk, P.pow8 kEntry.ikAPk, P.pow8 bEntry.spkPk,
                                                            some (P.pow8 oEntry.opkPk), hdr.ekAPk, bEntry.pqspkPk, hdr.kemCt⟩) =
                                                          (st.sessions.find? fun s => keyIndPartner P s ent0).map (liftInitSess P) := by
                                                        intro ss'; unfold liftActiveState; rw [list_find?_map_eq]
                                                        congr 2; funext s; exact lift_pKeys_eq P s ent0
                                                      cases hFindS : st.sessions.find? _ with
                                                      | some sHit =>
                                                          cases hFH : findHonestPrincipal P st.principals hdr.ikAPk with
                                                          | none =>
                                                              simp only [StateT.run_set, StateT.run_pure, pure_bind]
                                                              refine EvalDistEq.trans
                                                                (ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame)
                                                                (EvalDistEq.bind_right _ fun ss' => ?_)
                                                              rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                              have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                              rw [hFB']
                                                              simp only [hRep, hCan, hDhOk, hDec, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                                stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                                                hPartS ss', lift_findHonestPrin P st ss' hdr.ikAPk,
                                                                Option.isSome_map, hFH, Option.isSome_none]
                                                              dsimp only [ent0]
                                                              rw [hFindS]
                                                              simp only [Option.map_some, liftInitSess, pure_bind, liftActiveState, hMapOpk]
                                                              rfl
                                                          | some _ =>
                                                              simp only [StateT.run_set, StateT.run_pure, pure_bind]
                                                              refine EvalDistEq.trans
                                                                (ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame)
                                                                (EvalDistEq.bind_right _ fun ss' => ?_)
                                                              rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                              have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                              rw [hFB']
                                                              simp only [hRep, hCan, hDhOk, hDec, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                                stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                                                hPartS ss', lift_findHonestPrin P st ss' hdr.ikAPk,
                                                                Option.isSome_map, hFH, Option.isSome_some]
                                                              dsimp only [ent0]
                                                              rw [hFindS]
                                                              simp only [Option.map_some, liftInitSess, pure_bind, liftActiveState, hMapOpk]
                                                              rfl
                                                      | none =>
                                                          cases hFH : findHonestPrincipal P st.principals hdr.ikAPk with
                                                          | none =>
                                                              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                                                StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                                                              refine EvalDistEq.trans
                                                                (EvalDistEq.bind_right sampleDRKey96 fun dkR =>
                                                                  ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame) ?_
                                                              dsimp only
                                                              refine (evalDistEq_bind_bind_swap sampleDRKey96 _ _).trans ?_
                                                              refine EvalDistEq.bind_right _ fun ss' => ?_
                                                              rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                              have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                              rw [hFB']
                                                              simp only [hRep, hCan, hDhOk, hDec, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                                stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                                                hPartS ss', lift_findHonestPrin P st ss' hdr.ikAPk,
                                                                Option.isSome_map, hFH, Option.isSome_none]
                                                              dsimp only [ent0]
                                                              rw [hFindS]
                                                              simp only [Option.map_none, liftActiveState, hMapOpk]
                                                              rfl
                                                          | some _ =>
                                                              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                                                StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                                                              refine EvalDistEq.trans
                                                                (EvalDistEq.bind_right sampleDRKey96 fun dkR =>
                                                                  ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame) ?_
                                                              dsimp only
                                                              refine (evalDistEq_bind_bind_swap sampleDRKey96 _ _).trans ?_
                                                              refine EvalDistEq.bind_right _ fun ss' => ?_
                                                              rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                              have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                              rw [hFB']
                                                              simp only [hRep, hCan, hDhOk, hDec, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                                stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                                                hPartS ss', lift_findHonestPrin P st ss' hdr.ikAPk,
                                                                Option.isSome_map, hFH, Option.isSome_some]
                                                              dsimp only [ent0]
                                                              rw [hFindS]
                                                              simp only [Option.map_none, liftActiveState, hMapOpk]
                                                              rfl
                                            · have hPassF : ((hdr.kemCt.length == kyberCtLen) &&
                                                  (!st.seenKyberBaseKeys.any fun t =>
                                                    t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) &&
                                                  P.isCanonical hdr.ekAPk &&
                                                  ((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                                   (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                                   (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0) &&
                                                   (P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0)) &&
                                                  (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) = false :=
                                                Bool.eq_false_iff.mpr hPass
                                              have hRealNone : (SignalPqxdh.Model.acceptKeys P
                                                  { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
                                                    spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                                                    opkBSk? := some oEntry.opkSk,
                                                    pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
                                                    trustedPeer := true,
                                                    replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                                                    hdr := hdr }).isSome = false ∨
                                                  (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome = false := by
                                                rw [hRepEq]
                                                have hG := hGuards
                                                simp only [hPassF, ↓reduceIte] at hG
                                                exact Bool.and_eq_false_iff.mp hG
                                              have hReduce : (SignalPqxdh.Model.acceptKeys P
                                                  { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
                                                    spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                                                    opkBSk? := some oEntry.opkSk,
                                                    pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
                                                    trustedPeer := true,
                                                    replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                                                    hdr := hdr }) = none ∨
                                                  P.kemDecaps bEntry.pqspkSk hdr.kemCt = none := by
                                                rcases hRealNone with h1 | h2
                                                · left; exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h1)
                                                · right; exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h2)
                                              rcases hReduce with hA | hD
                                              · rw [hA]
                                                simp only [StateT.run_pure, pure_bind]
                                                refine EvalDistEq.trans (ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame) ?_
                                                refine EvalDistEq.bind_right _ fun ss' => ?_
                                                cases hCtL : (hdr.kemCt.length == kyberCtLen) with
                                                | false => simp only [Bool.not_false, ↓reduceIte, pure_bind]; rfl
                                                | true =>
                                                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                    rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                    have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                    rw [hFB']
                                                    cases hRep : (!st.seenKyberBaseKeys.any fun t =>
                                                        t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) with
                                                    | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                    | true =>
                                                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                        cases hCan : P.isCanonical hdr.ekAPk with
                                                        | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                        | true =>
                                                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                            cases hDh : ((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                                                (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                                                (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0) &&
                                                                (P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0)) with
                                                            | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                            | true =>
                                                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                                cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                                                                | none => simp only [StateT.run_pure, pure_bind]; rfl
                                                                | some _ => simp only [hCtL, hRep, hCan, hDh, hDec, Option.isSome_some, Bool.and_true] at hPassF; cases hPassF
                                              · rw [hD]
                                                cases SignalPqxdh.Model.acceptKeys P _ <;>
                                                  (simp only [StateT.run_pure, pure_bind]
                                                   refine EvalDistEq.trans (ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame) ?_
                                                   refine EvalDistEq.bind_right _ fun ss' => ?_
                                                   cases hCtL : (hdr.kemCt.length == kyberCtLen) with
                                                   | false => simp only [Bool.not_false, ↓reduceIte, pure_bind]; rfl
                                                   | true =>
                                                       simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                       rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                       have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                       rw [hFB']
                                                       cases hRep : (!st.seenKyberBaseKeys.any fun t =>
                                                           t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) with
                                                       | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                       | true =>
                                                           simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                           cases hCan : P.isCanonical hdr.ekAPk with
                                                           | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                           | true =>
                                                               simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                               cases hDh : ((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                                                   (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                                                   (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0) &&
                                                                   (P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0)) with
                                                               | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                               | true =>
                                                                   simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                                   simp only [hD, StateT.run_pure, pure_bind]; rfl)
            | acceptNoOPK k j l hdr =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl,
                  activeKemHybridStep, stateT_run_ite, activeDispatch, activeAcceptCore,
                  Option.elim, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind,
                  activeFirstSlotBelow_zero, lift_koskSenderOk]
                have hLiftU : ∀ ss, (liftActiveState P st ss).usedRecvNoOPK = st.usedRecvNoOPK := fun _ => rfl
                have hLiftSeen : ∀ ss, (liftActiveState P st ss).seenTriples = st.seenKyberBaseKeys := fun _ => rfl
                have hPrinF : ∀ ss, (liftActiveState P st ss).principals.find? (fun p => p.1 == k.val) =
                    (st.principals.find? fun p => p.1 == k.val).map fun (idx, e) =>
                      (idx, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) :=
                  fun ss => list_find?_map_eq _ _ _
                simp only [hLiftU, hLiftSeen, hPrinF]
                cases hHdr1 : ((hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
                    (hdr.opkId? == none) && (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32)) with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, hHdr1, Bool.false_and, Bool.not_false,
                      StateT.run_pure, pure_bind]
                    exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                | true =>
                    cases hUsed : st.usedRecvNoOPK.contains (k.val, j.val, l.val) with
                    | true =>
                        have hAnyU : st.usedRecvNoOPK.any (fun t => t == (k.val, j.val, l.val)) = true := by
                          simpa [List.contains_iff_exists_mem_beq, List.any_eq_true] using hUsed
                        simp only [Bool.false_eq_true, ↓reduceIte, hHdr1, hAnyU, Bool.not_true,
                          Bool.and_false, Bool.not_false, StateT.run_pure, pure_bind]
                        exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                    | false =>
                        have hAnyU : st.usedRecvNoOPK.any (fun t => t == (k.val, j.val, l.val)) = false := by
                          cases hA : st.usedRecvNoOPK.any (fun t => t == (k.val, j.val, l.val)) with
                          | false => rfl
                          | true =>
                              have : st.usedRecvNoOPK.contains (k.val, j.val, l.val) = true := by
                                simpa [List.contains_iff_exists_mem_beq, List.any_eq_true] using hA
                              rw [this] at hUsed; cases hUsed
                        cases hKosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk with
                        | false =>
                            cases hCtL : (hdr.kemCt.length == kyberCtLen) <;>
                              (simp only [Bool.false_eq_true, ↓reduceIte, hHdr1, hAnyU,
                                Bool.and_true, Bool.and_false, Bool.not_false, Bool.not_true,
                                StateT.run_pure, pure_bind]
                               exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                        | true =>
                            cases hFindK : st.principals.find? fun p => p.1 == k.val with
                            | none =>
                                cases hCtL : (hdr.kemCt.length == kyberCtLen) <;>
                                  (simp only [Bool.false_eq_true, ↓reduceIte, hHdr1, hAnyU,
                                    Option.map_none, Bool.and_true, Bool.and_false,
                                    Bool.not_false, Bool.not_true, StateT.run_pure,
                                    pure_bind]
                                   exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                            | some kPair =>
                                rcases kPair with ⟨kIdx, kEntry⟩
                                cases hFindB : st.spkBundles.find? fun p => p.1 == (k.val, j.val) with
                                | none =>
                                    have hNoB : ∀ ss, (liftActiveState P st ss).spkBundles.find? (fun p => p.1 == (k.val, j.val)) = none :=
                                      fun ss => (zipSpks_find?_key P st.spkBundles ss (· == (k.val, j.val))).mpr hFindB
                                    cases hCtL : (hdr.kemCt.length == kyberCtLen) <;>
                                      (simp only [Bool.false_eq_true, ↓reduceIte, hHdr1, hAnyU,
                                        Option.map_some, hNoB, Bool.and_true, Bool.and_false,
                                        Bool.not_false, Bool.not_true, StateT.run_pure,
                                        pure_bind]
                                       exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                                | some bPair =>
                                    rcases bPair with ⟨bKey, bEntry⟩
                                    have hBKey : bKey = (k.val, j.val) := beq_iff_eq.mp (List.find?_some (p := fun (p : (ℕ × ℕ) × SpkBundleEntry) => p.1 == (k.val, j.val)) hFindB)
                                    subst hBKey
                                    have hContEq : st.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) =
                                        st.seenKyberBaseKeys.any (fun t =>
                                          t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) := by
                                      rw [Bool.eq_iff_iff, List.contains_iff_exists_mem_beq, List.any_eq_true]
                                      constructor
                                      · rintro ⟨t, ht, hEq⟩
                                        rw [beq_iff_eq] at hEq; subst hEq; exact ⟨_, ht, by simp⟩
                                      · rintro ⟨⟨a, b, c, d⟩, ht, hEq⟩
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                                        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hEq
                                        exact ⟨_, ht, by simp⟩
                                    have hRepEq : (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).1 =
                                        (!st.seenKyberBaseKeys.any fun t =>
                                          t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) := by
                                      unfold checkAndMarkKyberBaseKeySeen
                                      dsimp only; rw [hContEq]
                                      cases st.seenKyberBaseKeys.any _ <;> rfl
                                    have hGuards := accept_guards_equiv hP false k j l.val hdr kEntry bEntry
                                      ⟨[], [], false⟩ (by simpa [Bool.false_eq_true, ↓reduceIte] using hHdr1)
                                      (!st.seenKyberBaseKeys.any fun t =>
                                        t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2)
                                    simp only [Bool.false_eq_true, ↓reduceIte, hHdr1, hAnyU,
                                      Option.map_some, Bool.true_and, Bool.and_true, Bool.not_false,
                                      Bool.not_true]
                                    by_cases hPass : ((hdr.kemCt.length == kyberCtLen) &&
                                        (!st.seenKyberBaseKeys.any fun t =>
                                          t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) &&
                                        P.isCanonical hdr.ekAPk &&
                                        ((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                         (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                         (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0)) &&
                                        (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) = true
                                    · simp only [Bool.and_eq_true] at hPass
                                      obtain ⟨⟨⟨⟨hCtL, hRep⟩, hCan⟩, hDhOk⟩, hDecS⟩ := hPass
                                      have hAccSome : (SignalPqxdh.Model.acceptKeys P
                                          { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
                                            spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                                            opkBSk? := none,
                                            pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
                                            trustedPeer := true,
                                            replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                                            hdr := hdr }).isSome = true := by
                                        rw [hRepEq, hRep]
                                        have hG := hGuards
                                        simp only [hCtL, hRep, hCan, hDhOk, hDecS, Bool.false_eq_true, ↓reduceIte,
                                          Bool.and_true] at hG
                                        exact hG
                                      cases hAcc : SignalPqxdh.Model.acceptKeys P _ with
                                      | none => simp [hAcc] at hAccSome
                                      | some _ =>
                                          cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                                          | none => simp [hDec] at hDecS
                                          | some ss =>
                                              have hTriples : (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 =
                                                  (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.seenKyberBaseKeys := by
                                                unfold checkAndMarkKyberBaseKeySeen
                                                dsimp only; rw [hContEq]
                                                have hAnyF : st.seenKyberBaseKeys.any (fun t =>
                                                    t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) = false := by
                                                  simpa using hRep
                                                simp [hAnyF]
                                              simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte,
                                                recordKeyIndResp, hCtL,
                                                Bool.not_true, Bool.false_eq_true, StateT.run_bind,
                                                StateT.run_get, StateT.run_monadLift, monadLift_self,
                                                StateT.run_set, pure_bind, bind_assoc, hTriples]
                                              let ent0 : KeyIndRespEntry S :=
                                                { sid := .recvNoOPK k j l, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
                                                  opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
                                                  senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
                                                  drKeyReal := P.hkdfDerive96 (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk) none ss),
                                                  drKeyRand := P.hkdfDerive96 (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk) none ss) }
                                              have hPartS : ∀ ss', (liftActiveState P st ss').sessions.find? (fun s =>
                                                  s.pKeys == ⟨P.pow8 hdr.ikAPk, P.pow8 kEntry.ikAPk, P.pow8 bEntry.spkPk,
                                                    none, hdr.ekAPk, bEntry.pqspkPk, hdr.kemCt⟩) =
                                                  (st.sessions.find? fun s => keyIndPartner P s ent0).map (liftInitSess P) := by
                                                intro ss'; unfold liftActiveState; rw [list_find?_map_eq]
                                                congr 2; funext s; exact lift_pKeys_eq P s ent0
                                              cases hFindS : st.sessions.find? _ with
                                              | some sHit =>
                                                  cases hFH : findHonestPrincipal P st.principals hdr.ikAPk with
                                                  | none =>
                                                      simp only [StateT.run_set, StateT.run_pure, pure_bind]
                                                      refine EvalDistEq.trans
                                                        (ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                                                        (EvalDistEq.bind_right _ fun ss' => ?_)
                                                      rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                      have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                      rw [hFB']
                                                      simp only [hRep, hCan, hDhOk, hDec, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                        stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                                        hPartS ss', lift_findHonestPrin P st ss' hdr.ikAPk,
                                                        Option.isSome_map, hFH, Option.isSome_none]
                                                      dsimp only [ent0]
                                                      rw [hFindS]
                                                      simp only [Option.map_some, liftInitSess, pure_bind, liftActiveState]
                                                      rfl
                                                  | some _ =>
                                                      simp only [StateT.run_set, StateT.run_pure, pure_bind]
                                                      refine EvalDistEq.trans
                                                        (ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                                                        (EvalDistEq.bind_right _ fun ss' => ?_)
                                                      rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                      have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                      rw [hFB']
                                                      simp only [hRep, hCan, hDhOk, hDec, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                        stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                                        hPartS ss', lift_findHonestPrin P st ss' hdr.ikAPk,
                                                        Option.isSome_map, hFH, Option.isSome_some]
                                                      dsimp only [ent0]
                                                      rw [hFindS]
                                                      simp only [Option.map_some, liftInitSess, pure_bind, liftActiveState]
                                                      rfl
                                              | none =>
                                                  cases hFH : findHonestPrincipal P st.principals hdr.ikAPk with
                                                  | none =>
                                                      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                                        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                                                      refine EvalDistEq.trans
                                                        (EvalDistEq.bind_right sampleDRKey96 fun dkR =>
                                                          ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame) ?_
                                                      dsimp only
                                                      refine (evalDistEq_bind_bind_swap sampleDRKey96 _ _).trans ?_
                                                      refine EvalDistEq.bind_right _ fun ss' => ?_
                                                      rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                      have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                      rw [hFB']
                                                      simp only [hRep, hCan, hDhOk, hDec, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                        stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                                        hPartS ss', lift_findHonestPrin P st ss' hdr.ikAPk,
                                                        Option.isSome_map, hFH, Option.isSome_none]
                                                      dsimp only [ent0]
                                                      rw [hFindS]
                                                      simp only [Option.map_none, liftActiveState]
                                                      rfl
                                                  | some _ =>
                                                      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                                        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                                                      refine EvalDistEq.trans
                                                        (EvalDistEq.bind_right sampleDRKey96 fun dkR =>
                                                          ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame) ?_
                                                      dsimp only
                                                      refine (evalDistEq_bind_bind_swap sampleDRKey96 _ _).trans ?_
                                                      refine EvalDistEq.bind_right _ fun ss' => ?_
                                                      rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                                      have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                                      rw [hFB']
                                                      simp only [hRep, hCan, hDhOk, hDec, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                        stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                                        hPartS ss', lift_findHonestPrin P st ss' hdr.ikAPk,
                                                        Option.isSome_map, hFH, Option.isSome_some]
                                                      dsimp only [ent0]
                                                      rw [hFindS]
                                                      simp only [Option.map_none, liftActiveState]
                                                      rfl
                                    · have hPassF : ((hdr.kemCt.length == kyberCtLen) &&
                                          (!st.seenKyberBaseKeys.any fun t =>
                                            t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) &&
                                          P.isCanonical hdr.ekAPk &&
                                          ((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                           (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                           (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0)) &&
                                          (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) = false :=
                                        Bool.eq_false_iff.mpr hPass
                                      have hRealNone : (SignalPqxdh.Model.acceptKeys P
                                          { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
                                            spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                                            opkBSk? := none,
                                            pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
                                            trustedPeer := true,
                                            replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                                            hdr := hdr }).isSome = false ∨
                                          (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome = false := by
                                        rw [hRepEq]
                                        have hG := hGuards
                                        simp only [hPassF, Bool.false_eq_true, ↓reduceIte, Bool.and_true] at hG
                                        exact Bool.and_eq_false_iff.mp hG
                                      have hReduce : (SignalPqxdh.Model.acceptKeys P
                                          { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
                                            spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                                            opkBSk? := none,
                                            pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
                                            trustedPeer := true,
                                            replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                                            hdr := hdr }) = none ∨
                                          P.kemDecaps bEntry.pqspkSk hdr.kemCt = none := by
                                        rcases hRealNone with h1 | h2
                                        · left; exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h1)
                                        · right; exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h2)
                                      rcases hReduce with hA | hD
                                      · rw [hA]
                                        simp only [StateT.run_pure, pure_bind]
                                        refine EvalDistEq.trans (ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame) ?_
                                        refine EvalDistEq.bind_right _ fun ss' => ?_
                                        cases hCtL : (hdr.kemCt.length == kyberCtLen) with
                                        | false => simp only [Bool.not_false, ↓reduceIte, pure_bind]; rfl
                                        | true =>
                                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                            rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                            have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                            rw [hFB']
                                            cases hRep : (!st.seenKyberBaseKeys.any fun t =>
                                                t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) with
                                            | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                            | true =>
                                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                cases hCan : P.isCanonical hdr.ekAPk with
                                                | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                | true =>
                                                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                    cases hDh : ((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                                        (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                                        (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0)) with
                                                    | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                    | true =>
                                                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                        cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                                                        | none => simp only [StateT.run_pure, pure_bind]; rfl
                                                        | some _ => simp only [hCtL, hRep, hCan, hDh, hDec, Option.isSome_some, Bool.and_true] at hPassF; cases hPassF
                                      · rw [hD]
                                        cases SignalPqxdh.Model.acceptKeys P _ <;>
                                          (simp only [StateT.run_pure, pure_bind]
                                           refine EvalDistEq.trans (ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame) ?_
                                           refine EvalDistEq.bind_right _ fun ss' => ?_
                                           cases hCtL : (hdr.kemCt.length == kyberCtLen) with
                                           | false => simp only [Bool.not_false, ↓reduceIte, pure_bind]; rfl
                                           | true =>
                                               simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                               rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
                                               have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
                                               rw [hFB']
                                               cases hRep : (!st.seenKyberBaseKeys.any fun t =>
                                                   t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) with
                                               | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                               | true =>
                                                   simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                   cases hCan : P.isCanonical hdr.ekAPk with
                                                   | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                   | true =>
                                                       simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                       cases hDh : ((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                                           (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                                           (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0)) with
                                                       | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                                                       | true =>
                                                           simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                           simp only [hD, StateT.run_pure, pure_bind]; rfl)
            | testSession sid =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  activeDispatch, liftActiveState, isKeyIndSessionTestable, list_find?_map_eq,
                  StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                have hFS_eq : (st.sessions.find? fun x => (liftInitSess P x).sid == sid) =
                    (st.sessions.find? fun s => s.sid == sid) := rfl
                have hFR_eq : (st.respSessions.find? fun x => (liftRespSess P x).sid == sid) =
                    (st.respSessions.find? fun r => r.sid == sid) := rfl
                simp only [hFS_eq, hFR_eq]
                rcases Option.eq_none_or_eq_some (st.sessions.find? fun s => s.sid == sid) with hFS | ⟨e, hFS⟩
                · simp only [hFS, Option.map_none]
                  rcases Option.eq_none_or_eq_some (st.respSessions.find? fun r => r.sid == sid) with hFR | ⟨r, hFR⟩
                  · simp only [hFR, Option.map_none, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
                    exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                  · simp only [hFR, Option.map_some, liftRespSess, stateT_run_ite]
                    have hMapR : (st.respSessions.map (liftRespSess P)).map
                        (fun x => if x.sid == sid then { x with tested := true } else x) =
                        (st.respSessions.map fun x => if x.sid == sid then { x with tested := true } else x).map (liftRespSess P) := by
                      rw [List.map_map, List.map_map]; congr 1; funext x; by_cases h : x.sid = sid <;> simp [liftRespSess, h]
                    simp only [hMapR]
                    cases hT : (r.senderHonest && !r.tested && !r.revealed) with
                    | false =>
                        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
                        exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                    | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                          StateT.run_set, StateT.run_pure, pure_bind]
                        rcases Bool.eq_false_or_eq_true st.secb with hSec | hSec <;>
                          (simp only [hSec, Bool.false_eq_true, ↓reduceIte]
                           simpa only [hSec, liftActiveState, List.length_map] using
                             ih _ qOn' qTot' qSend' { st with respSessions := st.respSessions.map fun x =>
                               if x.sid == sid then { x with tested := true } else x }
                               (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame)
                · simp only [hFS, Option.map_some, liftInitSess, stateT_run_ite]
                  have hMapS : (st.sessions.map (liftInitSess P)).map
                      (fun s => if s.sid == sid then { s with tested := true } else s) =
                      (st.sessions.map fun s => if s.sid == sid then { s with tested := true } else s).map (liftInitSess P) := by
                    rw [List.map_map, List.map_map]; congr 1; funext s; by_cases h : s.sid = sid <;> simp [liftInitSess, h]
                  simp only [hMapS]
                  cases hT : (e.fresh && !e.tested && !e.revealed) with
                  | false =>
                      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
                      exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                        StateT.run_set, StateT.run_pure, pure_bind]
                      have hLenEq : (st.sessions.map fun s => if s.sid == sid then { s with tested := true } else s).length =
                          st.sessions.length := List.length_map _
                      rcases Bool.eq_false_or_eq_true st.secb with hSec | hSec <;>
                        (simp only [hSec, Bool.false_eq_true, ↓reduceIte]
                         simpa only [hSec, liftActiveState, hLenEq] using
                           ih _ qOn' qTot' qSend' { st with sessions := st.sessions.map fun s =>
                             if s.sid == sid then { s with tested := true } else s }
                             (hBO' _) (hBT' _) (hBS' _) hWf (hLenEq.symm ▸ hSendLeSame))
            | roQuery sec =>
                cases roMode with
                | false =>
                    simp only [hndlModeImpl, activeKemHybridStep, activeDispatch, Bool.false_eq_true,
                      ↓reduceIte, StateT.run_pure, pure_bind]
                    exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                | true =>
                    simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, evalHkdfOrRo, Bool.not_false,
                      activeKemHybridStep, activeDispatch, ↓reduceIte, StateT.run_bind, StateT.run_get,
                      StateT.run_pure, pure_bind]
                    exact ih _ qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
            | revealDhSecrets =>
                cases allowRevealDh with
                | false =>
                    simp only [hndlModeImpl, activeKemHybridStep, activeDispatch, Bool.false_eq_true,
                      ↓reduceIte, StateT.run_pure, pure_bind]
                    exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                | true =>
                    have hSpkSks : ∀ ss, (zipSpks P st.spkBundles ss).map (fun p => p.2.spkSk) =
                        st.spkBundles.map (fun p => p.2.spkSk) := by
                      intro ss
                      induction st.spkBundles generalizing ss with
                      | nil => rfl
                      | cons hd tl ihL =>
                          rcases hd with ⟨k, b⟩
                          cases ss <;> simp [zipSpks, ihL]
                    simp only [hndlModeImpl, pqxdhKeyIndImpl, Bool.false_eq_true, activeKemHybridStep,
                      activeDispatch, liftActiveState, ↓reduceIte, StateT.run_bind, StateT.run_get,
                      StateT.run_pure, pure_bind, List.map_map, hSpkSks]
                    exact ih _ qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
            | revealSessionKey sid =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  activeDispatch, liftActiveState, list_find?_map_eq, StateT.run_bind, StateT.run_get,
                  bind_assoc, pure_bind]
                have hFS_eq : (st.sessions.find? fun x => (liftInitSess P x).sid == sid) =
                    (st.sessions.find? fun s => s.sid == sid) := rfl
                have hFR_eq : (st.respSessions.find? fun x => (liftRespSess P x).sid == sid) =
                    (st.respSessions.find? fun r => r.sid == sid) := rfl
                simp only [hFS_eq, hFR_eq]
                cases hFS : st.sessions.find? fun s => s.sid == sid with
                | some e =>
                    have hMapS : (st.sessions.map (liftInitSess P)).map
                        (fun s => if s.sid == sid then { s with revealed := true } else s) =
                        (st.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s).map (liftInitSess P) := by
                      rw [List.map_map, List.map_map]; congr 1; funext s; by_cases h : s.sid = sid <;> simp [liftInitSess, h]
                    simp only [Option.map_some, liftInitSess, hMapS, stateT_run_ite]
                    cases he : e.tested with
                    | true =>
                        simp only [↓reduceIte, StateT.run_pure, pure_bind]
                        exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                          StateT.run_pure, pure_bind]
                        have hLenEq : (st.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s).length =
                            st.sessions.length := List.length_map _
                        simpa only [liftActiveState, hLenEq] using
                          ih _ qOn' qTot' qSend' { st with sessions := st.sessions.map fun s =>
                            if s.sid == sid then { s with revealed := true } else s }
                            (hBO' _) (hBT' _) (hBS' _) hWf (hLenEq.symm ▸ hSendLeSame)
                | none =>
                    simp only [Option.map_none]
                    cases hFR : st.respSessions.find? fun r => r.sid == sid with
                    | none =>
                        simp only [Option.map_none, StateT.run_pure, pure_bind]
                        exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                    | some r =>
                        have hMapR : (st.respSessions.map (liftRespSess P)).map
                            (fun x => if x.sid == sid then { x with revealed := true } else x) =
                            (st.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x).map (liftRespSess P) := by
                          rw [List.map_map, List.map_map]; congr 1; funext x; by_cases h : x.sid = sid <;> simp [liftRespSess, h]
                        simp only [Option.map_some, liftRespSess, hMapR, stateT_run_ite]
                        cases hr : r.tested with
                        | true =>
                            simp only [↓reduceIte, StateT.run_pure, pure_bind]
                            exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                        | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                              StateT.run_pure, pure_bind]
                            simpa only [liftActiveState, List.length_map] using
                              ih _ qOn' qTot' qSend' { st with respSessions := st.respSessions.map fun x =>
                                if x.sid == sid then { x with revealed := true } else x }
                                (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
            | registerKey sk =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, registerAdvKey,
                  activeKemHybridStep, stateT_run_ite, activeDispatch, liftActiveState,
                  StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                cases hL : (sk.length == 32) with
                | false =>
                    have hNe : ¬sk.length = 32 := by simpa [beq_iff_eq] using hL
                    simp only [bne_iff_ne, ne_eq, hNe, not_false_eq_true, ↓reduceIte,
                      Bool.false_eq_true, StateT.run_pure, pure_bind]
                    exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                | true =>
                    have hLen32 : sk.length = 32 := beq_iff_eq.mp hL
                    simp only [hLen32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                      StateT.run_bind, StateT.run_set, StateT.run_pure,
                      pure_bind]
                    have hWf' : RealStateWf P { st with advKeys := (sk, P.x25519Base sk) :: st.advKeys } :=
                      ⟨hWf.1, hWf.2.1, hWf.2.2.1, fun x hx => by
                        rcases List.mem_cons.mp hx with rfl | hx'
                        · exact ⟨hLen32, rfl⟩
                        · exact hWf.2.2.2 x hx'⟩
                    exact ih _ qOn' qTot' qSend' _ (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame
            | revealSpkSk u j =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl,
                  activeKemHybridStep, activeDispatch, StateT.run_bind, StateT.run_get,
                  bind_assoc, pure_bind]
                cases hFB : st.spkBundles.find? fun p => p.1 == (u.val, j.val) with
                | none =>
                    have hNoB : ∀ ss, (liftActiveState P st ss).spkBundles.find? (fun p => p.1 == (u.val, j.val)) = none :=
                      fun ss => (zipSpks_find?_key P st.spkBundles ss (· == (u.val, j.val))).mpr hFB
                    simp only [hNoB, StateT.run_pure, pure_bind]
                    exact ih .noneResp qOn' qTot' qSend' st (hBO' _) (hBT' _) (hBS' _) hWf hSendLeSame
                | some bPair =>
                    rcases bPair with ⟨bKey, bEntry⟩
                    have hBKey : bKey = (u.val, j.val) := beq_iff_eq.mp (List.find?_some (p := fun (p : (ℕ × ℕ) × SpkBundleEntry) => p.1 == (u.val, j.val)) hFB)
                    subst hBKey
                    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                    have hWf' : RealStateWf P { st with spkBundles := st.spkBundles.map fun (idx, b) =>
                        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b) } :=
                      ⟨hWf.1, fun x hx => by
                        rcases List.mem_map.mp hx with ⟨⟨idx, b⟩, hy, rfl⟩; dsimp only; split_ifs <;> exact hWf.2.1 (idx, b) hy,
                       hWf.2.2.1, hWf.2.2.2⟩
                    have hFutEq : sampleAllFutureSlots P M_send st.sessions.length
                        (st.spkBundles.map fun (idx, b) =>
                          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) =
                        sampleAllFutureSlots P M_send st.sessions.length st.spkBundles := by
                      clear *-
                      induction st.spkBundles with
                      | nil => rfl
                      | cons hd tl ihL =>
                          rcases hd with ⟨idx, b⟩
                          simp only [List.map_cons]
                          cases h : (idx == (u.val, j.val)) <;>
                            simp only [Bool.false_eq_true, ↓reduceIte, sampleAllFutureSlots, ihL]
                    have hIH := ih (.spkSkResp bEntry.spkSk) qOn' qTot' qSend'
                      { st with spkBundles := st.spkBundles.map fun (idx, b) =>
                          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b) }
                      (hBO' _) (hBT' _) (hBS' _) hWf' hSendLeSame
                    rw [hFutEq] at hIH
                    refine hIH.trans ?_
                    refine EvalDistEq.bind_right _ fun ss => ?_
                    rcases zipSpks_find?_key_some P st.spkBundles ss (u.val, j.val) bEntry hFB with ⟨_, _, hF⟩
                    dsimp only [liftActiveState]
                    rw [hF]
                    simp only [StateT.run_pure, pure_bind, zipSpks_map_reveal, List.length_map]
                    rfl
  -- Assemble outer `$ᵗ Bool`
  unfold hndlModeExp activeKemHybridExp
  refine EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_
  have h0 := hMain A.1.run b.q_on b.q_total S.N_send_tot (KeyIndState.empty S secb)
    A.2.2.2.2.2 A.2.2.2.2.1 A.2.2.1
    ⟨fun _ h => by simp [KeyIndState.empty] at h,
     fun _ h => by simp [KeyIndState.empty] at h,
     fun _ h => by simp [KeyIndState.empty] at h,
     fun _ h => by simp [KeyIndState.empty] at h⟩
    (by simp only [KeyIndState.empty, List.length_nil, Nat.zero_add, M_send, activeMSend,
          ActiveProgs.activeMOn]; omega)
  simp only [KeyIndState.empty, sampleAllFutureSlots, pure_bind] at h0
  refine EvalDistEq.trans ?_ (h0.trans ?_)
  · refine evalDistEq_bind_right_of_mem_support _ fun p hMem => ?_
    have hSec : p.2.secb = secb :=
      hndlModeImpl_preserves_secb P roMode allowRevealDh A.1.run (KeyIndState.empty S secb) p.1 p.2 hMem
    dsimp only; rw [hSec]
  · refine evalDistEq_bind_right_of_mem_support _ fun p hMem => ?_
    have hSec : p.2.secb = secb :=
      activeKemHybridImpl_preserves_secb P M_send roMode allowRevealDh 0 A.1.run
        (ActiveCoreState.empty S secb) p.1 p.2 hMem
    dsimp only; rw [hSec]

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0
