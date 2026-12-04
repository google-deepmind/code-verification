/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
public import Computational.Proofs.Hndl.Pqxdh.PrimSimBase
import Computational.Proofs.GameHop.Rnd
import VCVio.EvalDist.Monad.Basic

/-!
# Hop 2 → Hop 3: Concrete HKDF-SHA256 PRF Hybrid (`HkdfPrf`)

Proves:
1. `evalDist_kemHybridFull_eq_prfHybrid0`: the final KEM hybrid `hndlKemHybridExp S P M A`
   (`M = S.N_spk_tot * S.N_send_tot`) has the exact same output distribution as the initial
   HKDF-PRF hybrid `hndlPrfHybridExp S P 0 A`.
2. `hndlHkdfPrfRed S b A : HkdfPrfAdv` and `hndlHkdfPrfRed_bounded`: explicit straight-line,
   non-rewinding PRF reduction that generates all X25519 keys and Kyber-1024 keys itself (answering
   `.revealDhSecrets` faithfully with exact real scalars) and embeds the single `HkdfPrf` challenge
   at a uniformly chosen pair index `k : Fin M`.
3. `hop3_hkdfPrf_bound`:
   `𝒟[hndlPrfHybridExp S P 0 A.1].boolDist 𝒟[hndlPrfHybridExp S P M A.1] ≤ M * HkdfPrf P (hndlHkdfPrfRed S b A)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf

open scoped ENNReal
open OracleComp OracleSpec
open MeasureTheory (Measure lintegral_congr lintegral_mono lintegral_add_right measure_ne_top)
open SignalPqxdh (Bytes DRKey Setup Primitives PreKeyBundleInput HandshakeHdr AcceptKeysInput
  SessionId PrincipalEntry SpkBundleEntry OpkEntry KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndState KeyIndQuery KeyIndResponse keyIndSpec KeyIndAdversary QueryBudget BoundedAdv
  isGameQuery sampleScalar32 sampleRandom64 sampleCoins32 sampleBytes32 sampleDRKey96
  sampleKemKeyGen encodeEC encodeKEM buildSecrets findHonestPrincipal resolveSigPk isHonestUncorruptedPeer
  koskSenderOk koskBundleOk checkBundleProvenance checkAndMarkKyberBaseKeySeen
  keyIndPartner keyIndPartnerRandKey? recordKeyIndResp isKeyIndSessionTestable registerAdvKey
  pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal PrimQuery PrimBaseSpec primBaseImpl isPrimQuery)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.Hndl.Pqxdh.Defs (allTestedCleanHndl HkdfPrfQuery hkdfPrfSpec
  HkdfPrfAdv hkdfPrfExp HkdfPrf buildDhPrefix buildSecrets_eq_prefix_append
  spkFlatIdx spkFlatIdx_inj sendOpkFlatIdx sendNoOpkFlatIdx sendSlotIdx pairFlatIdx
  hndlRedPrimBudget)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (embedUnifTo primChalQ chalQ
  simulateQ_embedUnifTo simulateQ_embedUnifTo_stateT boolBias_bind_uniformBool_beq_eq_boolDist
  sampleFin boolDist_uniformAvg_telescope sampleFinVec evalDist_sampleFinVec_split_at)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (pairUnflat pairFlatIdx_pairUnflat pairUnflat_pairFlatIdx
  HndlTables sampleHndlTables kemEncAt kemCtAt hasPkCollision hasEkCollision hasCtCollision
  badHndlTable acceptKeysPreChecks findHonestBundleIdx findHonestCtSlot
  findHonestCtSlotBelow_full hndlKemHybridInitiate hndlKemHybridImpl hndlKemHybridExpCoreAt
  hndlKemHybridExpAt hndlKemHybridExp HndlPrfState evalPrfCache liftKeyIndToPrf
  hndlPrfHybridInitiate hndlPrfHybridImpl hndlPrfHybridExpAt hndlPrfHybridExp)
open Computational.Proofs.Hndl.Pqxdh.PrimSimBase (evalPrim IsPrimRightBounded SimPure SimProb
  simulateQ_chalQ_stateT mapFinPrim mapFinPrim_bounded mapFinPrim_simPure mapFinPrim_simProb_const
  sampleKemKeyGenPrim sampleKemKeyGenPrim_bounded sampleKemKeyGenPrim_simProb
  findHonestPrincipalPrim findHonestPrincipalPrim_bounded findHonestPrincipalPrim_simPure
  resolveSigPkPrim resolveSigPkPrim_bounded resolveSigPkPrim_simPure
  koskSenderOkPrim koskSenderOkPrim_bounded koskSenderOkPrim_simPure
  koskBundleOkPrim koskBundleOkPrim_bounded koskBundleOkPrim_simPure
  recordKeyIndRespPrim recordKeyIndRespPrim_bounded recordKeyIndRespPrim_simProb
  acceptKeysPreChecksPrim acceptKeysPreChecksPrim_bounded acceptKeysPreChecksPrim_simPure
  allTestedCleanHndlPrim allTestedCleanHndlPrim_bounded allTestedCleanHndlPrim_simPure
  hasBadPrecompTable StateLenInv stateLenInv_empty StateLenInv.mono
  hndlStepPrimBudget commonStepPrim commonStepPrim_bounded
  finishInitiatePrim finishInitiatePrim_bounded finishInitiateProb finishInitiatePrim_simProb
  dummyUnitImpl stateLenInv_commonStep stateLenInv_finishInitiateProb
  stateLenInv_acceptOPK_tail stateLenInv_acceptNoOPK_tail
  runWithFuel runWithFuel_pure runWithFuel_query_inl_bind runWithFuel_query_inr_bind
  runWithFuel_bounded)

/-! ## 1. Bridge `hndlKemHybridExp S P M A =ᵈ hndlPrfHybridExp S P 0 A` -/

private theorem map_run_simulateQ_stateT_of_step {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {σ₁ σ₂ α : Type} (f : σ₁ → σ₂)
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (hstep : ∀ t s, (fun p => (p.1, f p.2)) <$> (impl₁ t).run s = (impl₂ t).run (f s))
    (oa : OracleComp spec α) (s₀ : σ₁) :
    (fun p => (p.1, f p.2)) <$> (simulateQ impl₁ oa).run s₀ = (simulateQ impl₂ oa).run (f s₀) := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a =>
    simp [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, monadLift_self, StateT.run_bind, map_bind]
    change (do let a ← (impl₁ t).run s₀; (fun p => (p.1, f p.2)) <$> (simulateQ impl₁ (k a.1)).run a.2) =
      (do let p ← (impl₂ t).run (f s₀); (simulateQ impl₂ (k p.1)).run p.2)
    rw [← hstep t s₀, bind_map_left]
    exact bind_congr fun p => ih p.1 p.2

private theorem liftKeyIndToPrf_run_empty {S : Setup} {α : Type}
    (c : StateT (KeyIndState S) ProbComp α) (st : KeyIndState S) :
    (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$> c.run st =
      (liftKeyIndToPrf c).run { base := st, prfCache := [] } := by
  unfold liftKeyIndToPrf
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
    StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp,
    Function.comp_def]

private theorem hndlKemHybridInitiate_full_toPrf (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) :
    (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$>
      (hndlKemHybridInitiate S P (S.N_spk_tot * S.N_send_tot) tbl sid u sSlot bundle).run st =
      (hndlPrfHybridInitiate S P 0 tbl sid u sSlot bundle).run { base := st, prfCache := [] } := by
  unfold hndlKemHybridInitiate hndlPrfHybridInitiate
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hAny : st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hP : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [StateT.run_pure]
    | some uP =>
      cases hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp [StateT.run_pure]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hSig : (P.sigVerify (resolveSigPk P st.principals bundle.ikB)
            (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB)
              (encodeKEM bundle.pqspkB) bundle.pqspkSig) = false
        · simp [hSig, StateT.run_pure]
        · have hSigT : (P.sigVerify (resolveSigPk P st.principals bundle.ikB)
              (encodeEC bundle.spkB) bundle.spkSig &&
              P.sigVerify (resolveSigPk P st.principals bundle.ikB)
                (encodeKEM bundle.pqspkB) bundle.pqspkSig) = true :=
            Bool.eq_true_of_not_eq_false hSig
          simp only [hSigT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
          | none =>
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc,
              pure_bind]
            refine bind_congr fun coins => ?_
            cases hEnc : P.kemEncaps bundle.pqspkB coins with
            | none => simp [StateT.run_pure]
            | some res =>
              simp only [buildSecrets_eq_prefix_append]
              cases keyIndPartnerRandKey? P st.respSessions _ with
              | some dk =>
                simp only [StateT.run_bind, StateT.run_set, pure_bind]
                cases findHonestPrincipal P st.principals bundle.ikB <;>
                  simp [StateT.run_pure]
              | none =>
                simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                  bind_assoc, pure_bind, map_bind]
                refine bind_congr fun dk => ?_
                cases findHonestPrincipal P st.principals bundle.ikB <;>
                  simp [StateT.run_pure]
          | some bIdx =>
            cases hEnc : P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S bIdx sSlot)) with
            | none => simp [hEnc, StateT.run_pure]
            | some res =>
              have hlt : (pairFlatIdx S bIdx sSlot).val < S.N_spk_tot * S.N_send_tot :=
                (pairFlatIdx S bIdx sSlot).isLt
              have hNotZero : ¬ (pairFlatIdx S bIdx sSlot).val < 0 := Nat.not_lt_zero _
              simp only [hEnc, hlt, hNotZero, ↓reduceIte, buildSecrets_eq_prefix_append]
              cases keyIndPartnerRandKey? P st.respSessions _ with
              | some dk =>
                simp only [StateT.run_bind, StateT.run_set, pure_bind]
                cases findHonestPrincipal P st.principals bundle.ikB <;>
                  simp [StateT.run_pure]
              | none =>
                simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                  bind_assoc, pure_bind, map_bind]
                refine bind_congr fun dk => ?_
                cases findHonestPrincipal P st.principals bundle.ikB <;>
                  simp [StateT.run_pure]
  · simp [StateT.run_pure]

private theorem hndlKemHybridImpl_full_toPrf (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$>
      (hndlKemHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl q).run st =
      (hndlPrfHybridImpl S P 0 tbl q).run { base := st, prfCache := [] } := by
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [hndlKemHybridImpl, hndlPrfHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hndlKemHybridInitiate_full_toPrf S P tbl (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle st
    · simp [StateT.run_pure]
  | initiateNoOPK u i bundle =>
    dsimp only [hndlKemHybridImpl, hndlPrfHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hndlKemHybridInitiate_full_toPrf S P tbl (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle st
    · simp [StateT.run_pure]
  | acceptOPK kB j o hdr =>
    dsimp only [hndlKemHybridImpl, hndlPrfHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hHdr : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 &&
        hdr.ekAPk.length == 32)
    · simp [StateT.run_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hUsed : st.usedRecvOPK.contains (kB.val, j.val, o.val)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hKosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk
        · simp [StateT.run_pure]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases st.principals.find? (fun (idx, _) => idx == kB.val) with
          | none => simp [StateT.run_pure]
          | some kP =>
            cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none => simp [StateT.run_pure]
            | some bP =>
              cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
              | none => simp [StateT.run_pure]
              | some oP =>
                cases hCons : oP.2.consumed
                · simp only [hCons, Bool.false_eq_true, ↓reduceIte]
                  cases hPre : acceptKeysPreChecks P {
                      ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                      spkBPk := bP.2.spkPk, opkBSk? := some oP.2.opkSk, pqspkBSk := bP.2.pqspkSk,
                      pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                      replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                        kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1, hdr := hdr }
                  · simp [StateT.run_pure]
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, findHonestCtSlotBelow_full]
                    have hTail : ∀ ss,
                        (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$>
                          ((do
                            let dh1 := P.x25519 bP.2.spkSk hdr.ikAPk
                            let dh2 := P.x25519 kP.2.secIKA0 hdr.ekAPk
                            let dh3 := P.x25519 bP.2.spkSk hdr.ekAPk
                            let dh4 := P.x25519 oP.2.opkSk hdr.ekAPk
                            let drKey := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 (some dh4) ss)
                            let opkEntries' := st.opkEntries.map (fun (idx, e) =>
                              if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
                            set ({ st with
                              opkEntries := opkEntries',
                              usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK,
                              seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                                kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 } : KeyIndState S)
                            recordKeyIndResp S P {
                              sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                              opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                              senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
                              drKeyReal := drKey, drKeyRand := drKey }
                            match findHonestPrincipal P st.principals hdr.ikAPk with
                            | some _ => return KeyIndResponse.acceptFreshResp
                            | none   => return KeyIndResponse.drKeyResp drKey :
                            StateT (KeyIndState S) ProbComp KeyIndResponse).run st) =
                        ((do
                            let dh1 := P.x25519 bP.2.spkSk hdr.ikAPk
                            let dh2 := P.x25519 kP.2.secIKA0 hdr.ekAPk
                            let dh3 := P.x25519 bP.2.spkSk hdr.ekAPk
                            let dh4 := P.x25519 oP.2.opkSk hdr.ekAPk
                            let dhPfx := buildDhPrefix dh1 dh2 dh3 (some dh4)
                            let drKey := P.hkdfDerive96 (dhPfx ++ ss)
                            let opkEntries' := st.opkEntries.map (fun (idx, e) =>
                              if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
                            let stMid : KeyIndState S := { st with
                              opkEntries := opkEntries',
                              usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK,
                              seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                                kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                            let ((), stFinal) ← liftM ((recordKeyIndResp S P {
                              sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                              opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                              senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
                              drKeyReal := drKey, drKeyRand := drKey }).run stMid)
                            set ({ base := stFinal, prfCache := [] } : HndlPrfState S)
                            match findHonestPrincipal P st.principals hdr.ikAPk with
                            | some _ => return KeyIndResponse.acceptFreshResp
                            | none   => return KeyIndResponse.drKeyResp drKey :
                            StateT (HndlPrfState S) ProbComp KeyIndResponse).run { base := st, prfCache := [] }) := by
                      intro ss
                      simp only [buildSecrets_eq_prefix_append, StateT.run_bind, StateT.run_set,
                        StateT.run_monadLift, monadLift_self, pure_bind, map_bind, bind_assoc]
                      refine bind_congr fun p => ?_
                      cases findHonestPrincipal P st.principals hdr.ikAPk <;>
                        simp [StateT.run_pure]
                    cases findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                    | some s =>
                      have hNotZero : ¬ (pairFlatIdx S (spkFlatIdx S kB j) s).val < 0 := Nat.not_lt_zero _
                      simp only [hNotZero, ↓reduceIte, StateT.run_bind]
                      exact hTail (tbl.randSs (pairFlatIdx S (spkFlatIdx S kB j) s))
                    | none =>
                      cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                      | none => simp [StateT.run_pure]
                      | some ss =>
                        simp only [StateT.run_bind]
                        exact hTail ss
                · simp [hCons, StateT.run_pure]
      · simp [StateT.run_pure]
  | acceptNoOPK kB j l hdr =>
    dsimp only [hndlKemHybridImpl, hndlPrfHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hHdr : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == none && hdr.ikAPk.length == 32 &&
        hdr.ekAPk.length == 32)
    · simp [StateT.run_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hUsed : st.usedRecvNoOPK.contains (kB.val, j.val, l.val)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hKosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk
        · simp [StateT.run_pure]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases st.principals.find? (fun (idx, _) => idx == kB.val) with
          | none => simp [StateT.run_pure]
          | some kP =>
            cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none => simp [StateT.run_pure]
            | some bP =>
              cases hPre : acceptKeysPreChecks P {
                  ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                  spkBPk := bP.2.spkPk, opkBSk? := none, pqspkBSk := bP.2.pqspkSk,
                  pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                  replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                    kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1, hdr := hdr }
              · simp [hPre, StateT.run_pure]
              · simp only [hPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte, findHonestCtSlotBelow_full]
                have hTail : ∀ ss,
                    (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$>
                      ((do
                        let dh1 := P.x25519 bP.2.spkSk hdr.ikAPk
                        let dh2 := P.x25519 kP.2.secIKA0 hdr.ekAPk
                        let dh3 := P.x25519 bP.2.spkSk hdr.ekAPk
                        let drKey := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 none ss)
                        set ({ st with
                          usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK,
                          seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                            kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 } : KeyIndState S)
                        recordKeyIndResp S P {
                          sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                          opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                          senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
                          drKeyReal := drKey, drKeyRand := drKey }
                        match findHonestPrincipal P st.principals hdr.ikAPk with
                        | some _ => return KeyIndResponse.acceptFreshResp
                        | none   => return KeyIndResponse.drKeyResp drKey :
                        StateT (KeyIndState S) ProbComp KeyIndResponse).run st) =
                    ((do
                        let dh1 := P.x25519 bP.2.spkSk hdr.ikAPk
                        let dh2 := P.x25519 kP.2.secIKA0 hdr.ekAPk
                        let dh3 := P.x25519 bP.2.spkSk hdr.ekAPk
                        let dhPfx := buildDhPrefix dh1 dh2 dh3 none
                        let drKey := P.hkdfDerive96 (dhPfx ++ ss)
                        let stMid : KeyIndState S := { st with
                          usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK,
                          seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                            kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                        let ((), stFinal) ← liftM ((recordKeyIndResp S P {
                          sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                          opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                          senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
                          drKeyReal := drKey, drKeyRand := drKey }).run stMid)
                        set ({ base := stFinal, prfCache := [] } : HndlPrfState S)
                        match findHonestPrincipal P st.principals hdr.ikAPk with
                        | some _ => return KeyIndResponse.acceptFreshResp
                        | none   => return KeyIndResponse.drKeyResp drKey :
                        StateT (HndlPrfState S) ProbComp KeyIndResponse).run { base := st, prfCache := [] }) := by
                  intro ss
                  simp only [buildSecrets_eq_prefix_append, StateT.run_bind, StateT.run_set,
                    StateT.run_monadLift, monadLift_self, pure_bind, map_bind, bind_assoc]
                  refine bind_congr fun p => ?_
                  cases findHonestPrincipal P st.principals hdr.ikAPk <;>
                    simp [StateT.run_pure]
                cases findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                | some s =>
                  have hNotZero : ¬ (pairFlatIdx S (spkFlatIdx S kB j) s).val < 0 := Nat.not_lt_zero _
                  simp only [hNotZero, ↓reduceIte, StateT.run_bind]
                  exact hTail (tbl.randSs (pairFlatIdx S (spkFlatIdx S kB j) s))
                | none =>
                  cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                  | none => simp [StateT.run_pure]
                  | some ss =>
                    simp only [StateT.run_bind]
                    exact hTail ss
      · simp [StateT.run_pure]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [hndlPrfHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    exact liftKeyIndToPrf_run_empty _ st

/-- The final KEM hybrid `H_M` (`M = S.N_spk_tot * S.N_send_tot`) has the exact same output
distribution as the initial HKDF-PRF hybrid `F_0`. -/
theorem evalDist_kemHybridFull_eq_prfHybrid0 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    𝒟[hndlKemHybridExp S P (S.N_spk_tot * S.N_send_tot) A] =
      𝒟[hndlPrfHybridExp S P 0 A] := by
  apply EvalDistEq.evalDist_eq
  unfold hndlKemHybridExp hndlPrfHybridExp hndlKemHybridExpAt hndlPrfHybridExpAt
    hndlKemHybridExpCoreAt
  refine evalDistEq_bind_right_of_mem_support _ fun tbl _ => ?_
  cases badHndlTable P tbl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine evalDistEq_bind_right_of_mem_support _ fun secb _ => ?_
    let toPrf : KeyIndState S → HndlPrfState S := fun st => { base := st, prfCache := [] }
    have hSim :
        (fun p => (p.1, toPrf p.2)) <$>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
            hndlKemHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl) A.run).run (KeyIndState.empty S secb) =
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HndlPrfState S) ProbComp) +
          hndlPrfHybridImpl S P 0 tbl) A.run).run (HndlPrfState.empty S secb) := by
      refine map_run_simulateQ_stateT_of_step toPrf _ _ ?_ A.run (KeyIndState.empty S secb)
      intro q st
      rcases q with uq | gq
      · simp [StateT.run_monadLift]
      · exact hndlKemHybridImpl_full_toPrf S P tbl gq st
    rw [← hSim, bind_map_left]
  · simp

/-! ## 2. Precomputed ciphertext-slot lookup and straight-line PRF reduction `hndlHkdfPrfRed` -/

/-- Precomputed honest ciphertext-slot lookup (zero primitive queries). -/
@[expose] def findHonestCtSlotPrecomp (S : Setup)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (b : Fin S.N_spk_tot) (ct : Bytes) : Option (Fin S.N_send_tot) :=
  (List.finRange S.N_send_tot).find? fun s =>
    match kemEncs (pairFlatIdx S b s) with
    | some (_, ct') => ct' == ct
    | none => false

private theorem findHonestCtSlotPrecomp_eq {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hCt : ∀ b s, (kemEncs (pairFlatIdx S b s)).map Prod.snd = kemCtAt P tbl b s)
    (b : Fin S.N_spk_tot) (ct : Bytes) :
    findHonestCtSlotPrecomp S kemEncs b ct = findHonestCtSlot S P tbl b ct := by
  unfold findHonestCtSlotPrecomp findHonestCtSlot
  congr 1; funext s
  have h1 := hCt b s
  cases hc : kemEncs (pairFlatIdx S b s) with
  | none => rw [hc] at h1; simp [← h1]
  | some p => rw [hc] at h1; simp [← h1]

/-- Initiator step of `hndlHkdfPrfRed` at target hybrid index `kVal`. -/
@[expose] def hkdfPrfInitStepPrim (S : Setup) (b : QueryBudget)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (pst : HndlPrfState S) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) (KeyIndResponse × HndlPrfState S) :=
  let st := pst.base
  if st.sessions.any (fun e => e.sid == sid) then
    pure (.noneResp, pst)
  else
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => pure (.noneResp, pst)
    | some (_, uEntry) =>
      koskBundleOkPrim (st.principals.take S.N_id) (st.spkBundles.take S.N_spk_tot)
        (st.opkEntries.take S.N_opk_tot) (st.advKeys.take b.q_total) bundle >>= fun okB =>
      if !okB then
        pure (.noneResp, pst)
      else
        resolveSigPkPrim (st.principals.take S.N_id) bundle.ikB >>= fun sigPkB =>
        primChalQ (.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig) >>= fun v1 =>
        primChalQ (.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) >>= fun v2 =>
        if !(v1 && v2) then
          pure (.noneResp, pst)
        else
          let ekASk := ekSks sSlot
          let ekAPk := ekPks sSlot
          primChalQ (.x25519 uEntry.secIKA0 bundle.spkB) >>= fun dh1 =>
          primChalQ (.x25519 ekASk bundle.ikB) >>= fun dh2 =>
          primChalQ (.x25519 ekASk bundle.spkB) >>= fun dh3 =>
          (match bundle.opkB? with
           | none => pure none
           | some (_, opkPk) => primChalQ (.x25519 ekASk opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
          let dhPfx := buildDhPrefix dh1 dh2 dh3 dh4?
          (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
           | some bIdx =>
             let idx := pairFlatIdx S bIdx sSlot
             match kemEncs idx with
             | none => pure none
             | some (_, ct) =>
               if idx.val < kVal then
                 embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
                 pure (some (dk, ct, cache'))
               else if idx.val == kVal then
                 chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk =>
                 pure (some (dk, ct, pst.prfCache))
               else
                 primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk =>
                 pure (some (dk, ct, pst.prfCache))
           | none =>
             embedUnifTo sampleCoins32 >>= fun kemCoins =>
             primChalQ (.kemEncaps bundle.pqspkB kemCoins) >>= fun kemRes =>
             match kemRes with
             | none => pure none
             | some (ss0, ct) =>
               primChalQ (.hkdfDerive96 (dhPfx ++ ss0)) >>= fun dk =>
               pure (some (dk, ct, pst.prfCache))) >>= fun res? =>
          match res? with
          | none => pure (.noneResp, pst)
          | some (drKeyReal, kemCt, prfCache') =>
            finishInitiatePrim S sid uEntry bundle ekASk ekAPk kemCt drKeyReal st >>= fun (resp, st') =>
            pure (resp, { base := st', prfCache := prfCache' })

private theorem hkdfPrfInitStepPrim_bounded (S : Setup) (b : QueryBudget)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (pst : HndlPrfState S) :
    IsPrimRightBounded
      (hkdfPrfInitStepPrim S b ekSks ekPks kemEncs randSs kVal sid u sSlot bundle pst)
      (hndlStepPrimBudget S b) 1 := by
  unfold hkdfPrfInitStepPrim
  refine IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
    fun _ => ?_
  cases pst.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  | some uP =>
    have hlP : (pst.base.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
    have hlS : (pst.base.spkBundles.take S.N_spk_tot).length ≤ S.N_spk_tot := List.length_take_le _ _
    have hlO : (pst.base.opkEntries.take S.N_opk_tot).length ≤ S.N_opk_tot := List.length_take_le _ _
    have hlA : (pst.base.advKeys.take b.q_total).length ≤ b.q_total := List.length_take_le _ _
    have hK := koskBundleOkPrim_bounded (C := hkdfPrfSpec)
      (pst.base.principals.take S.N_id) (pst.base.spkBundles.take S.N_spk_tot)
      (pst.base.opkEntries.take S.N_opk_tot) (pst.base.advKeys.take b.q_total) bundle
    have hRest : IsPrimRightBounded
        (resolveSigPkPrim (C := hkdfPrfSpec) (pst.base.principals.take S.N_id) bundle.ikB >>= fun sigPkB =>
         primChalQ (.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig) >>= fun v1 =>
         primChalQ (.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) >>= fun v2 =>
         if !(v1 && v2) then pure (.noneResp, pst)
         else
           let ekASk := ekSks sSlot
           let ekAPk := ekPks sSlot
           primChalQ (.x25519 uP.2.secIKA0 bundle.spkB) >>= fun dh1 =>
           primChalQ (.x25519 ekASk bundle.ikB) >>= fun dh2 =>
           primChalQ (.x25519 ekASk bundle.spkB) >>= fun dh3 =>
           (match bundle.opkB? with
            | none => pure none
            | some (_, opkPk) => primChalQ (.x25519 ekASk opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
           let dhPfx := buildDhPrefix dh1 dh2 dh3 dh4?
           (match findHonestBundleIdx S pst.base.spkBundles bundle.pqspkB with
            | some bIdx =>
              let idx := pairFlatIdx S bIdx sSlot
              match kemEncs idx with
              | none => pure none
              | some (_, ct) =>
                if idx.val < kVal then
                  embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
                  pure (some (dk, ct, cache'))
                else if idx.val == kVal then
                  chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk =>
                  pure (some (dk, ct, pst.prfCache))
                else
                  primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk =>
                  pure (some (dk, ct, pst.prfCache))
            | none =>
              embedUnifTo sampleCoins32 >>= fun kemCoins =>
              primChalQ (.kemEncaps bundle.pqspkB kemCoins) >>= fun kemRes =>
              match kemRes with
              | none => pure none
              | some (ss0, ct) =>
                primChalQ (.hkdfDerive96 (dhPfx ++ ss0)) >>= fun dk =>
                pure (some (dk, ct, pst.prfCache))) >>= fun res? =>
           match res? with
           | none => pure (.noneResp, pst)
           | some (drKeyReal, kemCt, prfCache') =>
             finishInitiatePrim S sid uP.2 bundle ekASk ekAPk kemCt drKeyReal pst.base >>= fun (resp, st') =>
             pure (resp, { base := st', prfCache := prfCache' }))
        (4 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 14) 1 := by
      refine ((resolveSigPkPrim_bounded (pst.base.principals.take S.N_id) bundle.ikB).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 13) (r₂ := 1) fun _ => ?_).mono
        (by omega) le_rfl
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 12) (r₂ := 1) fun _ => ?_).mono
        (by omega) le_rfl
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 11) (r₂ := 1) fun _ => ?_).mono
        (by omega) le_rfl
      refine IsPrimRightBounded.ite _
        (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 10) (r₂ := 1) fun dh1 => ?_).mono
        (by omega) le_rfl
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 9) (r₂ := 1) fun dh2 => ?_).mono
        (by omega) le_rfl
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 8) (r₂ := 1) fun dh3 => ?_).mono
        (by omega) le_rfl
      have hDh4 : IsPrimRightBounded
          (match bundle.opkB? with
           | none => pure (none : Option Bytes)
           | some (_, opkPk) => primChalQ (C := hkdfPrfSpec) (.x25519 (ekSks sSlot) opkPk) >>= fun dh4 => pure (some dh4)) 1 0 := by
        cases bundle.opkB? with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
        | some _ => exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl
      refine (hDh4.bind (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 7) (r₂ := 1) fun dh4? => ?_).mono
        (by omega) (by omega)
      let dhPfx := buildDhPrefix dh1 dh2 dh3 dh4?
      have hKey : IsPrimRightBounded
          (match findHonestBundleIdx S pst.base.spkBundles bundle.pqspkB with
           | some bIdx =>
             let idx := pairFlatIdx S bIdx sSlot
             match kemEncs idx with
             | none => pure none
             | some (_, ct) =>
               if idx.val < kVal then
                 embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
                 pure (some (dk, ct, cache'))
               else if idx.val == kVal then
                 chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk =>
                 pure (some (dk, ct, pst.prfCache))
               else
                 primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk =>
                 pure (some (dk, ct, pst.prfCache))
           | none =>
             embedUnifTo sampleCoins32 >>= fun kemCoins =>
             primChalQ (.kemEncaps bundle.pqspkB kemCoins) >>= fun kemRes =>
             match kemRes with
             | none => pure none
             | some (ss0, ct) =>
               primChalQ (.hkdfDerive96 (dhPfx ++ ss0)) >>= fun dk =>
               pure (some (dk, ct, pst.prfCache))) 2 1 := by
        cases findHonestBundleIdx S pst.base.spkBundles bundle.pqspkB with
        | none =>
          refine ((IsPrimRightBounded.embedUnif sampleCoins32).bind (p₂ := 2) (r₂ := 1) fun _ => ?_).mono
            (by omega) (by omega)
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := 1) (r₂ := 1) fun res => ?_).mono
            (by omega) (by omega)
          cases res with
          | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
          | some p =>
            exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono
              (by omega) (Nat.zero_le _)
        | some bIdx =>
          dsimp only
          cases kemEncs (pairFlatIdx S bIdx sSlot) with
          | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
          | some p =>
            split_ifs
            · exact ((IsPrimRightBounded.embedUnif _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
            · exact ((IsPrimRightBounded.chalQ _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
            · exact ((IsPrimRightBounded.primQ _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
      refine (hKey.bind (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 5) (r₂ := 0) fun res? => ?_).mono ?_ ?_
      · cases res? with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
        | some t =>
          exact ((finishInitiatePrim_bounded S sid uP.2 bundle (ekSks sSlot) (ekPks sSlot)
            t.2.1 t.1 pst.base).bind (p₂ := 0) (r₂ := 0) fun _ =>
            IsPrimRightBounded.pure _).mono (by omega) le_rfl
      · omega
      · omega
    refine (hK.bind fun okB =>
      IsPrimRightBounded.ite _
        (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
        (fun _ => hRest)).mono ?_ (by omega)
    unfold hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
    omega

/-- `acceptOPK` step of `hndlHkdfPrfRed` at target hybrid index `kVal`. -/
@[expose] def hkdfPrfAcceptOpkStepPrim (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (kB : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : HandshakeHdr) (pst : HndlPrfState S) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) (KeyIndResponse × HndlPrfState S) :=
  let st := pst.base
  if !(hdr.spkId == UInt32.ofNat j.val &&
       hdr.pqspkId == UInt32.ofNat j.val &&
       hdr.opkId? == some (UInt32.ofNat o.val) &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    pure (.noneResp, pst)
  else if st.usedRecvOPK.contains (kB.val, j.val, o.val) then
    pure (.noneResp, pst)
  else
    koskSenderOkPrim (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk >>= fun okS =>
    if !okS then
      pure (.noneResp, pst)
    else
      match st.principals.find? (fun (idx, _) => idx == kB.val),
            st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)),
            st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
      | some (_, kEntry), some (_, bEntry), some (_, oEntry) =>
        if oEntry.consumed then
          pure (.noneResp, pst)
        else
          let (replayOk, usedTriples') :=
            checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
          let accInp : AcceptKeysInput := {
            ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
            spkBPk := bEntry.spkPk, opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk,
            pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
          acceptKeysPreChecksPrim accInp >>= fun okPre =>
          if !okPre then
            pure (.noneResp, pst)
          else
            let bIdx := spkFlatIdx S kB j
            primChalQ (.x25519 bEntry.spkSk hdr.ikAPk) >>= fun dh1 =>
            primChalQ (.x25519 kEntry.secIKA0 hdr.ekAPk) >>= fun dh2 =>
            primChalQ (.x25519 bEntry.spkSk hdr.ekAPk) >>= fun dh3 =>
            primChalQ (.x25519 oEntry.opkSk hdr.ekAPk) >>= fun dh4 =>
            let dhPfx := buildDhPrefix dh1 dh2 dh3 (some dh4)
            (match findHonestCtSlotPrecomp S kemEncs bIdx hdr.kemCt with
             | some s =>
               let idx := pairFlatIdx S bIdx s
               if idx.val < kVal then
                 embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
                 pure (some (dk, cache'))
               else if idx.val == kVal then
                 chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk =>
                 pure (some (dk, pst.prfCache))
               else
                 primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk =>
                 pure (some (dk, pst.prfCache))
             | none =>
               primChalQ (.kemDecaps bEntry.pqspkSk hdr.kemCt) >>= fun ss? =>
               match ss? with
               | none => pure none
               | some ss =>
                 primChalQ (.hkdfDerive96 (dhPfx ++ ss)) >>= fun dk =>
                 pure (some (dk, pst.prfCache))) >>= fun dk? =>
            match dk? with
            | none => pure (.noneResp, pst)
            | some (drKey, prfCache') =>
              let opkEntries' := st.opkEntries.map (fun (idx, e) =>
                if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
              let stMid : KeyIndState S := { st with
                opkEntries := opkEntries',
                usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK,
                seenKyberBaseKeys := usedTriples' }
              findHonestPrincipalPrim (st.principals.take S.N_id) hdr.ikAPk >>= fun hp =>
              recordKeyIndRespPrim {
                sid := .recvOPK kB j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
                opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
                senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } stMid >>= fun stFinal =>
              let pstFinal : HndlPrfState S := { base := stFinal, prfCache := prfCache' }
              match hp with
              | some _ => pure (.acceptFreshResp, pstFinal)
              | none   => pure (.drKeyResp drKey, pstFinal)
      | _, _, _ => pure (.noneResp, pst)

private theorem hkdfPrfAcceptOpkStepPrim_bounded (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (kB : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : HandshakeHdr) (pst : HndlPrfState S) :
    IsPrimRightBounded
      (hkdfPrfAcceptOpkStepPrim S b kemEncs randSs kVal kB j o hdr pst)
      (hndlStepPrimBudget S b) 1 := by
  unfold hkdfPrfAcceptOpkStepPrim
  refine IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ =>
    IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_
  have hlP : (pst.base.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
  have hlA : (pst.base.advKeys.take b.q_total).length ≤ b.q_total := List.length_take_le _ _
  have hK := koskSenderOkPrim_bounded (C := hkdfPrfSpec)
    (pst.base.principals.take S.N_id) (pst.base.advKeys.take b.q_total) hdr.ikAPk
  refine (hK.bind (p₂ := S.N_id + 8 * S.N_send_tot + 16) (r₂ := 1) fun okS =>
    IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_).mono
      ?_ (by omega)
  · cases pst.base.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    | some kP =>
      cases pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      | some bP =>
        cases pst.base.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
        | some oP =>
          refine IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_
          refine ((acceptKeysPreChecksPrim_bounded _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 11) (r₂ := 1) fun okPre => ?_).mono
            (by omega) (by omega)
          refine IsPrimRightBounded.ite _
            (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 10) (r₂ := 1) fun dh1 => ?_).mono
            (by omega) le_rfl
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 9) (r₂ := 1) fun dh2 => ?_).mono
            (by omega) le_rfl
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 8) (r₂ := 1) fun dh3 => ?_).mono
            (by omega) le_rfl
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 7) (r₂ := 1) fun dh4 => ?_).mono
            (by omega) le_rfl
          refine (IsPrimRightBounded.bind (p₁ := 2) (r₁ := 1) (p₂ := S.N_id + 8 * S.N_send_tot + 5) (r₂ := 0) ?_ fun dk? => ?_).mono ?_ ?_
          · dsimp only
            cases findHonestCtSlotPrecomp S kemEncs (spkFlatIdx S kB j) hdr.kemCt with
            | none =>
              refine ((IsPrimRightBounded.primQ _).bind (p₂ := 1) (r₂ := 1) fun ss? => ?_).mono
                (by omega) (by omega)
              cases ss? with
              | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
              | some ss =>
                exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono
                  (by omega) (Nat.zero_le _)
            | some s =>
              dsimp only
              split_ifs
              · exact ((IsPrimRightBounded.embedUnif _).bind fun _ =>
                  IsPrimRightBounded.pure _).mono (by omega) (by omega)
              · exact ((IsPrimRightBounded.chalQ _).bind fun _ =>
                  IsPrimRightBounded.pure _).mono (by omega) (by omega)
              · exact ((IsPrimRightBounded.primQ _).bind fun _ =>
                  IsPrimRightBounded.pure _).mono (by omega) (by omega)
          · cases dk? with
            | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
            | some p =>
              refine ((findHonestPrincipalPrim_bounded (pst.base.principals.take S.N_id) hdr.ikAPk).bind
                (p₂ := 8 * S.N_send_tot) (r₂ := 0) fun hp =>
                ((recordKeyIndRespPrim_bounded _ _).bind (p₂ := 0) (r₂ := 0) fun _ => by
                  cases hp <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl).mono
                (by omega) le_rfl
          · omega
          · omega
  · unfold hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
    omega

/-- `acceptNoOPK` step of `hndlHkdfPrfRed` at target hybrid index `kVal`. -/
@[expose] def hkdfPrfAcceptNoOpkStepPrim (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (kB : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (hdr : HandshakeHdr) (pst : HndlPrfState S) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) (KeyIndResponse × HndlPrfState S) :=
  let st := pst.base
  if !(hdr.spkId == UInt32.ofNat j.val &&
       hdr.pqspkId == UInt32.ofNat j.val &&
       hdr.opkId? == none &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    pure (.noneResp, pst)
  else if st.usedRecvNoOPK.contains (kB.val, j.val, l.val) then
    pure (.noneResp, pst)
  else
    koskSenderOkPrim (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk >>= fun okS =>
    if !okS then
      pure (.noneResp, pst)
    else
      match st.principals.find? (fun (idx, _) => idx == kB.val),
            st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | some (_, kEntry), some (_, bEntry) =>
        let (replayOk, usedTriples') :=
          checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
        let accInp : AcceptKeysInput := {
          ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
          spkBPk := bEntry.spkPk, opkBSk? := none, pqspkBSk := bEntry.pqspkSk,
          pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
        acceptKeysPreChecksPrim accInp >>= fun okPre =>
        if !okPre then
          pure (.noneResp, pst)
        else
          let bIdx := spkFlatIdx S kB j
          primChalQ (.x25519 bEntry.spkSk hdr.ikAPk) >>= fun dh1 =>
          primChalQ (.x25519 kEntry.secIKA0 hdr.ekAPk) >>= fun dh2 =>
          primChalQ (.x25519 bEntry.spkSk hdr.ekAPk) >>= fun dh3 =>
          let dhPfx := buildDhPrefix dh1 dh2 dh3 none
          (match findHonestCtSlotPrecomp S kemEncs bIdx hdr.kemCt with
           | some s =>
             let idx := pairFlatIdx S bIdx s
             if idx.val < kVal then
               embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
               pure (some (dk, cache'))
             else if idx.val == kVal then
               chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk =>
               pure (some (dk, pst.prfCache))
             else
               primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk =>
               pure (some (dk, pst.prfCache))
           | none =>
             primChalQ (.kemDecaps bEntry.pqspkSk hdr.kemCt) >>= fun ss? =>
             match ss? with
             | none => pure none
             | some ss =>
               primChalQ (.hkdfDerive96 (dhPfx ++ ss)) >>= fun dk =>
               pure (some (dk, pst.prfCache))) >>= fun dk? =>
          match dk? with
          | none => pure (.noneResp, pst)
          | some (drKey, prfCache') =>
            let stMid : KeyIndState S := { st with
              usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK,
              seenKyberBaseKeys := usedTriples' }
            findHonestPrincipalPrim (st.principals.take S.N_id) hdr.ikAPk >>= fun hp =>
            recordKeyIndRespPrim {
              sid := .recvNoOPK kB j l, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
              opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
              senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } stMid >>= fun stFinal =>
            let pstFinal : HndlPrfState S := { base := stFinal, prfCache := prfCache' }
            match hp with
            | some _ => pure (.acceptFreshResp, pstFinal)
            | none   => pure (.drKeyResp drKey, pstFinal)
      | _, _ => pure (.noneResp, pst)

private theorem hkdfPrfAcceptNoOpkStepPrim_bounded (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (kB : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (hdr : HandshakeHdr) (pst : HndlPrfState S) :
    IsPrimRightBounded
      (hkdfPrfAcceptNoOpkStepPrim S b kemEncs randSs kVal kB j l hdr pst)
      (hndlStepPrimBudget S b) 1 := by
  unfold hkdfPrfAcceptNoOpkStepPrim
  refine IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ =>
    IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_
  have hlP : (pst.base.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
  have hlA : (pst.base.advKeys.take b.q_total).length ≤ b.q_total := List.length_take_le _ _
  have hK := koskSenderOkPrim_bounded (C := hkdfPrfSpec)
    (pst.base.principals.take S.N_id) (pst.base.advKeys.take b.q_total) hdr.ikAPk
  refine (hK.bind (p₂ := S.N_id + 8 * S.N_send_tot + 15) (r₂ := 1) fun okS =>
    IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_).mono
      ?_ (by omega)
  · cases pst.base.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    | some kP =>
      cases pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      | some bP =>
        refine ((acceptKeysPreChecksPrim_bounded _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 10) (r₂ := 1) fun okPre => ?_).mono
          (by omega) (by omega)
        refine IsPrimRightBounded.ite _
          (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
        refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 9) (r₂ := 1) fun dh1 => ?_).mono
          (by omega) le_rfl
        refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 8) (r₂ := 1) fun dh2 => ?_).mono
          (by omega) le_rfl
        refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 7) (r₂ := 1) fun dh3 => ?_).mono
          (by omega) le_rfl
        refine (IsPrimRightBounded.bind (p₁ := 2) (r₁ := 1) (p₂ := S.N_id + 8 * S.N_send_tot + 5) (r₂ := 0) ?_ fun dk? => ?_).mono ?_ ?_
        · dsimp only
          cases findHonestCtSlotPrecomp S kemEncs (spkFlatIdx S kB j) hdr.kemCt with
          | none =>
            refine ((IsPrimRightBounded.primQ _).bind (p₂ := 1) (r₂ := 1) fun ss? => ?_).mono
              (by omega) (by omega)
            cases ss? with
            | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
            | some ss =>
              exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono
                (by omega) (Nat.zero_le _)
          | some s =>
            dsimp only
            split_ifs
            · exact ((IsPrimRightBounded.embedUnif _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
            · exact ((IsPrimRightBounded.chalQ _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
            · exact ((IsPrimRightBounded.primQ _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
        · cases dk? with
          | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
          | some p =>
            refine ((findHonestPrincipalPrim_bounded (pst.base.principals.take S.N_id) hdr.ikAPk).bind
              (p₂ := 8 * S.N_send_tot) (r₂ := 0) fun hp =>
              ((recordKeyIndRespPrim_bounded _ _).bind (p₂ := 0) (r₂ := 0) fun _ => by
                cases hp <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl).mono
              (by omega) le_rfl
        · omega
        · omega
  · unfold hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
    omega

/-- Per-query step handler for `hndlHkdfPrfRed`. -/
@[expose] def hkdfPrfStepPrim (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (q : KeyIndQuery S) (pst : HndlPrfState S) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) ((keyIndSpec S).Range q × HndlPrfState S) :=
  match q with
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then pure (.noneResp, pst)
    else hkdfPrfInitStepPrim S b ekSks ekPks kemEncs randSs kVal
      (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle pst
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then pure (.noneResp, pst)
    else hkdfPrfInitStepPrim S b ekSks ekPks kemEncs randSs kVal
      (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle pst
  | .acceptOPK kB j o hdr =>
    hkdfPrfAcceptOpkStepPrim S b kemEncs randSs kVal kB j o hdr pst
  | .acceptNoOPK kB j l hdr =>
    hkdfPrfAcceptNoOpkStepPrim S b kemEncs randSs kVal kB j l hdr pst
  | q =>
    commonStepPrim S kemKeys q pst.base >>= fun (resp, base') =>
    pure (resp, { pst with base := base' })

private theorem hkdfPrfStepPrim_bounded (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (q : KeyIndQuery S) (pst : HndlPrfState S) :
    IsPrimRightBounded (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSs kVal q pst)
      (hndlStepPrimBudget S b) 1 := by
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [hkdfPrfStepPrim]
    exact IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
      (fun _ => hkdfPrfInitStepPrim_bounded S b ekSks ekPks kemEncs randSs kVal _ u _ bundle pst)
  | initiateNoOPK u i bundle =>
    dsimp only [hkdfPrfStepPrim]
    exact IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
      (fun _ => hkdfPrfInitStepPrim_bounded S b ekSks ekPks kemEncs randSs kVal _ u _ bundle pst)
  | acceptOPK kB j o hdr =>
    exact hkdfPrfAcceptOpkStepPrim_bounded S b kemEncs randSs kVal kB j o hdr pst
  | acceptNoOPK kB j l hdr =>
    exact hkdfPrfAcceptNoOpkStepPrim_bounded S b kemEncs randSs kVal kB j l hdr pst
  | initPrin u =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys (.initPrin u) pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | corruptIK u =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys (.corruptIK u) pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | genSPK u j =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys (.genSPK u j) pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | genOPK u j o =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys (.genOPK u j o) pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | testSession sid =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys (.testSession sid) pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | roQuery sec =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys (.roQuery sec) pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | revealDhSecrets =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys .revealDhSecrets pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | revealSessionKey sid =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys (.revealSessionKey sid) pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | registerKey sk =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys (.registerKey sk) pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | revealSpkSk u j =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys (.revealSpkSk u j) pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)

/-- Body of the HKDF-PRF reduction at fixed target hybrid index `k : Fin (S.N_spk_tot * S.N_send_tot)`. -/
@[expose] def hndlHkdfPrfRedBody (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) Bool := do
  let kemKeys ← mapFinPrim (C := hkdfPrfSpec) S.N_spk_tot (fun _ => sampleKemKeyGenPrim)
  let ekSks ← embedUnifTo (sampleFinVec S.N_send_tot sampleScalar32)
  let ekPks ← mapFinPrim (C := hkdfPrfSpec) S.N_send_tot (fun s => primChalQ (.x25519Base (ekSks s)))
  let kemCoins ← embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)
  let kemEncs ← mapFinPrim (C := hkdfPrfSpec) (S.N_spk_tot * S.N_send_tot) fun idx =>
    let p := pairUnflat S idx
    primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx))
  let randSsBase ← embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)
  if hasBadPrecompTable S kemKeys ekPks kemEncs then
    embedUnifTo ($ᵗ Bool)
  else
    let secb ← embedUnifTo ($ᵗ Bool)
    let (b', finalPst) ←
      runWithFuel (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
        A.run (HndlPrfState.empty S secb) b.q_total
    let clean ← allTestedCleanHndlPrim finalPst.base
    if !clean then
      embedUnifTo ($ᵗ Bool)
    else
      pure (b' == secb)

/-- Straight-line, non-rewinding `HkdfPrf` reduction for Hop 2 → Hop 3. -/
@[expose] def hndlHkdfPrfRed (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : HkdfPrfAdv where
  run :=
    if hM : S.N_spk_tot * S.N_send_tot = 0 then
      embedUnifTo ($ᵗ Bool)
    else
      have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
      hndlHkdfPrfRedBody S b A.1 k
  q_prf  := b.q_total
  q_prim := hndlRedPrimBudget S b

/-- Query-budget compliance of `hndlHkdfPrfRed`. -/
theorem hndlHkdfPrfRed_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (hndlHkdfPrfRed S b A).Bounded ∧
    (hndlHkdfPrfRed S b A).q_prf ≤ b.q_total ∧
    (hndlHkdfPrfRed S b A).q_prim ≤ hndlRedPrimBudget S b := by
  have hBody : ∀ k : Fin (S.N_spk_tot * S.N_send_tot),
      IsPrimRightBounded (hndlHkdfPrfRedBody S b A.1 k) (hndlRedPrimBudget S b) b.q_total := by
    intro k
    unfold hndlHkdfPrfRedBody
    have h1 := mapFinPrim_bounded (C := hkdfPrfSpec) S.N_spk_tot
      (fun _ => sampleKemKeyGenPrim) 1 0 (fun _ => sampleKemKeyGenPrim_bounded)
    have h2 : ∀ ekSks : Fin S.N_send_tot → Bytes,
        IsPrimRightBounded
          (mapFinPrim (C := hkdfPrfSpec) S.N_send_tot (fun s => primChalQ (.x25519Base (ekSks s))))
          S.N_send_tot 0 := fun ekSks =>
      (mapFinPrim_bounded (C := hkdfPrfSpec) S.N_send_tot
        (fun s => primChalQ (.x25519Base (ekSks s))) 1 0
        (fun _ => IsPrimRightBounded.primQ _)).mono (Nat.le_of_eq (Nat.mul_one _))
        (Nat.le_of_eq (Nat.mul_zero _))
    have h3 : ∀ (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
        (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes),
        IsPrimRightBounded
          (mapFinPrim (C := hkdfPrfSpec) (S.N_spk_tot * S.N_send_tot) fun idx =>
            let p := pairUnflat S idx
            primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx)))
          (S.N_spk_tot * S.N_send_tot) 0 := fun kemKeys kemCoins =>
      (mapFinPrim_bounded (C := hkdfPrfSpec) (S.N_spk_tot * S.N_send_tot)
        (fun idx => let p := pairUnflat S idx; primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx))) 1 0
        (fun _ => IsPrimRightBounded.primQ _)).mono (Nat.le_of_eq (Nat.mul_one _))
        (Nat.le_of_eq (Nat.mul_zero _))
    let B_body := b.q_total * hndlStepPrimBudget S b + (8 * (S.N_send_tot + S.N_recv_tot) + 1)
    have hRunBound : ∀ kemKeys ekSks ekPks kemEncs randSsBase,
        IsPrimRightBounded
          (if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
           else do
             let secb ← embedUnifTo ($ᵗ Bool)
             let (b', finalPst) ←
               runWithFuel (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
                 A.1.run (HndlPrfState.empty S secb) b.q_total
             let clean ← allTestedCleanHndlPrim finalPst.base
             if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))
          B_body b.q_total := fun kemKeys ekSks ekPks kemEncs randSsBase => by
      refine IsPrimRightBounded.ite _
        (fun _ => (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _))
        (fun _ => ?_)
      refine ((IsPrimRightBounded.embedUnif ($ᵗ Bool)).bind (p₂ := B_body) (r₂ := b.q_total) fun secb => ?_).mono
        (by omega) (by omega)
      refine ((runWithFuel_bounded (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
        (hndlStepPrimBudget S b) 1
        (hkdfPrfStepPrim_bounded S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
        A.1.run (HndlPrfState.empty S secb) b.q_total).bind
        (p₂ := 8 * (S.N_send_tot + S.N_recv_tot) + 1) (r₂ := 0) fun res => ?_).mono
        (by dsimp only [B_body]; omega) (by omega)
      refine ((allTestedCleanHndlPrim_bounded res.2.base).bind (p₂ := 0) (r₂ := 0) fun clean =>
        IsPrimRightBounded.ite _
          (fun _ => IsPrimRightBounded.embedUnif ($ᵗ Bool))
          (fun _ => IsPrimRightBounded.pure _)).mono (by unfold Setup.N_sess_tot; omega) (by omega)
    refine (h1.bind (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + B_body) (r₂ := b.q_total) fun kemKeys => ?_).mono
      ?_ (by simp)
    · refine ((IsPrimRightBounded.embedUnif _).bind
        (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + B_body) (r₂ := b.q_total) fun ekSks => ?_).mono
        (by omega) (by omega)
      refine ((h2 ekSks).bind (p₂ := S.N_spk_tot * S.N_send_tot + B_body) (r₂ := b.q_total) fun ekPks => ?_).mono
        (by omega) (by omega)
      refine ((IsPrimRightBounded.embedUnif _).bind
        (p₂ := S.N_spk_tot * S.N_send_tot + B_body) (r₂ := b.q_total) fun kemCoins => ?_).mono
        (by omega) (by omega)
      refine ((h3 kemKeys kemCoins).bind (p₂ := B_body) (r₂ := b.q_total) fun kemEncs => ?_).mono
        (by omega) (by omega)
      refine ((IsPrimRightBounded.embedUnif _).bind (p₂ := B_body) (r₂ := b.q_total) fun randSsBase =>
        hRunBound kemKeys ekSks ekPks kemEncs randSsBase).mono (by omega) (by omega)
    · dsimp only [B_body]
      unfold hndlRedPrimBudget hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
      have hMul : (b.q_total + 1) *
          (16 * (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + (S.N_send_tot + S.N_recv_tot) + b.q_total) + 32) =
          b.q_total * (16 * (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + (S.N_send_tot + S.N_recv_tot) + b.q_total) + 32) +
          (16 * (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + (S.N_send_tot + S.N_recv_tot) + b.q_total) + 32) :=
        Nat.add_one_mul _ _
      omega
  have hMain : IsPrimRightBounded (hndlHkdfPrfRed S b A).run (hndlRedPrimBudget S b) b.q_total := by
    dsimp only [hndlHkdfPrfRed]
    by_cases hM : S.N_spk_tot * S.N_send_tot = 0
    · simp only [hM, ↓reduceDIte]
      exact (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _)
    · simp only [hM, ↓reduceDIte]
      have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      exact ((IsPrimRightBounded.embedUnif (sampleFin (S.N_spk_tot * S.N_send_tot))).bind
        hBody).mono (by omega) (by omega)
  exact ⟨⟨hMain.2, hMain.1⟩, le_rfl, le_rfl⟩

/-! ## 3. Stateful relational simulation soundness for `runWithFuel` -/

private theorem evalDistEq_simulateQ_runWithFuel_stateT_rel
    {ι ιC : Type} {C : OracleSpec.{0, 0} ιC} {spec : OracleSpec.{0, 0} ι} {σ₁ τ σ₂ β : Type}
    (P : Primitives)
    (cImpl : QueryImpl C (StateT τ ProbComp))
    (step : (q : ι) → σ₁ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ₁))
    (target : QueryImpl spec (StateT σ₂ ProbComp))
    (Rel : ℕ → σ₁ → τ → σ₂ → Prop)
    (cap : ℕ)
    (hStep : ∀ used q s₁ t s₂, used + 1 ≤ cap → Rel used s₁ t s₂ →
      ∀ (k₁ : spec.Range q → σ₁ → τ → ProbComp β)
        (k₂ : spec.Range q → σ₂ → ProbComp β),
        (∀ out s₁' t' s₂', Rel (used + 1) s₁' t' s₂' → k₁ out s₁' t' =ᵈ k₂ out s₂') →
        ((simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl) (step q s₁)).run t >>=
          fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
        ((target q).run s₂ >>= fun p => k₂ p.1 p.2))
    (oa : OracleComp (unifSpec + spec) Bool) (used fuel : ℕ)
    (hCap : used + fuel ≤ cap)
    (hQb : oa.IsQueryBoundP (fun q => isGameQuery q = true) fuel)
    (s₁ : σ₁) (t : τ) (s₂ : σ₂) (hRel : Rel used s₁ t s₂)
    (f₁ : Bool → σ₁ → τ → ProbComp β) (f₂ : Bool → σ₂ → ProbComp β)
    (hf : ∀ b s₁' t' s₂' u', used ≤ u' → u' ≤ used + fuel → Rel u' s₁' t' s₂' →
      f₁ b s₁' t' =ᵈ f₂ b s₂') :
    ((simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
      (runWithFuel step oa s₁ fuel)).run t >>= fun r => f₁ r.1.1 r.1.2 r.2) =ᵈ
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + target)
      oa).run s₂ >>= fun p => f₂ p.1 p.2) := by
  induction oa using OracleComp.inductionOn generalizing used fuel s₁ t s₂ with
  | pure b =>
    simp only [runWithFuel_pure, simulateQ_pure, StateT.run_pure, pure_bind]
    exact hf b s₁ t s₂ used le_rfl (Nat.le_add_right _ _) hRel
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hQb
    rcases q with uq | gq
    · rw [runWithFuel_query_inl_bind, simulateQ_bind, StateT.run_bind,
        simulateQ_embedUnifTo_stateT, bind_assoc]
      simp only [simulateQ_query_bind, StateT.run_bind, monadLift_self, bind_assoc, pure_bind]
      change (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
            (runWithFuel step (k u) s₁ fuel)).run t >>= fun r => f₁ r.1.1 r.1.2 r.2) =ᵈ
        (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + target)
            (k u)).run s₂ >>= fun p => f₂ p.1 p.2)
      refine evalDistEq_bind_right_of_mem_support _ fun u _ => ?_
      have hF : isGameQuery (ι := ι) (.inl uq) = false := rfl
      have hQb' : (k u).IsQueryBoundP (fun q => isGameQuery q = true) fuel := by
        simpa only [hF, Bool.false_eq_true, ↓reduceIte] using hQb.2 u
      exact ih u used fuel hCap hQb' s₁ t s₂ hRel hf
    · rcases hQb with ⟨hFl | hPos, hK⟩
      · simp [isGameQuery] at hFl
      · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
        rw [runWithFuel_query_inr_bind, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query_bind, StateT.run_bind, bind_assoc]
        have hT : isGameQuery (ι := ι) (.inr gq) = true := rfl
        have hQb' : ∀ out, (k out).IsQueryBoundP (fun q => isGameQuery q = true) f := fun out => by
          simpa only [hT, ↓reduceIte, Nat.succ_sub_one] using hK out
        exact hStep used gq s₁ t s₂ (by omega) hRel
          (fun out s₁' t' =>
            (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
              (runWithFuel step (k out) s₁' f)).run t' >>= fun r => f₁ r.1.1 r.1.2 r.2)
          (fun out s₂' =>
            (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + target)
              (k out)).run s₂' >>= fun p => f₂ p.1 p.2)
          (fun out s₁' t' s₂' hRel' =>
            ih out (used + 1) f (by omega) (hQb' out) s₁' t' s₂' hRel'
              (fun b a c d u' hlo hhi hr => hf b a c d u' (by omega) (by omega) hr))

/-! ## 4. Invariant and per-step relational simulation (`hkdfPrfStepPrim` vs `hndlPrfHybridImpl`) -/

/-- State relation between the reduction state `(pst, cCache)` and the hybrid state `hst` at
cutoff `kVal` and challenge bit `bChal`. -/
private structure PrfRel (S : Setup) (b : QueryBudget) (tbl : HndlTables S)
    (kVal : ℕ) (bChal : Bool) (used : ℕ)
    (pst : HndlPrfState S) (cCache : List (Bytes × DRKey)) (hst : HndlPrfState S) : Prop where
  used_le   : used ≤ b.q_total
  base_eq   : pst.base = hst.base
  len_inv   : StateLenInv S used hst.base
  spk_inv   : ∀ x ∈ hst.base.spkBundles,
    ∃ (hu : x.1.1 < S.N_id) (hj : x.1.2 < S.N_recv),
      x.2.pqspkPk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).1 ∧
      x.2.pqspkSk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).2
  lt_cache  : ∀ e ∈ pst.prfCache, e.1.1 < kVal
  lt_find   : ∀ idx pfx, idx < kVal →
    pst.prfCache.find? (fun (t, _) => t == (idx, pfx)) =
      hst.prfCache.find? (fun (t, _) => t == (idx, pfx))
  eq_find   : bChal = false → ∀ pfx,
    (cCache.find? (fun (m, _) => m == pfx)).map Prod.snd =
      (hst.prfCache.find? (fun (t, _) => t == (kVal, pfx))).map Prod.snd

private theorem prfRel_update_base {S : Setup} {b : QueryBudget} {tbl : HndlTables S}
    {kVal : ℕ} {bChal : Bool} {used : ℕ}
    {pst hst : HndlPrfState S} {cCache : List (Bytes × DRKey)}
    (hRel : PrfRel S b tbl kVal bChal used pst cCache hst)
    (hUsed' : used + 1 ≤ b.q_total)
    {base' : KeyIndState S} (hLen' : StateLenInv S (used + 1) base')
    (hSpk' : ∀ x ∈ base'.spkBundles,
      ∃ (hu : x.1.1 < S.N_id) (hj : x.1.2 < S.N_recv),
        x.2.pqspkPk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).1 ∧
        x.2.pqspkSk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).2) :
    PrfRel S b tbl kVal bChal (used + 1) { pst with base := base' } cCache { hst with base := base' } :=
  { used_le  := hUsed'
    base_eq  := rfl
    len_inv  := hLen'
    spk_inv  := hSpk'
    lt_cache := hRel.lt_cache
    lt_find  := hRel.lt_find
    eq_find  := hRel.eq_find }

private theorem prfRel_cons_lt {S : Setup} {b : QueryBudget} {tbl : HndlTables S}
    {kVal : ℕ} {bChal : Bool} {used : ℕ}
    {pst hst : HndlPrfState S} {cCache : List (Bytes × DRKey)}
    (hRel : PrfRel S b tbl kVal bChal used pst cCache hst)
    {idx : ℕ} (hLt : idx < kVal) (pfx : Bytes) (dk : DRKey) :
    PrfRel S b tbl kVal bChal used
      { pst with prfCache := ((idx, pfx), dk) :: pst.prfCache }
      cCache
      { hst with prfCache := ((idx, pfx), dk) :: hst.prfCache } where
  used_le  := hRel.used_le
  base_eq  := hRel.base_eq
  len_inv  := hRel.len_inv
  spk_inv  := hRel.spk_inv
  lt_cache := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact hLt
    · exact hRel.lt_cache e he
  lt_find  := fun idx' pfx' hLt' => by
    simp only [List.find?_cons]
    cases ((idx, pfx) == (idx', pfx'))
    · exact hRel.lt_find idx' pfx' hLt'
    · rfl
  eq_find  := fun hF pfx' => by
    have hNe : ((idx, pfx) == (kVal, pfx')) = false := beq_false_of_ne (by
      intro hEq; have := congrArg Prod.fst hEq; omega)
    simp only [List.find?_cons, hNe]
    exact hRel.eq_find hF pfx'

private theorem prfRel_cons_eq {S : Setup} {b : QueryBudget} {tbl : HndlTables S}
    {kVal : ℕ} {used : ℕ}
    {pst hst : HndlPrfState S} {cCache : List (Bytes × DRKey)}
    (hRel : PrfRel S b tbl kVal false used pst cCache hst)
    (pfx : Bytes) (dk : DRKey) :
    PrfRel S b tbl kVal false used
      pst
      ((pfx, dk) :: cCache)
      { hst with prfCache := ((kVal, pfx), dk) :: hst.prfCache } where
  used_le  := hRel.used_le
  base_eq  := hRel.base_eq
  len_inv  := hRel.len_inv
  spk_inv  := hRel.spk_inv
  lt_cache := hRel.lt_cache
  lt_find  := fun idx' pfx' hLt' => by
    have hNe : ((kVal, pfx) == (idx', pfx')) = false := beq_false_of_ne (by
      intro hEq; have := congrArg Prod.fst hEq; omega)
    simp only [List.find?_cons, hNe]
    exact hRel.lt_find idx' pfx' hLt'
  eq_find  := fun _ pfx' => by
    have hEqB : ((kVal, pfx) == (kVal, pfx')) = (pfx == pfx') := by
      simp
    simp only [List.find?_cons, hEqB]
    cases pfx == pfx'
    · exact hRel.eq_find rfl pfx'
    · rfl

/-- Challenger `hkdfPrfSpec` oracle implementation for fixed `(bChal, ssStar)`. -/
private def prfChalImpl (P : Primitives) (bChal : Bool) (ssStar : Bytes) :
    QueryImpl hkdfPrfSpec (StateT (List (Bytes × DRKey)) ProbComp) :=
  fun (.eval pfx) => do
    if bChal then
      return P.hkdfDerive96 (pfx ++ ssStar)
    else
      let cache ← get
      match cache.find? (fun (m, _) => m == pfx) with
      | some (_, dk) => return dk
      | none =>
        let dk ← liftM sampleDRKey96
        set ((pfx, dk) :: cache)
        return dk

private theorem evalPrfStep_rel {S : Setup} {b : QueryBudget} {P : Primitives}
    {tbl : HndlTables S} {k : Fin (S.N_spk_tot * S.N_send_tot)} {bChal : Bool}
    {ssStar : Bytes} (hSsStar : tbl.randSs k = ssStar)
    {randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes}
    (hRandNe : ∀ idx, idx ≠ k → randSs idx = tbl.randSs idx)
    {used : ℕ} {pst hst : HndlPrfState S} {cCache : List (Bytes × DRKey)}
    (hRel : PrfRel S b tbl k.val bChal used pst cCache hst)
    (idx : Fin (S.N_spk_tot * S.N_send_tot)) (dhPfx : Bytes)
    {β : Type}
    (k₁ : DRKey → List ((Nat × Bytes) × DRKey) → List (Bytes × DRKey) → ProbComp β)
    (k₂ : DRKey → List ((Nat × Bytes) × DRKey) → ProbComp β)
    (hCont : ∀ dk cache₁' cCache' cache₂',
      PrfRel S b tbl k.val bChal used
        { pst with prfCache := cache₁' } cCache' { hst with prfCache := cache₂' } →
      k₁ dk cache₁' cCache' =ᵈ k₂ dk cache₂') :
    ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
        prfChalImpl P bChal ssStar)
      (if idx.val < k.val then
         embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx))
       else if idx.val == k.val then
         chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk => pure (dk, pst.prfCache)
       else
         primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk => pure (dk, pst.prfCache))).run cCache >>=
      fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
    ((if idx.val < (if bChal then k.val else k.val + 1) then
        evalPrfCache hst.prfCache (idx.val, dhPfx)
      else
        pure (P.hkdfDerive96 (dhPfx ++ tbl.randSs idx), hst.prfCache)) >>=
      fun p => k₂ p.1 p.2) := by
  by_cases hLt : idx.val < k.val
  · have hLt2 : idx.val < (if bChal then k.val else k.val + 1) := by
      cases bChal <;> simp <;> omega
    simp only [hLt, hLt2, ↓reduceIte, simulateQ_embedUnifTo_stateT, bind_assoc, pure_bind]
    unfold evalPrfCache
    rw [hRel.lt_find idx.val dhPfx hLt]
    cases hst.prfCache.find? (fun (t, _) => t == (idx.val, dhPfx)) with
    | some p =>
      simp only [pure_bind]
      exact hCont p.2 pst.prfCache cCache hst.prfCache hRel
    | none =>
      simp only [bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
      exact hCont dk _ cCache _ (prfRel_cons_lt hRel hLt dhPfx dk)
  · simp only [hLt, ↓reduceIte]
    by_cases hEq : idx = k
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
        simulateQ_chalQ_stateT, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
      unfold prfChalImpl
      cases bChal
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_add_one, StateT.run_bind, StateT.run_get,
          pure_bind]
        unfold evalPrfCache
        have hFind := hRel.eq_find rfl dhPfx
        cases h1 : cCache.find? (fun (m, _) => m == dhPfx) with
        | none =>
          rw [h1, Option.map_none] at hFind
          cases h2 : hst.prfCache.find? (fun (t, _) => t == (idx.val, dhPfx)) with
          | none =>
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind]
            refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
            exact hCont dk pst.prfCache ((dhPfx, dk) :: cCache) (((idx.val, dhPfx), dk) :: hst.prfCache)
              (prfRel_cons_eq hRel dhPfx dk)
          | some q => rw [h2, Option.map_some] at hFind; nomatch hFind
        | some p =>
          rw [h1, Option.map_some] at hFind
          cases h2 : hst.prfCache.find? (fun (t, _) => t == (idx.val, dhPfx)) with
          | none => rw [h2, Option.map_none] at hFind; nomatch hFind
          | some q =>
            rw [h2, Option.map_some] at hFind
            injection hFind with hDk
            simp only [StateT.run_pure, pure_bind, hDk]
            exact hCont q.2 pst.prfCache cCache hst.prfCache hRel
      · simp only [↓reduceIte, hLt, StateT.run_pure, pure_bind, hSsStar]
        exact hCont _ pst.prfCache cCache hst.prfCache hRel
    · have hValNe : idx.val ≠ k.val := fun hv => hEq (Fin.ext hv)
      have hBeqF : (idx.val == k.val) = false := beq_false_of_ne hValNe
      have hNotLt2 : ¬ idx.val < (if bChal then k.val else k.val + 1) := by
        cases bChal <;> simp <;> omega
      simp only [hBeqF, Bool.false_eq_true, hNotLt2, ↓reduceIte, simulateQ_bind, StateT.run_bind]
      rw [(SimPure.primQ P _).2 _ _ _, pure_bind, simulateQ_pure, StateT.run_pure, pure_bind]
      dsimp only [evalPrim]
      rw [hRandNe idx hEq]
      exact hCont _ pst.prfCache cCache hst.prfCache hRel

private theorem commonStepPrim_sim_hndlKemHybrid {ι : Type} {C : OracleSpec.{0, 0} ι}
    {S : Setup} (P : Primitives)
    (tbl : HndlTables S) (q : KeyIndQuery S) (st : KeyIndState S)
    (hNonInitAcc : ∀ u i b, q ≠ .initiateOPK u i b)
    (hNonInitNo : ∀ u i b, q ≠ .initiateNoOPK u i b)
    (hNonAcc : ∀ k j o h, q ≠ .acceptOPK k j o h)
    (hNonAccNo : ∀ k j l h, q ≠ .acceptNoOPK k j l h) :
    SimProb (C := C) P
      (commonStepPrim S tbl.kemKeys q st)
      ((hndlKemHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl q).run st) := by
  cases q with
  | initPrin u =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl1KeyReal]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine (SimProb.embedUnif P sampleScalar32).bind fun sec => ?_
      refine SimProb.bind_pure (SimPure.primQ P (.x25519Base sec)) ?_
      exact SimProb.pure P _
    · simp only [↓reduceIte, StateT.run_pure]
      exact SimProb.pure P _
  | corruptIK u =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.find? (fun (idx, _) => idx == u.val) <;>
      simp [StateT.run_set, StateT.run_pure, SimProb.pure]
  | genSPK u j =>
    dsimp only [commonStepPrim, hndlKemHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [StateT.run_pure, SimProb.pure]
      | some uP =>
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind]
        refine (SimProb.embedUnif P sampleScalar32).bind fun spkSk => ?_
        refine SimProb.bind_pure (SimPure.primQ P (.x25519Base spkSk)) ?_
        refine (SimProb.embedUnif P sampleRandom64).bind fun rSpk => ?_
        refine SimProb.bind_pure (SimPure.primQ P (.sigSign uP.2.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk)) ?_
        refine (SimProb.embedUnif P sampleRandom64).bind fun rPq => ?_
        refine SimProb.bind_pure (SimPure.primQ P (.sigSign uP.2.secIKAsign (encodeKEM (tbl.kemKeys (spkFlatIdx S u j)).1) rPq)) ?_
        exact SimProb.pure P _
    · simp only [↓reduceIte, StateT.run_pure]
      exact SimProb.pure P _
  | genOPK u j o =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine (SimProb.embedUnif P sampleScalar32).bind fun opkSk => ?_
      refine SimProb.bind_pure (SimPure.primQ P (.x25519Base opkSk)) ?_
      exact SimProb.pure P _
    · simp only [↓reduceIte, StateT.run_pure]
      exact SimProb.pure P _
  | testSession sid =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases isKeyIndSessionTestable st sid
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure]
      exact SimProb.pure P _
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases st.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        exact SimProb.pure P _
      | none =>
        cases st.respSessions.find? (fun r => r.sid == sid) <;>
          simp [StateT.run_set, StateT.run_pure, SimProb.pure]
  | roQuery _ =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    exact SimProb.pure P _
  | revealDhSecrets =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    exact SimProb.pure P _
  | revealSessionKey sid =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      cases hT : e.tested <;> simp [hT, StateT.run_set, StateT.run_pure, SimProb.pure]
    | none =>
      cases st.respSessions.find? (fun r => r.sid == sid) with
      | none => simp [StateT.run_pure, SimProb.pure]
      | some r => cases hT : r.tested <;> simp [hT, StateT.run_set, StateT.run_pure, SimProb.pure]
  | registerKey sk =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl, registerAdvKey]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases sk.length != 32
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind]
      exact SimProb.bind_pure (SimPure.primQ P (.x25519Base sk)) (SimProb.pure P _)
    · simp [StateT.run_pure, SimProb.pure]
  | revealSpkSk u j =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;>
      simp [StateT.run_set, StateT.run_pure, SimProb.pure]
  | initiateOPK u i b => exact absurd rfl (hNonInitAcc u i b)
  | initiateNoOPK u i b => exact absurd rfl (hNonInitNo u i b)
  | acceptOPK k j o h => exact absurd rfl (hNonAcc k j o h)
  | acceptNoOPK k j l h => exact absurd rfl (hNonAccNo k j l h)

private theorem commonStep_preserves_spkInv {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (q : KeyIndQuery S) (st : KeyIndState S)
    (hNonInitAcc : ∀ u i b, q ≠ .initiateOPK u i b)
    (hNonInitNo : ∀ u i b, q ≠ .initiateNoOPK u i b)
    (hNonAcc : ∀ k j o h, q ≠ .acceptOPK k j o h)
    (hNonAccNo : ∀ k j l h, q ≠ .acceptNoOPK k j l h)
    (hSpk : ∀ x ∈ st.spkBundles,
      ∃ (hu : x.1.1 < S.N_id) (hj : x.1.2 < S.N_recv),
        x.2.pqspkPk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).1 ∧
        x.2.pqspkSk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).2)
    {p : (keyIndSpec S).Range q × KeyIndState S}
    (hp : p ∈ support ((hndlKemHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl q).run st)) :
    ∀ x ∈ p.2.spkBundles,
      ∃ (hu : x.1.1 < S.N_id) (hj : x.1.2 < S.N_recv),
        x.2.pqspkPk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).1 ∧
        x.2.pqspkSk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).2 := by
  cases q with
  | initPrin u =>
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl1KeyReal] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hA : st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨_, _, rfl⟩; exact hSpk
    · simp only [hA, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hSpk
  | corruptIK u =>
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hF : st.principals.find? (fun (idx, _) => idx == u.val) <;>
      (simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp; subst hp; exact hSpk)
  | genSPK u j =>
    dsimp only [hndlKemHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hA : st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hp
      cases hP : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hSpk
      | some uP =>
        simp only [hP, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨_, _, _, _, _, _, rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨u.isLt, j.isLt, rfl, rfl⟩
        · exact hSpk x hx
    · simp only [hA, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hSpk
  | genOPK u j o =>
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hA : st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨_, _, rfl⟩; exact hSpk
    · simp only [hA, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hSpk
  | testSession sid =>
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hTest : isKeyIndSessionTestable st sid
    · simp only [hTest, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      subst hp; exact hSpk
    · simp only [hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h1 : st.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        simp only [h1, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp
        subst hp; exact hSpk
      | none =>
        simp only [h1] at hp
        cases h2 : st.respSessions.find? (fun r => r.sid == sid) <;>
          (simp only [h2, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp; subst hp; exact hSpk)
  | roQuery _ =>
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp [StateT.run_pure] at hp
    subst hp; exact hSpk
  | revealDhSecrets =>
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp [StateT.run_get] at hp
    subst hp; exact hSpk
  | revealSessionKey sid =>
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases h1 : st.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      simp only [h1] at hp
      cases hT : e.tested <;>
        (simp only [hT, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; subst hp; exact hSpk)
    | none =>
      simp only [h1] at hp
      cases h2 : st.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        simp only [h2, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hSpk
      | some r =>
        simp only [h2] at hp
        cases hT : r.tested <;>
          (simp only [hT, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; subst hp; exact hSpk)
  | registerKey sk =>
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl, registerAdvKey] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hL : (sk.length != 32) <;>
      (simp only [hL, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; subst hp; exact hSpk)
  | revealSpkSk u j =>
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hF : st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none =>
      simp only [hF, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hSpk
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp
      subst hp
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      split_ifs <;> exact hSpk y hy
  | initiateOPK u i b => exact absurd rfl (hNonInitAcc u i b)
  | initiateNoOPK u i b => exact absurd rfl (hNonInitNo u i b)
  | acceptOPK k j o h => exact absurd rfl (hNonAcc k j o h)
  | acceptNoOPK k j l h => exact absurd rfl (hNonAccNo k j l h)

private theorem hndlPrfHybridInitiate_tail_eq {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (pst : HndlPrfState S)
    (prfCache' : List ((Nat × Bytes) × DRKey)) :
    ((do
      let hdr : HandshakeHdr := {
        ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bundle.spkId,
        opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
      let honestPeer := isHonestUncorruptedPeer P pst.base.principals bundle.ikB
      let (spkHon, opkHon, pqspkHon) :=
        checkBundleProvenance P pst.base.principals pst.base.spkBundles pst.base.opkEntries bundle
      let sessEntry : KeyIndInitiatorEntry S := {
        sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
        peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
        peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
        pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
        drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
      let drKeyRand ← match keyIndPartnerRandKey? P pst.base.respSessions sessEntry with
        | some dk => pure dk
        | none    => liftM sampleDRKey96
      set ({
        base := { pst.base with sessions := { sessEntry with drKeyRand := drKeyRand } :: pst.base.sessions }
        prfCache := prfCache' } : HndlPrfState S)
      match findHonestPrincipal P pst.base.principals bundle.ikB with
      | some _ => return KeyIndResponse.hdrResp hdr
      | none   => return KeyIndResponse.initUnfreshResp drKeyReal hdr :
      StateT (HndlPrfState S) ProbComp KeyIndResponse).run pst) =
    (fun p => (p.1, ({ base := p.2, prfCache := prfCache' } : HndlPrfState S))) <$>
      finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal pst.base := by
  unfold finishInitiateProb
  dsimp only
  split
  next _ heq =>
    simp only [heq, StateT.run_bind, StateT.run_set, pure_bind]
    cases findHonestPrincipal P pst.base.principals bundle.ikB <;>
      simp [StateT.run_pure]
  next heq =>
    simp only [heq, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    refine bind_congr fun dk => ?_
    cases findHonestPrincipal P pst.base.principals bundle.ikB <;>
      simp [StateT.run_pure]

private theorem hndlPrfHybridInitiate_tail_eq_match {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (pst : HndlPrfState S)
    (prfCache' : List ((Nat × Bytes) × DRKey)) :
    (let hdr : HandshakeHdr := {
        ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bundle.spkId,
        opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
      let honestPeer := isHonestUncorruptedPeer P pst.base.principals bundle.ikB
      let (spkHon, opkHon, pqspkHon) :=
        checkBundleProvenance P pst.base.principals pst.base.spkBundles pst.base.opkEntries bundle
      let sessEntry : KeyIndInitiatorEntry S := {
        sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
        peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
        peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
        pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
        drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
      ((match keyIndPartnerRandKey? P pst.base.respSessions sessEntry with
        | some drKeyRand => do
          set ({ base := { pst.base with sessions := { sessEntry with drKeyRand := drKeyRand } :: pst.base.sessions }
                 prfCache := prfCache' } : HndlPrfState S)
          match findHonestPrincipal P pst.base.principals bundle.ikB with
          | some _ => return KeyIndResponse.hdrResp hdr
          | none   => return KeyIndResponse.initUnfreshResp drKeyReal hdr
        | none => do
          let drKeyRand ← liftM sampleDRKey96
          set ({ base := { pst.base with sessions := { sessEntry with drKeyRand := drKeyRand } :: pst.base.sessions }
                 prfCache := prfCache' } : HndlPrfState S)
          match findHonestPrincipal P pst.base.principals bundle.ikB with
          | some _ => return KeyIndResponse.hdrResp hdr
          | none   => return KeyIndResponse.initUnfreshResp drKeyReal hdr) :
        StateT (HndlPrfState S) ProbComp KeyIndResponse).run pst) =
    (fun p => (p.1, ({ base := p.2, prfCache := prfCache' } : HndlPrfState S))) <$>
      finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal pst.base := by
  rw [← hndlPrfHybridInitiate_tail_eq]
  dsimp only
  split <;> simp [StateT.run_bind]

private theorem hkdfPrfInitStepPrim_rel {S : Setup} (P : Primitives) (b : QueryBudget)
    (tbl : HndlTables S) (k : Fin (S.N_spk_tot * S.N_send_tot)) (bChal : Bool)
    (ssStar : Bytes) (hSsStar : tbl.randSs k = ssStar)
    (ekPks : Fin S.N_send_tot → Bytes) (hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s))
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hEnc : ∀ idx, kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2)
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (hRandNe : ∀ idx, idx ≠ k → randSs idx = tbl.randSs idx)
    (sid : SessionId S) (hSlot : (sendSlotIdx sid).isSome = true)
    (u : Fin S.N_id) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput)
    (used : ℕ) (hUsed' : used + 1 ≤ b.q_total)
    (pst hst : HndlPrfState S) (cCache : List (Bytes × DRKey))
    (hRel : PrfRel S b tbl k.val bChal used pst cCache hst)
    {β : Type}
    (k₁ : KeyIndResponse → HndlPrfState S → List (Bytes × DRKey) → ProbComp β)
    (k₂ : KeyIndResponse → HndlPrfState S → ProbComp β)
    (hCont : ∀ out pst' cCache' hst',
      PrfRel S b tbl k.val bChal (used + 1) pst' cCache' hst' →
      k₁ out pst' cCache' =ᵈ k₂ out hst') :
    ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
        prfChalImpl P bChal ssStar)
      (hkdfPrfInitStepPrim S b tbl.ekSks ekPks kemEncs randSs k.val sid u sSlot bundle pst)).run cCache >>=
      fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
    ((hndlPrfHybridInitiate S P (if bChal then k.val else k.val + 1) tbl sid u sSlot bundle).run hst >>=
      fun p => k₂ p.1 p.2) := by
  have hRelMono : PrfRel S b tbl k.val bChal (used + 1) pst cCache hst :=
    { hRel with used_le := hUsed', len_inv := hRel.len_inv.mono (Nat.le_succ used) }
  have hBase := hRel.base_eq
  unfold hkdfPrfInitStepPrim hndlPrfHybridInitiate
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hBase]
  cases hAny : hst.base.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hP : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact hCont .noneResp pst cCache hst hRelMono
    | some uP =>
      simp only [simulateQ_bind, StateT.run_bind]
      have hAdvLen : hst.base.advKeys.length ≤ b.q_total :=
        le_trans hRel.len_inv.adv_len hRel.used_le
      rw [List.take_of_length_le hRel.len_inv.prins_len,
        List.take_of_length_le hRel.len_inv.spks_len,
        List.take_of_length_le hRel.len_inv.opks_len,
        List.take_of_length_le hAdvLen,
        (koskBundleOkPrim_simPure P _ _ _ _ bundle).2 _ _ _, pure_bind]
      cases hKosk : koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle
      · simp only [Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
        exact hCont .noneResp pst cCache hst hRelMono
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
        rw [(resolveSigPkPrim_simPure P _ bundle.ikB).2 _ _ _, pure_bind,
          (SimPure.primQ P _).2 _ _ _, pure_bind,
          (SimPure.primQ P _).2 _ _ _, pure_bind]
        dsimp only [evalPrim]
        by_cases hSig : (P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB)
            (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB)
              (encodeKEM bundle.pqspkB) bundle.pqspkSig) = false
        · simp only [hSig, Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp pst cCache hst hRelMono
        · have hSigT : (P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB)
              (encodeEC bundle.spkB) bundle.spkSig &&
              P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB)
                (encodeKEM bundle.pqspkB) bundle.pqspkSig) = true :=
            Bool.eq_true_of_not_eq_false hSig
          simp only [hSigT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            simulateQ_bind, StateT.run_bind]
          rw [(SimPure.primQ P _).2 _ _ _, pure_bind,
            (SimPure.primQ P _).2 _ _ _, pure_bind,
            (SimPure.primQ P _).2 _ _ _, pure_bind]
          have hDh4 : (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                prfChalImpl P bChal ssStar)
              (match bundle.opkB? with
               | none => pure (none : Option Bytes)
               | some (_, opkPk) => primChalQ (.x25519 (tbl.ekSks sSlot) opkPk) >>= fun dh4 => pure (some dh4))).run cCache =
              pure (bundle.opkB?.map (fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk), cCache) := by
            cases bundle.opkB? with
            | none => simp
            | some p =>
              rw [simulateQ_bind, StateT.run_bind, (SimPure.primQ P _).2 _ _ _, pure_bind,
                simulateQ_pure, StateT.run_pure]
              rfl
          rw [hDh4, pure_bind]
          dsimp only [evalPrim]
          have hFinish : ∀ drKeyReal kemCt cache₁' cCache' cache₂',
              PrfRel S b tbl k.val bChal used
                { pst with prfCache := cache₁' } cCache' { hst with prfCache := cache₂' } →
              ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                  prfChalImpl P bChal ssStar)
                (finishInitiatePrim S sid uP.2 bundle (tbl.ekSks sSlot) (ekPks sSlot) kemCt drKeyReal hst.base >>=
                  fun (resp, st') => pure (resp, ({ base := st', prfCache := cache₁' } : HndlPrfState S)))).run cCache' >>=
                fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
              ((fun p => (p.1, ({ base := p.2, prfCache := cache₂' } : HndlPrfState S))) <$>
                finishInitiateProb S P sid uP.2 bundle (tbl.ekSks sSlot) kemCt drKeyReal hst.base >>=
                fun p => k₂ p.1 p.2) := by
            intro drKeyReal kemCt cache₁' cCache' cache₂' hRel'
            rw [simulateQ_bind, StateT.run_bind,
              (finishInitiatePrim_simProb P sid uP.2 bundle (tbl.ekSks sSlot) (ekPks sSlot)
                kemCt (hEk sSlot) drKeyReal hst.base hRel.len_inv).2 _ _ _]
            simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure, bind_map_left]
            refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
            have hLen' := stateLenInv_finishInitiateProb hRel.len_inv hSlot hAny hp
            have hSpkEq : p.2.spkBundles = hst.base.spkBundles := by
              unfold finishInitiateProb at hp
              simp only [mem_support_bind_iff] at hp
              rcases hp with ⟨_, _, hp⟩
              cases hf : findHonestPrincipal P hst.base.principals bundle.ikB <;>
                (simp only [hf, mem_support_pure_iff] at hp; subst hp; rfl)
            have hRelNext : PrfRel S b tbl k.val bChal (used + 1)
                { base := p.2, prfCache := cache₁' } cCache' { base := p.2, prfCache := cache₂' } :=
              prfRel_update_base hRel' hUsed' hLen' (fun x hx => hRel.spk_inv x (hSpkEq ▸ hx))
            exact hCont p.1 _ cCache' _ hRelNext
          cases hHon : findHonestBundleIdx S hst.base.spkBundles bundle.pqspkB with
          | none =>
            dsimp only
            simp only [simulateQ_bind, StateT.run_bind, simulateQ_embedUnifTo_stateT,
              StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
            refine evalDistEq_bind_right_of_mem_support _ fun coins _ => ?_
            rw [(SimPure.primQ P (.kemEncaps bundle.pqspkB coins)).2 _ _ _, pure_bind]
            dsimp only [evalPrim]
            cases hE : P.kemEncaps bundle.pqspkB coins with
            | none =>
              simp only [simulateQ_pure, StateT.run_pure, pure_bind]
              exact hCont .noneResp pst cCache hst hRelMono
            | some res =>
              rcases res with ⟨ss0, ct⟩
              rw [simulateQ_bind, StateT.run_bind, (SimPure.primQ P _).2 _ _ _, pure_bind,
                simulateQ_pure, StateT.run_pure, pure_bind]
              dsimp only [evalPrim]
              refine (hFinish _ ct pst.prfCache cCache hst.prfCache hRel).trans ?_
              rw [← hndlPrfHybridInitiate_tail_eq_match]
              rfl
          | some bIdx =>
            dsimp only
            have hBundlePk : bundle.pqspkB = (tbl.kemKeys bIdx).1 := by
              unfold findHonestBundleIdx at hHon
              cases hFindB : hst.base.spkBundles.find? (fun (_, b) => b.pqspkPk == bundle.pqspkB) with
              | none => simp [hFindB] at hHon
              | some x =>
                simp only [hFindB] at hHon
                have hMem := List.mem_of_find?_eq_some hFindB
                have hPkEq0 := List.find?_some hFindB
                dsimp only at hPkEq0
                have hPkEq : x.2.pqspkPk = bundle.pqspkB := beq_iff_eq.mp hPkEq0
                obtain ⟨hu, hj, hTablePk, _⟩ := hRel.spk_inv x hMem
                have hlt : x.1.1 < S.N_id ∧ x.1.2 < S.N_recv := ⟨hu, hj⟩
                simp only [hlt] at hHon
                injection hHon with hHon
                rw [← hPkEq, hTablePk, hHon]
            let idx := pairFlatIdx S bIdx sSlot
            have hEncEq : kemEncs idx = P.kemEncaps bundle.pqspkB (tbl.kemCoins idx) := by
              rw [hEnc idx, pairUnflat_pairFlatIdx]; unfold kemEncAt; rw [hBundlePk]
            rw [hEncEq]
            cases hE : P.kemEncaps bundle.pqspkB (tbl.kemCoins idx) with
            | none =>
              simp only [simulateQ_pure, StateT.run_pure, pure_bind]
              exact hCont .noneResp pst cCache hst hRelMono
            | some res =>
              dsimp only
              let dhPfx := buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                (bundle.opkB?.map fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk)
              have hStep := evalPrfStep_rel (P := P) hSsStar hRandNe hRel idx dhPfx
                (fun dk cache₁' cCache' =>
                  (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                      prfChalImpl P bChal ssStar)
                    (finishInitiatePrim S sid uP.2 bundle (tbl.ekSks sSlot) (ekPks sSlot) res.2 dk hst.base >>=
                      fun (resp, st') => pure (resp, ({ base := st', prfCache := cache₁' } : HndlPrfState S)))).run cCache' >>=
                    fun r => k₁ r.1.1 r.1.2 r.2)
                (fun dk cache₂' =>
                  (fun p => (p.1, ({ base := p.2, prfCache := cache₂' } : HndlPrfState S))) <$>
                    finishInitiateProb S P sid uP.2 bundle (tbl.ekSks sSlot) res.2 dk hst.base >>=
                    fun p => k₂ p.1 p.2)
                (fun dk cache₁' cCache' cache₂' hRel' =>
                  hFinish dk res.2 cache₁' cCache' cache₂' hRel')
              have hLhsEq :
                  ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                      prfChalImpl P bChal ssStar)
                    ((if idx.val < k.val then
                        embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>=
                          fun (dk, cache') => pure (some (dk, res.2, cache'))
                      else if idx.val == k.val then
                        chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>=
                          fun dk => pure (some (dk, res.2, pst.prfCache))
                      else
                        primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>=
                          fun dk => pure (some (dk, res.2, pst.prfCache))))).run cCache >>= fun r =>
                    (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                        prfChalImpl P bChal ssStar)
                      (match r.1 with
                       | none => pure (.noneResp, pst)
                       | some (drKeyReal, kemCt, prfCache') =>
                         finishInitiatePrim S sid uP.2 bundle (tbl.ekSks sSlot) (ekPks sSlot) kemCt drKeyReal hst.base >>=
                           fun (resp, st') => pure (resp, ({ base := st', prfCache := prfCache' } : HndlPrfState S)))).run r.2 >>=
                    fun r2 => k₁ r2.1.1 r2.1.2 r2.2) =
                  ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                      prfChalImpl P bChal ssStar)
                    (if idx.val < k.val then
                       embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx))
                     else if idx.val == k.val then
                       chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk => pure (dk, pst.prfCache)
                     else
                       primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk => pure (dk, pst.prfCache))).run cCache >>=
                    fun r =>
                      (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                          prfChalImpl P bChal ssStar)
                        (finishInitiatePrim S sid uP.2 bundle (tbl.ekSks sSlot) (ekPks sSlot) res.2 r.1.1 hst.base >>=
                          fun (resp, st') => pure (resp, ({ base := st', prfCache := r.1.2 } : HndlPrfState S)))).run r.2 >>=
                        fun r2 => k₁ r2.1.1 r2.1.2 r2.2) := by
                by_cases h1 : idx.val < k.val
                · simp [h1]
                · simp only [h1, ↓reduceIte]
                  by_cases h2 : (idx.val == k.val) = true <;>
                    simp [h2]
              simp only [bind_assoc]
              rw [hLhsEq]
              refine hStep.trans ?_
              by_cases h1 : idx.val < (if bChal then k.val else k.val + 1)
              · dsimp only [idx] at h1 ⊢
                simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                  bind_assoc, pure_bind]
                refine evalDistEq_bind_right_of_mem_support _ fun p _ => ?_
                rw [← hndlPrfHybridInitiate_tail_eq_match]
                rfl
              · dsimp only [idx] at h1 ⊢
                simp only [h1, ↓reduceIte, pure_bind]
                rw [← hndlPrfHybridInitiate_tail_eq_match]
                rfl
  · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
    exact hCont .noneResp pst cCache hst hRelMono

set_option maxHeartbeats 800000 in
private theorem hkdfPrfStepPrim_rel {S : Setup} (P : Primitives) (b : QueryBudget)
    (tbl : HndlTables S) (k : Fin (S.N_spk_tot * S.N_send_tot)) (bChal : Bool)
    (ssStar : Bytes) (hSsStar : tbl.randSs k = ssStar)
    (ekPks : Fin S.N_send_tot → Bytes) (hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s))
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hEnc : ∀ idx, kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2)
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (hRandNe : ∀ idx, idx ≠ k → randSs idx = tbl.randSs idx)
    (used : ℕ) (hUsed' : used + 1 ≤ b.q_total)
    (q : KeyIndQuery S) (pst hst : HndlPrfState S) (cCache : List (Bytes × DRKey))
    (hRel : PrfRel S b tbl k.val bChal used pst cCache hst)
    {β : Type}
    (k₁ : (keyIndSpec S).Range q → HndlPrfState S → List (Bytes × DRKey) → ProbComp β)
    (k₂ : (keyIndSpec S).Range q → HndlPrfState S → ProbComp β)
    (hCont : ∀ out pst' cCache' hst',
      PrfRel S b tbl k.val bChal (used + 1) pst' cCache' hst' →
      k₁ out pst' cCache' =ᵈ k₂ out hst') :
    ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
        prfChalImpl P bChal ssStar)
      (hkdfPrfStepPrim S b tbl.kemKeys tbl.ekSks ekPks kemEncs randSs k.val q pst)).run cCache >>=
      fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
    ((hndlPrfHybridImpl S P (if bChal then k.val else k.val + 1) tbl q).run hst >>=
      fun p => k₂ p.1 p.2) := by
  have hRelMono : PrfRel S b tbl k.val bChal (used + 1) pst cCache hst :=
    { hRel with used_le := hUsed', len_inv := hRel.len_inv.mono (Nat.le_succ used) }
  have hBase := hRel.base_eq
  have hCt : ∀ bIdx sSlot, (kemEncs (pairFlatIdx S bIdx sSlot)).map Prod.snd = kemCtAt P tbl bIdx sSlot := by
    intro bIdx sSlot
    rw [hEnc, pairUnflat_pairFlatIdx]; rfl
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hkdfPrfInitStepPrim_rel P b tbl k bChal ssStar hSsStar ekPks hEk kemEncs hEnc
        randSs hRandNe (.sendOPK u i) rfl u (sendOpkFlatIdx S u i) bundle used hUsed' pst hst cCache hRel k₁ k₂ hCont
    · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
      exact hCont .noneResp pst cCache hst hRelMono
  | initiateNoOPK u i bundle =>
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hkdfPrfInitStepPrim_rel P b tbl k bChal ssStar hSsStar ekPks hEk kemEncs hEnc
        randSs hRandNe (.sendNoOPK u i) rfl u (sendNoOpkFlatIdx S u i) bundle used hUsed' pst hst cCache hRel k₁ k₂ hCont
    · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
      exact hCont .noneResp pst cCache hst hRelMono
  | acceptOPK kB j o hdr =>
    dsimp only [hkdfPrfStepPrim, hkdfPrfAcceptOpkStepPrim, hndlPrfHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hBase]
    cases hHdr : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 &&
        hdr.ekAPk.length == 32))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hUsedO : hst.base.usedRecvOPK.contains (kB.val, j.val, o.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
        have hAdvLen : hst.base.advKeys.length ≤ b.q_total :=
          le_trans hRel.len_inv.adv_len hRel.used_le
        rw [List.take_of_length_le hRel.len_inv.prins_len, List.take_of_length_le hAdvLen,
          (koskSenderOkPrim_simPure P _ _ hdr.ikAPk).2 _ _ _, pure_bind]
        cases hKosk : koskSenderOk P hst.base.principals hst.base.advKeys hdr.ikAPk
        · simp only [Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp pst cCache hst hRelMono
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hP : hst.base.principals.find? (fun (idx, _) => idx == kB.val) with
          | none =>
            simp only [simulateQ_pure, StateT.run_pure, pure_bind]
            exact hCont .noneResp pst cCache hst hRelMono
          | some kP =>
            cases hB : hst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none =>
              simp only [simulateQ_pure, StateT.run_pure, pure_bind]
              exact hCont .noneResp pst cCache hst hRelMono
            | some bP =>
              cases hO : hst.base.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
              | none =>
                simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                exact hCont .noneResp pst cCache hst hRelMono
              | some oP =>
                cases hCons : oP.2.consumed
                · simp only [hCons, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
                  rw [(acceptKeysPreChecksPrim_simPure P _).2 _ _ _, pure_bind]
                  cases hPre : acceptKeysPreChecks P _
                  · simp only [Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
                    exact hCont .noneResp pst cCache hst hRelMono
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      simulateQ_bind, StateT.run_bind]
                    rw [(SimPure.primQ P _).2 _ _ _, pure_bind,
                      (SimPure.primQ P _).2 _ _ _, pure_bind,
                      (SimPure.primQ P _).2 _ _ _, pure_bind,
                      (SimPure.primQ P _).2 _ _ _, pure_bind]
                    dsimp only [evalPrim]
                    rw [findHonestCtSlotPrecomp_eq P tbl kemEncs hCt]
                    let dhPfx := buildDhPrefix (P.x25519 bP.2.spkSk hdr.ikAPk)
                      (P.x25519 kP.2.secIKA0 hdr.ekAPk) (P.x25519 bP.2.spkSk hdr.ekAPk)
                      (some (P.x25519 oP.2.opkSk hdr.ekAPk))
                    let stMid : KeyIndState S := { hst.base with
                      opkEntries := hst.base.opkEntries.map (fun (idx, e) =>
                        if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                      usedRecvOPK := (kB.val, j.val, o.val) :: hst.base.usedRecvOPK,
                      seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys
                        kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                    have hTail : ∀ drKey cache₁' cCache' cache₂',
                        PrfRel S b tbl k.val bChal used
                          { pst with prfCache := cache₁' } cCache' { hst with prfCache := cache₂' } →
                        ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                            prfChalImpl P bChal ssStar)
                          (findHonestPrincipalPrim hst.base.principals hdr.ikAPk >>= fun hp =>
                           recordKeyIndRespPrim {
                             sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                             opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                             senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } stMid >>= fun stFinal =>
                           match hp with
                           | some _ => pure (.acceptFreshResp, ({ base := stFinal, prfCache := cache₁' } : HndlPrfState S))
                           | none => pure (.drKeyResp drKey, ({ base := stFinal, prfCache := cache₁' } : HndlPrfState S)))).run cCache' >>=
                          fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
                        (((recordKeyIndResp S P {
                            sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                            opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                            senderHonest := (findHonestPrincipal P hst.base.principals hdr.ikAPk).isSome,
                            drKeyReal := drKey, drKeyRand := drKey }).run stMid) >>= fun p =>
                          match findHonestPrincipal P hst.base.principals hdr.ikAPk with
                          | some _ => k₂ .acceptFreshResp { base := p.2, prfCache := cache₂' }
                          | none => k₂ (.drKeyResp drKey) { base := p.2, prfCache := cache₂' }) := by
                      intro drKey cache₁' cCache' cache₂' hRel'
                      rw [simulateQ_bind, StateT.run_bind,
                        (findHonestPrincipalPrim_simPure P _ hdr.ikAPk).2 _ _ _, pure_bind,
                        simulateQ_bind, StateT.run_bind]
                      have hSessLen : stMid.sessions.length ≤ S.N_send_tot := hRel.len_inv.sess_len
                      rw [(recordKeyIndRespPrim_simProb P _ stMid hSessLen).2 _ _ _]
                      simp only [bind_map_left, bind_assoc, pure_bind]
                      refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
                      have hLen' := stateLenInv_acceptOPK_tail kB j o _ _ rfl hRel.len_inv hUsedO (st' := p.2)
                        (by rw [map_eq_bind_pure_comp, mem_support_bind_iff]; exact ⟨p, hp, by simp⟩)
                      have hSpkEq : p.2.spkBundles = hst.base.spkBundles := by
                        unfold recordKeyIndResp at hp
                        simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
                        cases hfr : stMid.sessions.find? (fun s => keyIndPartner P s {
                            sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                            opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                            senderHonest := (findHonestPrincipal P hst.base.principals hdr.ikAPk).isSome,
                            drKeyReal := drKey, drKeyRand := drKey }) with
                        | some _ =>
                          rw [hfr] at hp
                          simp only [StateT.run_set, mem_support_pure_iff] at hp
                          rw [hp]
                        | none =>
                          rw [hfr] at hp
                          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                            StateT.run_set, mem_support_bind_iff, mem_support_pure_iff] at hp
                          rcases hp with ⟨_, _, hEq⟩
                          rw [hEq]
                      have hRelNext : PrfRel S b tbl k.val bChal (used + 1)
                          { base := p.2, prfCache := cache₁' } cCache' { base := p.2, prfCache := cache₂' } :=
                        prfRel_update_base hRel' hUsed' hLen' (fun x hx => hRel.spk_inv x (hSpkEq ▸ hx))
                      cases findHonestPrincipal P hst.base.principals hdr.ikAPk <;>
                        (simp only [simulateQ_pure, StateT.run_pure, pure_bind];
                         exact hCont _ _ cCache' _ hRelNext)
                    cases findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                    | none =>
                      dsimp only
                      simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
                      rw [(SimPure.primQ P _).2 _ _ _, pure_bind]
                      dsimp only [evalPrim]
                      cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                      | none =>
                        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                        exact hCont .noneResp pst cCache hst hRelMono
                      | some ss =>
                        rw [simulateQ_bind, StateT.run_bind, (SimPure.primQ P _).2 _ _ _, pure_bind,
                          simulateQ_pure, StateT.run_pure, pure_bind]
                        dsimp only [evalPrim]
                        have hT := hTail (P.hkdfDerive96 (dhPfx ++ ss)) pst.prfCache cCache hst.prfCache hRel
                        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                          StateT.run_set, bind_assoc, pure_bind]
                        refine hT.trans (evalDistEq_bind_right_of_mem_support _ fun p _ => ?_)
                        cases findHonestPrincipal P hst.base.principals hdr.ikAPk <;>
                          (simp only [StateT.run_pure, pure_bind]; rfl)
                    | some s =>
                      dsimp only
                      let idx := pairFlatIdx S (spkFlatIdx S kB j) s
                      have hStep := evalPrfStep_rel (P := P) hSsStar hRandNe hRel idx dhPfx
                        (fun dk cache₁' cCache' =>
                          (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                              prfChalImpl P bChal ssStar)
                            (findHonestPrincipalPrim hst.base.principals hdr.ikAPk >>= fun hp =>
                             recordKeyIndRespPrim {
                               sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                               opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                               senderHonest := hp.isSome, drKeyReal := dk, drKeyRand := dk } stMid >>= fun stFinal =>
                             match hp with
                             | some _ => pure (.acceptFreshResp, ({ base := stFinal, prfCache := cache₁' } : HndlPrfState S))
                             | none => pure (.drKeyResp dk, ({ base := stFinal, prfCache := cache₁' } : HndlPrfState S)))).run cCache' >>=
                            fun r => k₁ r.1.1 r.1.2 r.2)
                        (fun dk cache₂' =>
                          ((recordKeyIndResp S P {
                              sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                              opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                              senderHonest := (findHonestPrincipal P hst.base.principals hdr.ikAPk).isSome,
                              drKeyReal := dk, drKeyRand := dk }).run stMid) >>= fun p =>
                            match findHonestPrincipal P hst.base.principals hdr.ikAPk with
                            | some _ => k₂ .acceptFreshResp { base := p.2, prfCache := cache₂' }
                            | none => k₂ (.drKeyResp dk) { base := p.2, prfCache := cache₂' })
                        (fun dk cache₁' cCache' cache₂' hRel' => hTail dk cache₁' cCache' cache₂' hRel')
                      have hLhsEq :
                          ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                              prfChalImpl P bChal ssStar)
                            (if idx.val < k.val then
                               embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>=
                                 fun (dk, cache') => pure (some (dk, cache'))
                             else if idx.val == k.val then
                               chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>=
                                 fun dk => pure (some (dk, pst.prfCache))
                             else
                               primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>=
                                 fun dk => pure (some (dk, pst.prfCache)))).run cCache >>= fun r =>
                            (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                                prfChalImpl P bChal ssStar)
                              (match r.1 with
                               | none => pure (.noneResp, pst)
                               | some (drKey, prfCache') =>
                                 findHonestPrincipalPrim hst.base.principals hdr.ikAPk >>= fun hp =>
                                 recordKeyIndRespPrim {
                                   sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                                   opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                                   senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } stMid >>= fun stFinal =>
                                 match hp with
                                 | some _ => pure (.acceptFreshResp, ({ base := stFinal, prfCache := prfCache' } : HndlPrfState S))
                                 | none => pure (.drKeyResp drKey, ({ base := stFinal, prfCache := prfCache' } : HndlPrfState S)))).run r.2 >>=
                            fun r2 => k₁ r2.1.1 r2.1.2 r2.2) =
                          ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                              prfChalImpl P bChal ssStar)
                            (if idx.val < k.val then
                               embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx))
                             else if idx.val == k.val then
                               chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk => pure (dk, pst.prfCache)
                             else
                               primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk => pure (dk, pst.prfCache))).run cCache >>= fun r =>
                            (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                                prfChalImpl P bChal ssStar)
                              (findHonestPrincipalPrim hst.base.principals hdr.ikAPk >>= fun hp =>
                               recordKeyIndRespPrim {
                                 sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                                 opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                                 senderHonest := hp.isSome, drKeyReal := r.1.1, drKeyRand := r.1.1 } stMid >>= fun stFinal =>
                               match hp with
                               | some _ => pure (.acceptFreshResp, ({ base := stFinal, prfCache := r.1.2 } : HndlPrfState S))
                               | none => pure (.drKeyResp r.1.1, ({ base := stFinal, prfCache := r.1.2 } : HndlPrfState S)))).run r.2 >>=
                            fun r2 => k₁ r2.1.1 r2.1.2 r2.2) := by
                        by_cases h1 : idx.val < k.val
                        · simp [h1, simulateQ_bind, StateT.run_bind, bind_assoc]
                        · simp only [h1, ↓reduceIte]
                          by_cases h2 : (idx.val == k.val) = true <;>
                            simp [h2, simulateQ_bind, StateT.run_bind, bind_assoc]
                      simp only [bind_assoc]
                      rw [hLhsEq]
                      refine hStep.trans ?_
                      by_cases h1 : idx.val < (if bChal then k.val else k.val + 1)
                      · dsimp only [idx] at h1 ⊢
                        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
                          monadLift_self, StateT.run_set, bind_assoc, pure_bind]
                        refine evalDistEq_bind_right_of_mem_support _ fun a _ =>
                          evalDistEq_bind_right_of_mem_support _ fun p _ => ?_
                        cases findHonestPrincipal P hst.base.principals hdr.ikAPk <;>
                          (simp only [StateT.run_pure, pure_bind]; rfl)
                      · dsimp only [idx] at h1 ⊢
                        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
                          monadLift_self, StateT.run_set, bind_assoc, pure_bind]
                        refine evalDistEq_bind_right_of_mem_support _ fun p _ => ?_
                        cases findHonestPrincipal P hst.base.principals hdr.ikAPk <;>
                          (simp only [StateT.run_pure, pure_bind]; rfl)
                · simp only [hCons, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
                  exact hCont .noneResp pst cCache hst hRelMono
      · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
        exact hCont .noneResp pst cCache hst hRelMono
    · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
      exact hCont .noneResp pst cCache hst hRelMono
  | acceptNoOPK kB j l hdr =>
    dsimp only [hkdfPrfStepPrim, hkdfPrfAcceptNoOpkStepPrim, hndlPrfHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hBase]
    cases hHdr : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == none && hdr.ikAPk.length == 32 &&
        hdr.ekAPk.length == 32))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hUsedL : hst.base.usedRecvNoOPK.contains (kB.val, j.val, l.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
        have hAdvLen : hst.base.advKeys.length ≤ b.q_total :=
          le_trans hRel.len_inv.adv_len hRel.used_le
        rw [List.take_of_length_le hRel.len_inv.prins_len, List.take_of_length_le hAdvLen,
          (koskSenderOkPrim_simPure P _ _ hdr.ikAPk).2 _ _ _, pure_bind]
        cases hKosk : koskSenderOk P hst.base.principals hst.base.advKeys hdr.ikAPk
        · simp only [Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp pst cCache hst hRelMono
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hP : hst.base.principals.find? (fun (idx, _) => idx == kB.val) with
          | none =>
            simp only [simulateQ_pure, StateT.run_pure, pure_bind]
            exact hCont .noneResp pst cCache hst hRelMono
          | some kP =>
            cases hB : hst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none =>
              simp only [simulateQ_pure, StateT.run_pure, pure_bind]
              exact hCont .noneResp pst cCache hst hRelMono
            | some bP =>
              simp only [simulateQ_bind, StateT.run_bind]
              rw [(acceptKeysPreChecksPrim_simPure P _).2 _ _ _, pure_bind]
              cases hPre : acceptKeysPreChecks P _
              · simp only [Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
                exact hCont .noneResp pst cCache hst hRelMono
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  simulateQ_bind, StateT.run_bind]
                rw [(SimPure.primQ P _).2 _ _ _, pure_bind,
                  (SimPure.primQ P _).2 _ _ _, pure_bind,
                  (SimPure.primQ P _).2 _ _ _, pure_bind]
                dsimp only [evalPrim]
                rw [findHonestCtSlotPrecomp_eq P tbl kemEncs hCt]
                let dhPfx := buildDhPrefix (P.x25519 bP.2.spkSk hdr.ikAPk)
                  (P.x25519 kP.2.secIKA0 hdr.ekAPk) (P.x25519 bP.2.spkSk hdr.ekAPk) none
                let stMid : KeyIndState S := { hst.base with
                  usedRecvNoOPK := (kB.val, j.val, l.val) :: hst.base.usedRecvNoOPK,
                  seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys
                    kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                have hTail : ∀ drKey cache₁' cCache' cache₂',
                    PrfRel S b tbl k.val bChal used
                      { pst with prfCache := cache₁' } cCache' { hst with prfCache := cache₂' } →
                    ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                        prfChalImpl P bChal ssStar)
                      (findHonestPrincipalPrim hst.base.principals hdr.ikAPk >>= fun hp =>
                       recordKeyIndRespPrim {
                         sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                         opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                         senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } stMid >>= fun stFinal =>
                       match hp with
                       | some _ => pure (.acceptFreshResp, ({ base := stFinal, prfCache := cache₁' } : HndlPrfState S))
                       | none => pure (.drKeyResp drKey, ({ base := stFinal, prfCache := cache₁' } : HndlPrfState S)))).run cCache' >>=
                      fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
                    (((recordKeyIndResp S P {
                        sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                        opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                        senderHonest := (findHonestPrincipal P hst.base.principals hdr.ikAPk).isSome,
                        drKeyReal := drKey, drKeyRand := drKey }).run stMid) >>= fun p =>
                      match findHonestPrincipal P hst.base.principals hdr.ikAPk with
                      | some _ => k₂ .acceptFreshResp { base := p.2, prfCache := cache₂' }
                      | none => k₂ (.drKeyResp drKey) { base := p.2, prfCache := cache₂' }) := by
                  intro drKey cache₁' cCache' cache₂' hRel'
                  rw [simulateQ_bind, StateT.run_bind,
                    (findHonestPrincipalPrim_simPure P _ hdr.ikAPk).2 _ _ _, pure_bind,
                    simulateQ_bind, StateT.run_bind]
                  have hSessLen : stMid.sessions.length ≤ S.N_send_tot := hRel.len_inv.sess_len
                  rw [(recordKeyIndRespPrim_simProb P _ stMid hSessLen).2 _ _ _]
                  simp only [bind_map_left, bind_assoc, pure_bind]
                  refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
                  have hLen' := stateLenInv_acceptNoOPK_tail kB j l _ _ rfl hRel.len_inv hUsedL (st' := p.2)
                    (by rw [map_eq_bind_pure_comp, mem_support_bind_iff]; exact ⟨p, hp, by simp⟩)
                  have hSpkEq : p.2.spkBundles = hst.base.spkBundles := by
                    unfold recordKeyIndResp at hp
                    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
                    cases hfr : stMid.sessions.find? (fun s => keyIndPartner P s {
                        sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                        opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                        senderHonest := (findHonestPrincipal P hst.base.principals hdr.ikAPk).isSome,
                        drKeyReal := drKey, drKeyRand := drKey }) with
                    | some _ =>
                      rw [hfr] at hp
                      simp only [StateT.run_set, mem_support_pure_iff] at hp
                      rw [hp]
                    | none =>
                      rw [hfr] at hp
                      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                        StateT.run_set, mem_support_bind_iff, mem_support_pure_iff] at hp
                      rcases hp with ⟨_, _, hEq⟩
                      rw [hEq]
                  have hRelNext : PrfRel S b tbl k.val bChal (used + 1)
                      { base := p.2, prfCache := cache₁' } cCache' { base := p.2, prfCache := cache₂' } :=
                    prfRel_update_base hRel' hUsed' hLen' (fun x hx => hRel.spk_inv x (hSpkEq ▸ hx))
                  cases findHonestPrincipal P hst.base.principals hdr.ikAPk <;>
                    (simp only [simulateQ_pure, StateT.run_pure, pure_bind];
                     exact hCont _ _ cCache' _ hRelNext)
                cases findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                | none =>
                  dsimp only
                  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
                  rw [(SimPure.primQ P _).2 _ _ _, pure_bind]
                  dsimp only [evalPrim]
                  cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                  | none =>
                    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                    exact hCont .noneResp pst cCache hst hRelMono
                  | some ss =>
                    rw [simulateQ_bind, StateT.run_bind, (SimPure.primQ P _).2 _ _ _, pure_bind,
                      simulateQ_pure, StateT.run_pure, pure_bind]
                    dsimp only [evalPrim]
                    have hT := hTail (P.hkdfDerive96 (dhPfx ++ ss)) pst.prfCache cCache hst.prfCache hRel
                    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                      StateT.run_set, bind_assoc, pure_bind]
                    refine hT.trans (evalDistEq_bind_right_of_mem_support _ fun p _ => ?_)
                    cases findHonestPrincipal P hst.base.principals hdr.ikAPk <;>
                      (simp only [StateT.run_pure, pure_bind]; rfl)
                | some s =>
                  dsimp only
                  let idx := pairFlatIdx S (spkFlatIdx S kB j) s
                  have hStep := evalPrfStep_rel (P := P) hSsStar hRandNe hRel idx dhPfx
                    (fun dk cache₁' cCache' =>
                      (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                          prfChalImpl P bChal ssStar)
                        (findHonestPrincipalPrim hst.base.principals hdr.ikAPk >>= fun hp =>
                         recordKeyIndRespPrim {
                           sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                           opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                           senderHonest := hp.isSome, drKeyReal := dk, drKeyRand := dk } stMid >>= fun stFinal =>
                         match hp with
                         | some _ => pure (.acceptFreshResp, ({ base := stFinal, prfCache := cache₁' } : HndlPrfState S))
                         | none => pure (.drKeyResp dk, ({ base := stFinal, prfCache := cache₁' } : HndlPrfState S)))).run cCache' >>=
                        fun r => k₁ r.1.1 r.1.2 r.2)
                    (fun dk cache₂' =>
                      ((recordKeyIndResp S P {
                          sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                          opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                          senderHonest := (findHonestPrincipal P hst.base.principals hdr.ikAPk).isSome,
                          drKeyReal := dk, drKeyRand := dk }).run stMid) >>= fun p =>
                        match findHonestPrincipal P hst.base.principals hdr.ikAPk with
                        | some _ => k₂ .acceptFreshResp { base := p.2, prfCache := cache₂' }
                        | none => k₂ (.drKeyResp dk) { base := p.2, prfCache := cache₂' })
                    (fun dk cache₁' cCache' cache₂' hRel' => hTail dk cache₁' cCache' cache₂' hRel')
                  have hLhsEq :
                      ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                          prfChalImpl P bChal ssStar)
                        (if idx.val < k.val then
                           embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>=
                             fun (dk, cache') => pure (some (dk, cache'))
                         else if idx.val == k.val then
                           chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>=
                             fun dk => pure (some (dk, pst.prfCache))
                         else
                           primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>=
                             fun dk => pure (some (dk, pst.prfCache)))).run cCache >>= fun r =>
                        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                            prfChalImpl P bChal ssStar)
                          (match r.1 with
                           | none => pure (.noneResp, pst)
                           | some (drKey, prfCache') =>
                             findHonestPrincipalPrim hst.base.principals hdr.ikAPk >>= fun hp =>
                             recordKeyIndRespPrim {
                               sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                               opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                               senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } stMid >>= fun stFinal =>
                             match hp with
                             | some _ => pure (.acceptFreshResp, ({ base := stFinal, prfCache := prfCache' } : HndlPrfState S))
                             | none => pure (.drKeyResp drKey, ({ base := stFinal, prfCache := prfCache' } : HndlPrfState S)))).run r.2 >>=
                        fun r2 => k₁ r2.1.1 r2.1.2 r2.2) =
                      ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                          prfChalImpl P bChal ssStar)
                        (if idx.val < k.val then
                           embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx))
                         else if idx.val == k.val then
                           chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk => pure (dk, pst.prfCache)
                         else
                           primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk => pure (dk, pst.prfCache))).run cCache >>= fun r =>
                        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                            prfChalImpl P bChal ssStar)
                          (findHonestPrincipalPrim hst.base.principals hdr.ikAPk >>= fun hp =>
                           recordKeyIndRespPrim {
                             sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                             opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                             senderHonest := hp.isSome, drKeyReal := r.1.1, drKeyRand := r.1.1 } stMid >>= fun stFinal =>
                           match hp with
                           | some _ => pure (.acceptFreshResp, ({ base := stFinal, prfCache := r.1.2 } : HndlPrfState S))
                           | none => pure (.drKeyResp r.1.1, ({ base := stFinal, prfCache := r.1.2 } : HndlPrfState S)))).run r.2 >>=
                        fun r2 => k₁ r2.1.1 r2.1.2 r2.2) := by
                    by_cases h1 : idx.val < k.val
                    · simp [h1, simulateQ_bind, StateT.run_bind, bind_assoc]
                    · simp only [h1, ↓reduceIte]
                      by_cases h2 : (idx.val == k.val) = true <;>
                        simp [h2, simulateQ_bind, StateT.run_bind, bind_assoc]
                  simp only [bind_assoc]
                  rw [hLhsEq]
                  refine hStep.trans ?_
                  by_cases h1 : idx.val < (if bChal then k.val else k.val + 1)
                  · dsimp only [idx] at h1 ⊢
                    simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
                      monadLift_self, StateT.run_set, bind_assoc, pure_bind]
                    refine evalDistEq_bind_right_of_mem_support _ fun a _ =>
                      evalDistEq_bind_right_of_mem_support _ fun p _ => ?_
                    cases findHonestPrincipal P hst.base.principals hdr.ikAPk <;>
                      (simp only [StateT.run_pure, pure_bind]; rfl)
                  · dsimp only [idx] at h1 ⊢
                    simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
                      monadLift_self, StateT.run_set, bind_assoc, pure_bind]
                    refine evalDistEq_bind_right_of_mem_support _ fun p _ => ?_
                    cases findHonestPrincipal P hst.base.principals hdr.ikAPk <;>
                      (simp only [StateT.run_pure, pure_bind]; rfl)
      · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
        exact hCont .noneResp pst cCache hst hRelMono
    · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
      exact hCont .noneResp pst cCache hst hRelMono
  | initPrin u =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl (.initPrin u) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.initPrin u) hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl (.initPrin u) hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl (.initPrin u) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  | corruptIK u =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl (.corruptIK u) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.corruptIK u) hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl (.corruptIK u) hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl (.corruptIK u) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  | genSPK u j =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl (.genSPK u j) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.genSPK u j) hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl (.genSPK u j) hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl (.genSPK u j) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  | genOPK u j o =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl (.genOPK u j o) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.genOPK u j o) hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl (.genOPK u j o) hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl (.genOPK u j o) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  | testSession sid =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl (.testSession sid) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.testSession sid) hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl (.testSession sid) hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl (.testSession sid) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  | roQuery sec =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl (.roQuery sec) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.roQuery sec) hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl (.roQuery sec) hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl (.roQuery sec) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  | revealDhSecrets =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl .revealDhSecrets hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys .revealDhSecrets hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl .revealDhSecrets hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl .revealDhSecrets hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  | revealSessionKey sid =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl (.revealSessionKey sid) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.revealSessionKey sid) hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl (.revealSessionKey sid) hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl (.revealSessionKey sid) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  | registerKey sk =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl (.registerKey sk) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.registerKey sk) hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl (.registerKey sk) hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl (.registerKey sk) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  | revealSpkSk u j =>
    have hSim := commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) P tbl (.revealSpkSk u j) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl, liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hBase]
    rw [hSim.2 _ _ cCache, bind_assoc]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    have hLen' : StateLenInv S (used + 1) p.2 := by
      have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.revealSpkSk u j) hst.base)) := by
        rw [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P tbl (.revealSpkSk u j) hst.base
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)).1 dummyUnitImpl]
        exact hp
      exact stateLenInv_commonStep hRel.len_inv
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp'
    have hSpk' := commonStep_preserves_spkInv P tbl (.revealSpkSk u j) hst.base
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hRel.spk_inv hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')

/-! ## 5. Full Hop 3 theorem (`hop3_hkdfPrf_bound`) -/

private theorem evalDistEq_bind_bind_swap {α β γ : Type}
    (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ) :
    (mx >>= fun a => my >>= fun b => f a b) =ᵈ (my >>= fun b => mx >>= fun a => f a b) := by
  let : MeasurableSpace γ := ⊤
  let : DiscreteMeasurableSpace γ := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap mx my f)

private theorem hasBadPrecompTable_eq_badHndlTable {S : Setup} (P : Primitives)
    (tbl : HndlTables S)
    (ekPks : Fin S.N_send_tot → Bytes) (hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s))
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hCt : ∀ b s, (kemEncs (pairFlatIdx S b s)).map Prod.snd = kemCtAt P tbl b s) :
    hasBadPrecompTable S tbl.kemKeys ekPks kemEncs = badHndlTable P tbl := by
  unfold hasBadPrecompTable badHndlTable hasPkCollision hasEkCollision hasCtCollision
  simp_rw [hEk, hCt]
  rfl

private theorem evalDistEq_hndlHkdfPrfRedBody_eq_hybrid {S : Setup} (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) (bChal : Bool) :
    (sampleBytes32 >>= fun ssStar =>
      Prod.fst <$>
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
          prfChalImpl P bChal ssStar) (hndlHkdfPrfRedBody S b A.1 k)).run []) =ᵈ
    hndlPrfHybridExp S P (if bChal then k.val else k.val + 1) A.1 := by
  unfold hndlHkdfPrfRedBody hndlPrfHybridExp sampleHndlTables
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  -- Evaluate the precomputations inside `simulateQ` and align with `sampleHndlTables`.
  have hPre :
      (sampleBytes32 >>= fun ssStar =>
       Prod.fst <$>
         ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
           prfChalImpl P bChal ssStar)
             (mapFinPrim (C := hkdfPrfSpec) S.N_spk_tot (fun _ => sampleKemKeyGenPrim))).run [] >>= fun r1 =>
          (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
           prfChalImpl P bChal ssStar)
             (embedUnifTo (sampleFinVec S.N_send_tot sampleScalar32))).run r1.2 >>= fun r2 =>
          (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
           prfChalImpl P bChal ssStar)
             (mapFinPrim (C := hkdfPrfSpec) S.N_send_tot (fun s => primChalQ (.x25519Base (r2.1 s))))).run r2.2 >>= fun r3 =>
          (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
           prfChalImpl P bChal ssStar)
             (embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32))).run r3.2 >>= fun r4 =>
          (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
           prfChalImpl P bChal ssStar)
             (mapFinPrim (C := hkdfPrfSpec) (S.N_spk_tot * S.N_send_tot) fun idx =>
               let p := pairUnflat S idx
               primChalQ (.kemEncaps (r1.1 p.1).1 (r4.1 idx)))).run r4.2 >>= fun r5 =>
          (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
           prfChalImpl P bChal ssStar)
             (embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32))).run r5.2 >>= fun r6 =>
          (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
           prfChalImpl P bChal ssStar)
             (if hasBadPrecompTable S r1.1 r3.1 r5.1 then embedUnifTo ($ᵗ Bool)
              else do
                let secb ← embedUnifTo ($ᵗ Bool)
                let (b', finalPst) ←
                  runWithFuel (hkdfPrfStepPrim S b r1.1 r2.1 r3.1 r5.1 r6.1 k.val)
                    A.1.run (HndlPrfState.empty S secb) b.q_total
                let clean ← allTestedCleanHndlPrim finalPst.base
                if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))).run r6.2)) =ᵈ
      (sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
       sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
       sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
       sampleBytes32 >>= fun ssStar =>
       sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
       let tbl : HndlTables S := {
         kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins,
         randSs := Function.update randSsBase k ssStar }
       hndlPrfHybridExpAt S P (if bChal then k.val else k.val + 1) A.1 tbl) := by
    have hSim1 : ∀ ssStar,
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
          prfChalImpl P bChal ssStar)
            (mapFinPrim (C := hkdfPrfSpec) S.N_spk_tot (fun _ => sampleKemKeyGenPrim))).run [] =
        (sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun v => pure (v, [])) :=
      fun ssStar => (mapFinPrim_simProb_const P S.N_spk_tot sampleKemKeyGenPrim
        (sampleKemKeyGen P) (sampleKemKeyGenPrim_simProb P)).2 _ _ []
    have hSim3 : ∀ ssStar (ekSks : Fin S.N_send_tot → Bytes),
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
          prfChalImpl P bChal ssStar)
            (mapFinPrim (C := hkdfPrfSpec) S.N_send_tot (fun s => primChalQ (.x25519Base (ekSks s))))).run [] =
        pure (fun s => P.x25519Base (ekSks s), []) :=
      fun ssStar ekSks => (mapFinPrim_simPure P S.N_send_tot _ (fun s => P.x25519Base (ekSks s))
        (fun s => SimPure.primQ P (.x25519Base (ekSks s)))).2 _ _ []
    have hSim5 : ∀ ssStar (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
        (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes),
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
          prfChalImpl P bChal ssStar)
            (mapFinPrim (C := hkdfPrfSpec) (S.N_spk_tot * S.N_send_tot) fun idx =>
              let p := pairUnflat S idx
              primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx)))).run [] =
        pure (fun idx => let p := pairUnflat S idx; P.kemEncaps (kemKeys p.1).1 (kemCoins idx), []) :=
      fun ssStar kemKeys kemCoins =>
        (mapFinPrim_simPure P (S.N_spk_tot * S.N_send_tot) _ _
          (fun idx => SimPure.primQ P (.kemEncaps (kemKeys (pairUnflat S idx).1).1 (kemCoins idx)))).2 _ _ []
    have hStepAll :
        (sampleBytes32 >>= fun ssStar =>
         sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
         sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
         sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
         sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
         let ekPks : Fin S.N_send_tot → Bytes := fun s => P.x25519Base (ekSks s)
         let kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes) := fun idx =>
           let p := pairUnflat S idx; P.kemEncaps (kemKeys p.1).1 (kemCoins idx)
         Prod.fst <$>
           (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
               (if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
                else do
                  let secb ← embedUnifTo ($ᵗ Bool)
                  let (b', finalPst) ←
                    runWithFuel (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
                      A.1.run (HndlPrfState.empty S secb) b.q_total
                  let clean ← allTestedCleanHndlPrim finalPst.base
                  if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))).run []) =ᵈ
        (sampleBytes32 >>= fun ssStar =>
         sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
         sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
         sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
         sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
         let tbl : HndlTables S := {
           kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins,
           randSs := Function.update randSsBase k ssStar }
         hndlPrfHybridExpAt S P (if bChal then k.val else k.val + 1) A.1 tbl) := by
      refine evalDistEq_bind_right_of_mem_support _ fun ssStar _ =>
        evalDistEq_bind_right_of_mem_support _ fun kemKeys _ =>
        evalDistEq_bind_right_of_mem_support _ fun ekSks _ =>
        evalDistEq_bind_right_of_mem_support _ fun kemCoins _ =>
        evalDistEq_bind_right_of_mem_support _ fun randSsBase _ => ?_
      let tbl : HndlTables S := {
        kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins,
        randSs := Function.update randSsBase k ssStar }
      let ekPks : Fin S.N_send_tot → Bytes := fun s => P.x25519Base (ekSks s)
      let kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes) := fun idx =>
        let p := pairUnflat S idx; P.kemEncaps (kemKeys p.1).1 (kemCoins idx)
      have hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s) := fun _ => rfl
      have hEnc : ∀ idx, kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2 :=
        fun idx => by unfold kemEncAt; dsimp only [kemEncs, tbl]; rw [pairFlatIdx_pairUnflat]
      have hCt : ∀ bIdx sSlot, (kemEncs (pairFlatIdx S bIdx sSlot)).map Prod.snd = kemCtAt P tbl bIdx sSlot :=
        fun bIdx sSlot => by rw [hEnc, pairUnflat_pairFlatIdx]; rfl
      have hBadEq : hasBadPrecompTable S kemKeys ekPks kemEncs = badHndlTable P tbl :=
        hasBadPrecompTable_eq_badHndlTable P tbl ekPks hEk kemEncs hCt
      unfold hndlPrfHybridExpAt
      dsimp only
      rw [hBadEq]
      cases badHndlTable P tbl
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
          simulateQ_embedUnifTo_stateT, map_bind, bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun secb _ => ?_
        have hRel0 : PrfRel S b tbl k.val bChal 0 (HndlPrfState.empty S secb) []
            (HndlPrfState.empty S secb) :=
          { used_le  := Nat.zero_le _
            base_eq  := rfl
            len_inv  := stateLenInv_empty S secb 0
            spk_inv  := fun _ h => absurd h (List.not_mem_nil)
            lt_cache := fun _ h => absurd h (List.not_mem_nil)
            lt_find  := fun _ _ _ => rfl
            eq_find  := fun _ _ => rfl }
        have hSsStar : tbl.randSs k = ssStar := by dsimp only [tbl]; exact Function.update_self k ssStar randSsBase
        have hRandNe : ∀ idx, idx ≠ k → randSsBase idx = tbl.randSs idx := fun idx hne => by
          dsimp only [tbl]; exact (Function.update_of_ne hne ssStar randSsBase).symm
        let f₁ : Bool → HndlPrfState S → List (Bytes × DRKey) → ProbComp Bool :=
          fun b' finalPst cCache =>
            Prod.fst <$>
              ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
                  prfChalImpl P bChal ssStar)
                (allTestedCleanHndlPrim finalPst.base >>= fun clean =>
                  if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))).run cCache)
        let f₂ : Bool → HndlPrfState S → ProbComp Bool :=
          fun b' finalHst =>
            if !allTestedCleanHndl P finalHst.base then $ᵗ Bool else pure (b' == secb)
        have hRun := evalDistEq_simulateQ_runWithFuel_stateT_rel P
          (prfChalImpl P bChal ssStar)
          (hkdfPrfStepPrim S b tbl.kemKeys tbl.ekSks ekPks kemEncs randSsBase k.val)
          (hndlPrfHybridImpl S P (if bChal then k.val else k.val + 1) tbl)
          (PrfRel S b tbl k.val bChal) b.q_total
          (fun used q s₁ t s₂ hUsed' hRel k₁ k₂ hCont =>
            hkdfPrfStepPrim_rel P b tbl k bChal ssStar hSsStar ekPks hEk kemEncs hEnc
              randSsBase hRandNe used hUsed' q s₁ s₂ t hRel k₁ k₂ hCont)
          A.1.run 0 b.q_total (by omega) A.2.2.2.2.1
          (HndlPrfState.empty S secb) [] (HndlPrfState.empty S secb) hRel0 f₁ f₂
          (fun b' s₁' t' s₂' u' _ _ hRel' => by
            dsimp only [f₁, f₂]
            rw [simulateQ_bind, StateT.run_bind, hRel'.base_eq,
              (allTestedCleanHndlPrim_simPure P s₂'.base hRel'.len_inv.sess_len hRel'.len_inv.resp_len).2 _ _ t',
              pure_bind]
            cases allTestedCleanHndl P s₂'.base
            · simp [simulateQ_embedUnifTo_stateT, map_eq_bind_pure_comp]
            · simp [simulateQ_pure, StateT.run_pure])
        simpa only [f₁, f₂, simulateQ_bind, StateT.run_bind, map_bind, bind_assoc] using hRun
      · simp [simulateQ_embedUnifTo_stateT, map_eq_bind_pure_comp]
    have hLhsClean :
        (sampleBytes32 >>= fun ssStar =>
         Prod.fst <$>
           ((simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
               (mapFinPrim (C := hkdfPrfSpec) S.N_spk_tot (fun _ => sampleKemKeyGenPrim))).run [] >>= fun r1 =>
            (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
               (embedUnifTo (sampleFinVec S.N_send_tot sampleScalar32))).run r1.2 >>= fun r2 =>
            (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
               (mapFinPrim (C := hkdfPrfSpec) S.N_send_tot (fun s => primChalQ (.x25519Base (r2.1 s))))).run r2.2 >>= fun r3 =>
            (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
               (embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32))).run r3.2 >>= fun r4 =>
            (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
               (mapFinPrim (C := hkdfPrfSpec) (S.N_spk_tot * S.N_send_tot) fun idx =>
                 let p := pairUnflat S idx
                 primChalQ (.kemEncaps (r1.1 p.1).1 (r4.1 idx)))).run r4.2 >>= fun r5 =>
            (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
               (embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32))).run r5.2 >>= fun r6 =>
            (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
               (if hasBadPrecompTable S r1.1 r3.1 r5.1 then embedUnifTo ($ᵗ Bool)
                else do
                  let secb ← embedUnifTo ($ᵗ Bool)
                  let (b', finalPst) ←
                    runWithFuel (hkdfPrfStepPrim S b r1.1 r2.1 r3.1 r5.1 r6.1 k.val)
                      A.1.run (HndlPrfState.empty S secb) b.q_total
                  let clean ← allTestedCleanHndlPrim finalPst.base
                  if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))).run r6.2)) =
        (sampleBytes32 >>= fun ssStar =>
         sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
         sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
         sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
         sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
         let ekPks : Fin S.N_send_tot → Bytes := fun s => P.x25519Base (ekSks s)
         let kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes) := fun idx =>
           let p := pairUnflat S idx; P.kemEncaps (kemKeys p.1).1 (kemCoins idx)
         Prod.fst <$>
           (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
               (if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
                else do
                  let secb ← embedUnifTo ($ᵗ Bool)
                  let (b', finalPst) ←
                    runWithFuel (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
                      A.1.run (HndlPrfState.empty S secb) b.q_total
                  let clean ← allTestedCleanHndlPrim finalPst.base
                  if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))).run []) := by
      refine bind_congr fun ssStar => ?_
      rw [hSim1 ssStar]
      simp only [map_bind, bind_assoc, pure_bind, simulateQ_embedUnifTo_stateT]
      refine bind_congr fun kemKeys => ?_
      refine bind_congr fun ekSks => ?_
      rw [hSim3 ssStar ekSks]
      simp only [pure_bind]
      refine bind_congr fun kemCoins => ?_
      rw [hSim5 ssStar kemKeys kemCoins]
      simp only [pure_bind]
    rw [hLhsClean]
    refine hStepAll.trans ?_
    -- Commute `sampleBytes32` down past `kemKeys`, `ekSks`, `kemCoins`.
    refine (evalDistEq_bind_bind_swap sampleBytes32 _ _).trans ?_
    refine evalDistEq_bind_right_of_mem_support _ fun kemKeys _ => ?_
    refine (evalDistEq_bind_bind_swap sampleBytes32 _ _).trans ?_
    refine evalDistEq_bind_right_of_mem_support _ fun ekSks _ => ?_
    exact evalDistEq_bind_bind_swap sampleBytes32 _ _
  refine hPre.trans ?_
  refine evalDistEq_bind_right_of_mem_support _ fun kemKeys _ =>
    evalDistEq_bind_right_of_mem_support _ fun ekSks _ =>
    evalDistEq_bind_right_of_mem_support _ fun kemCoins _ => ?_
  -- Collapse `(ssStar, randSsBase) ↦ Function.update randSsBase k ssStar` back into `sampleFinVec`.
  have hSplit := (evalDist_sampleFinVec_split_at (n := S.N_spk_tot * S.N_send_tot) sampleBytes32 k).symm
  have hBind := hSplit.bind_left (fun randSs =>
    hndlPrfHybridExpAt S P (if bChal then k.val else k.val + 1) A.1
      { kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins, randSs := randSs })
  simpa only [bind_assoc, pure_bind] using hBind

/-- Hop 2 → Hop 3 concrete bound: replacing `P.hkdfDerive96 (dhPrefix ++ randSs idx)` on every
honest PQSPK pair slot `idx : Fin (S.N_spk_tot * S.N_send_tot)` by an independent lazy random
function `evalPrfCache` incurs at most `(S.N_spk_tot * S.N_send_tot) * HkdfPrf P (hndlHkdfPrfRed S b A)`. -/
theorem hop3_hkdfPrf_bound (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[hndlPrfHybridExp S P 0 A.1].boolDist
      𝒟[hndlPrfHybridExp S P (S.N_spk_tot * S.N_send_tot) A.1] ≤
      ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * HkdfPrf P (hndlHkdfPrfRed S b A) := by
  by_cases hM : S.N_spk_tot * S.N_send_tot = 0
  · rw [hM]; simp
  · have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
    let M := S.N_spk_tot * S.N_send_tot
    let R : Bool → Fin M → ProbComp Bool := fun bChal k =>
      sampleBytes32 >>= fun ssStar =>
      Prod.fst <$>
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
          prfChalImpl P bChal ssStar) (hndlHkdfPrfRedBody S b A.1 k)).run []
    have hExpEq : hkdfPrfExp P (hndlHkdfPrfRed S b A) =ᵈ
        (do
          let bChal ← ($ᵗ Bool : ProbComp Bool)
          let z ← if bChal then (sampleFin (S.N_spk_tot * S.N_send_tot) >>= R true)
                  else (sampleFin (S.N_spk_tot * S.N_send_tot) >>= R false)
          pure (z == bChal)) := by
      unfold hkdfPrfExp hndlHkdfPrfRed
      simp only [hM, ↓reduceDIte]
      refine evalDistEq_bind_right_of_mem_support _ fun bChal _ => ?_
      have hBranch :
          (sampleBytes32 >>= fun ssStar =>
           (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
             (embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
               hndlHkdfPrfRedBody S b A.1 k)).run [] >>= fun p =>
           pure (p.1 == bChal)) =ᵈ
          ((sampleFin (S.N_spk_tot * S.N_send_tot) >>= R bChal) >>= fun z => pure (z == bChal)) := by
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_embedUnifTo_stateT, bind_assoc,
          pure_bind]
        refine (evalDistEq_bind_bind_swap sampleBytes32 (sampleFin (S.N_spk_tot * S.N_send_tot)) _).trans ?_
        refine evalDistEq_bind_right_of_mem_support _ fun k _ => ?_
        dsimp only [R]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        rfl
      cases bChal
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢
        exact hBranch
      · simp only [↓reduceIte] at hBranch ⊢
        exact hBranch
    have hPrfEq : HkdfPrf P (hndlHkdfPrfRed S b A) =
        𝒟[sampleFin M >>= R true].boolDist 𝒟[sampleFin M >>= R false] := by
      unfold HkdfPrf
      rw [hExpEq.evalDist_eq]
      exact boolBias_bind_uniformBool_beq_eq_boolDist (sampleFin M >>= R true) (sampleFin M >>= R false)
    have hTrue : ∀ k : Fin M, 𝒟[R true k] = 𝒟[hndlPrfHybridExp S P k.val A.1] := fun k => by
      simpa only [↓reduceIte] using (evalDistEq_hndlHkdfPrfRedBody_eq_hybrid P b A k true).evalDist_eq
    have hFalse : ∀ k : Fin M, 𝒟[R false k] = 𝒟[hndlPrfHybridExp S P (k.val + 1) A.1] := fun k => by
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        (evalDistEq_hndlHkdfPrfRedBody_eq_hybrid P b A k false).evalDist_eq
    have hTele := boolDist_uniformAvg_telescope M
      (fun j => hndlPrfHybridExp S P j A.1) (R true) (R false) 0
      (fun k => by rw [hTrue k]; simp)
      (fun k => by rw [hFalse k])
    simpa only [hPrfEq, add_zero] using hTele

end Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf
