/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker -- proof-setup: allow-public-import PrefixSessMPrimRAMWithin, CompiledHaltedPrefixForNative, PrefixSessMPrimLinker, PrefLink2ExecSound appear in public definitions and theorems
public import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight -- proof-setup: allow-public-import PrefRelocLinearOK appears in CompiledHaltedPrefixWordsForNativeLinear and PrefLink2ExecSoundWordsLinear
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.MapsCongr

/-!
# Companion `(T_exec, c_exec, W_mp)` Slack & `RAMPhaseMPrimWordsAt` Linker (`PrefixSessExecSlack`, SC6)

Untrusted, proofs only (`Computational/Proofs/`, zero `Form1/Cli/` imports, `std3` axioms only).
Provides the slack- and word-retaining companion infrastructure to `PrefixSessExec`
for `#67 COMP-SESS-1` (`SessLeafMPrimBoundB` / `BankedPrefixLink.PrefixSessMPrimRAMWithinSlack`).
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec
  OracleRangeCodec RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt
  TwoStageRAMTransducer ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase
  instBitCodecAddOracleSigma instBitCodecBitVec instBitCodecBool instBitCodecIdentityKey
  instBitCodecProd instBitCodecPublicKey instBitCodecSum instBitCodecUnit instBitCodecVector
  linkOverhead natFieldBits packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLinkFactor
  ramLoad ramProgramBits ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin
  restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime ramTime)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup
  primImpl)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.ReductionDsl (Mid)
open _root_.SessionPrim (sessPrimImpl)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (BHDRCtlQuery Bytes SessAdv bhClassifyTarget bhE2ECostBudget
  bhE2ECostBudgetMin
  bhE2ECostBudgetByKindN bhIdKeyOf bhKindCounts bhQueryKind configRefuseEarlyBobCorr
  paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG lawful_sessG_domain
  modelRAMTime modelRAMTimeByKind modelWireMin prefixStage1 prefixStage2 prefixWire sessionWireMin)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessGA SessionGroupAndKemOK
  modelAddrBudget modelAdvKMPrimCap modelAdviceBudget modelStepCostMin modelTimeKi mprimAnsBudget
  sessionGameAnsBound sessionIOBound sessionTimeH simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PrefRelocLinearOK)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_prod)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt encode_bitvec_len
  mprim_shortAnsAt shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  BhMPrimOrGameRAMWithin RAMComputesWithinCanonWordsWhere RAMPhaseMPrimWordsAt
  bhAnsBudgetBit0 bhAnsBudgetBit0_le_sessionGameAnsBound bhAnsBudgetTight bhAnsBudgetTight_le_bit0
  deqOnAnsPred eqOnAnsPred modelRAMWidthOK_comp_nIO_of_addrBudget ramMPrimWordsAt restrictAnsPred
  specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  isQueryBoundP_eval2_reSampR2_iff support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (CompiledHaltedPrefixForNative
  MPrimSessHonest PrefixSessMPrimLinker PrefixSessMPrimRAMWithin RAMPhaseHaltsStepAtTimed
  RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred RAMStage1LoopHaltsOrAbortByKind
  RAMStage2PostLoopHaltsOrAbortByKind SessHonestAns deq_bind_of_joint modelSessChalPreds
  ramRunHaltsStepAtTimed)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhAnsBudgetTight_le_sessionGameAnsBound
  bhDfltWF bhDfltWF_short_and_wf sessNoneDflt sessNoneDflt_honest)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHalted_deq_of_honestBound prefixStage_runTrack_deq_of_deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded RAMPhaseHaltsAt
  isGameKind isQueryBoundP_add_of_or isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_identityKey)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_nil unpackWords_getElem
  unpackWords_length writeWords_cons writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget
  isQueryBoundP_evalRAMPhase_of_cfgBudget isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)

/-! ## §1. Timed-Words Halting, `PrefixSessMPrimRAMWithinSlack`, & 2-Stage `PrefixChainWithin` -/

public section Section1_Interfaces

/-- Step-inductive halting certificate extending `ramRunHaltsStepAtTimed` with cumulative
`false :: _` (`MPrimGA`) `.query` I/O words `wAcc` (`c'.time - c.time - 1`), so Stage 1 + Stage 2
share a single `12 * W_mp` word budget (`w₁ + W₂ ≤ W_mp`) alongside `t₁ + T₂ ≤ T_exec` and
`q₁ + c₂ ≤ c_exec` (matching `BankedPrefixLink.ramRunHaltsTimedWords` 1:1). -/
@[expose] def ramRunHaltsTimedWords {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop) : ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _ => False
  | fuel + 1, wAcc, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' =>
            let dw :=
              match p[c.pc]? with
              | some (.query ptr len _ _) =>
                  if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? =
                      some false then c'.time - c.time - 1 else 0
              | _ => 0
            ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel (wAcc + dw) c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩ c'.time c'.queries wAcc

/-- Phase-level counterpart of `ramRunHaltsTimedWords` starting at `wAcc = 0`
(matching `BankedPrefixLink.RAMPhaseHaltsTimedWords` 1:1). -/
@[expose] def RAMPhaseHaltsTimedWords {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ)
    (ansBudget : spec.Domain → ℕ) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHaltsTimedWords spec w p T Q S ansBudget memOK post T 0 c₀

theorem ramRunHaltsTimedWords_to_timed {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {maxTime Q S : ℕ}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop}
    {post₀ : List Bool → RAMSnapshot r → ℕ → ℕ → Prop}
    (hImp : ∀ out snap t₁ q₁ w₁, post out snap t₁ q₁ w₁ → post₀ out snap t₁ q₁) :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel wAcc c →
      ramRunHaltsStepAtTimed spec w p maxTime Q S ansBudget memOK post₀ fuel c
  | 0, _, _, hf => False.elim hf
  | _ + 1, _, _, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsTimedWords_to_timed spec hImp h
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hImp out ⟨c'.data, c'.touched⟩ c'.time c'.queries _ h.2.2.2.2⟩⟩

/-- Parametric slack-and-words 2-stage native prefix predicate (`PrefixSessMPrimRAMWithinWordsAt`). -/
@[expose] def PrefixSessMPrimRAMWithinWordsAt {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (k_c k_const ℓ : ℕ)
    (MP : ModelPrimBundle ℓ Pt)
    (w n_sess nAns T_ki D_B q_sm c_pref : ℕ) {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ) : Prop :=
  (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) q_sm) ∧
  (∀ o ∈ support oa_ram, AllGameQueriesFit n_sess (A_sm_ram o)) ∧
  ∃ (r T_exec c_exec W_mp : ℕ) (p₁ p₂ : RAMProgram r) (encSt : St → RAMSnapshot r) (Sp : ℕ),
    ramProgramBits p₁ + ramProgramBits p₂ + 769 ≤ D_B ∧
    T_exec + k_c * c_exec + 12 * W_mp + k_const ≤ T_ki ∧
    c_exec ≤ c_pref ∧
    RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r) [] ∧
    RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ,
          t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
          RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
            snap₁ [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
      (RAMSnapshot.empty r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false)
      p₁ T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r) [] ∧
    (∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref) ∧
    (∃ (ctx₀ : PrefixCtx)
        (g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × St))
        (g₂ : PrefixCtx × St → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool),
      IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0 ∧
      (∀ o ∈ support g₁, IsQueryBoundP (g₂ o) (fun q => q matches .inr (.inr _)) q_sm) ∧
      IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inl _)) c_pref ∧
      eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        ((fun p : List Bool × RAMSnapshot r => (decodeOrDefault ctx₀ p.1, p.2)) <$>
          evalRAMPhase w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r) [])
        (Prod.map id encSt <$> g₁) ∧
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) =ᵈ oa_ram ∧
      (∀ o ∈ support g₁,
        eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          (Prod.fst <$> evalRAMPhase w RAMMacros.none p₂ T_exec (encSt o.2) [] >>=
            fun out => pure (decodeOrDefault false out))
          (g₂ o)) ∧
      (∀ o ∈ support oa_ram,
        eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
          (A_sm_ram o) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o))))

/-- **Slack-aware 2-stage native prefix predicate (`PrefixSessMPrimRAMWithinSlack`).** -/
abbrev PrefixSessMPrimRAMWithinSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (w n_sess nAns T_ki D_B q_sm c_pref : ℕ) {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ) : Prop :=
  PrefixSessMPrimRAMWithinWordsAt 600 20000 ℓ MP w n_sess nAns T_ki D_B q_sm c_pref oa_ram A_sm_ram

/-- Stage-2 post-resume `MPrimGA` word chain certificate for `R : TwoStageRAMTransducer`. -/
@[expose] def PrefixStage2PostWordsWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns : ℕ) (x₂ : Bool) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ b_out : Bool, ∃ wF : ℕ, wF ≤ W_rem ∧
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wF ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂)
  | fuel + 1, c0, c1, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      (∀ b_out : Bool, ∃ wF : ℕ, wF ≤ W_rem ∧
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wF ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂)) ∧
      (∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tO := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
        ∃ wO : ℕ, wO ≤ W_rem ∧
          RAMPhaseMPrimWordsAt W_chal w R.handlePostP tO wO ansChal snap (BitCodec.encode gq) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tO snap
                (BitCodec.encode gq)),
            p.1 ≠ [] →
              PrefixStage2PostWordsWithin (Pt := Pt) S ℓ w nIO nAns x₂ R fuel c0' c1'
                (W_rem - wO) p.2)

/-- Stage-2 `R.resumeP` + `PrefixStage2PostWordsWithin` certificate from a paused Stage-1 snapshot. -/
@[expose] def PrefixStage2PausedWordsWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₂ c0 c1 W_rem : ℕ)
    (R : TwoStageRAMTransducer) (snap : RAMSnapshot R.r) : Prop :=
  let W_chal := MPrimGA ℓ Pt + SessGA ℓ
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  ∀ x₂ : Bool, ∃ wRes : ℕ, wRes ≤ W_rem ∧
    RAMPhaseMPrimWordsAt W_chal w R.resumeP R.tRes wRes ansChal snap (BitCodec.encode x₂) ∧
    ∀ p₁ ∈ supportAnsAt (spec := W_chal) ansChal
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP R.tRes snap (BitCodec.encode x₂)),
      p₁.1 ≠ [] →
        PrefixStage2PostWordsWithin (Pt := Pt) S ℓ w nIO nAns x₂ R qFuel₂ c0 c1 (W_rem - wRes) p₁.2

/-- Coupled Stage-1 + Stage-2 `MPrimGA` word loop certificate for `R : TwoStageRAMTransducer`. -/
@[expose] def PrefixStage1LoopWordsWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₂ : ℕ) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ b_out : Bool, ∃ wCD : ℕ, wCD ≤ W_rem ∧
        RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD wCD ansChal snap (BitCodec.encode b_out) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap (BitCodec.encode b_out)),
          ∀ x₂ : Bool, ∃ wF : ℕ, wF ≤ W_rem - wCD ∧
            RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wF ansChal
              p.2 (BitCodec.encode b_out ++ BitCodec.encode x₂)
  | fuel + 1, c0, c1, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      (∀ b_out : Bool, ∃ wCD : ℕ, wCD ≤ W_rem ∧
        RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD wCD ansChal snap (BitCodec.encode b_out) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap (BitCodec.encode b_out)),
          ∀ x₂ : Bool, ∃ wF : ℕ, wF ≤ W_rem - wCD ∧
            RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wF ansChal
              p.2 (BitCodec.encode b_out ++ BitCodec.encode x₂)) ∧
      (∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
        ∃ wPre : ℕ, wPre ≤ W_rem ∧
          RAMPhaseMPrimWordsAt W_chal w R.handlePreP tPre wPre ansChal snap (BitCodec.encode gq) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
                (BitCodec.encode gq)),
            match p.1 with
            | true :: _ =>
                PrefixStage2PausedWordsWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ c0' c1'
                  (W_rem - wPre) R p.2
            | false :: _ =>
                PrefixStage1LoopWordsWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ R fuel c0' c1'
                  (W_rem - wPre) p.2
            | [] => True)

/-- **Full 2-stage `init + handlePre + chDone / resume + handlePost + finish` `MPrimGA`
word chain certificate (`PrefixChainWithin`).** -/
@[expose] def PrefixChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₁ qFuel₂ cnt0 cnt1 W_R : ℕ)
    (R : TwoStageRAMTransducer) : Prop :=
  let W_chal := MPrimGA ℓ Pt + SessGA ℓ
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  ∃ wI : ℕ, wI ≤ W_R ∧
    RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit wI ansChal
      (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
    ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (BitCodec.encode ())),
      PrefixStage1LoopWordsWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ R qFuel₁ cnt0 cnt1
        (W_R - wI) p.2

/-- **One-call per-phase invariant constructor for `PrefixChainWithin`.** -/
theorem PrefixChainWithin.of_perPhase {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot cnt0 cnt1 W_R : ℕ}
    {R : TwoStageRAMTransducer}
    (Inv1 : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : Bool → RAMSnapshot R.r → Prop)
    (InvPaused : ℕ → ℕ → RAMSnapshot R.r → Prop)
    (Inv2 : Bool → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (wInit wCD wRes wFin : ℕ) (wPreK wPostK : Fin 2 → ℕ)
    (hInit :
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit wInit ansChal
        (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
      ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (BitCodec.encode ())),
        Inv1 qTot cnt0 cnt1 p.2)
    (hCD : ∀ {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv1 m c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ b_out : Bool,
        RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD wCD ansChal snap (BitCodec.encode b_out) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap
              (BitCodec.encode b_out)),
          InvDone b_out p.2)
    (hFinDone : ∀ {b_out : Bool} {snap : RAMSnapshot R.r}, InvDone b_out snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ x₂ : Bool,
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wFin ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂))
    (hPre : ∀ {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv1 (m + 1) c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
        RAMPhaseMPrimWordsAt W_chal w R.handlePreP tPre (wPreK ki) ansChal
          snap (BitCodec.encode gq) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
              (BitCodec.encode gq)),
          match p.1 with
          | true :: _ => InvPaused c0' c1' p.2
          | false :: _ => Inv1 m c0' c1' p.2
          | [] => True)
    (hRes : ∀ {c0 c1 : ℕ} {snap : RAMSnapshot R.r}, InvPaused c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ x₂ : Bool,
        RAMPhaseMPrimWordsAt W_chal w R.resumeP R.tRes wRes ansChal snap (BitCodec.encode x₂) ∧
        ∀ p₁ ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP R.tRes snap
              (BitCodec.encode x₂)),
          p₁.1 ≠ [] → Inv2 x₂ qTot c0 c1 p₁.2)
    (hPost : ∀ {x₂ : Bool} {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv2 x₂ (m + 1) c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tO := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
        RAMPhaseMPrimWordsAt W_chal w R.handlePostP tO (wPostK ki) ansChal
          snap (BitCodec.encode gq) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tO snap
              (BitCodec.encode gq)),
          p.1 ≠ [] → Inv2 x₂ m c0' c1' p.2)
    (hFinPost : ∀ {x₂ : Bool} {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv2 x₂ m c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ b_out : Bool,
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wFin ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂))
    (hW :
      wInit + qTot * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) +
          wFin ≤ W_R ∨
      wInit + cnt0 * max (wPreK 0) (wPostK 0) + cnt1 * max (wPreK 1) (wPostK 1) +
          max wCD wRes + wFin ≤ W_R) :
    PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot cnt0 cnt1 W_R R := by
  have subMul : ∀ {c a : ℕ}, 1 ≤ c → c * a = (c - 1) * a + a := fun {c a} hc => by
    have : (c - 1 + 1) * a = (c - 1) * a + a := by rw [Nat.add_mul, Nat.one_mul]
    rwa [Nat.sub_add_cancel hc] at this
  have hStage2 : ∀ (x₂ : Bool) (m c0 c1 W_rem : ℕ) (snap : RAMSnapshot R.r),
      Inv2 x₂ m c0 c1 snap →
      (m * max (wPostK 0) (wPostK 1) + wFin ≤ W_rem ∨
        c0 * wPostK 0 + c1 * wPostK 1 + wFin ≤ W_rem) →
      PrefixStage2PostWordsWithin (Pt := Pt) S ℓ w nIO nAns x₂ R m c0 c1 W_rem snap := by
    intro x₂ m; induction m with
    | zero => intro c0 c1 W_rem snap hI2 hw2 b_out; exact ⟨wFin, by omega, hFinPost hI2 b_out⟩
    | succ m ih =>
      intro c0 c1 W_rem snap hI2 hw2
      refine ⟨fun b_out => ⟨wFin, by omega, hFinPost hI2 b_out⟩, fun gq hLen hKindPos => ?_⟩
      obtain ⟨hWO, hNext2⟩ := hPost hI2 gq hLen hKindPos
      let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
      have hW_step : wPostK ki ≤ W_rem ∧
          (m * max (wPostK 0) (wPostK 1) + wFin ≤ W_rem - wPostK ki ∨
            (if bhQueryKind gq = 1 then c0 else c0 - 1) * wPostK 0 +
              (if bhQueryKind gq = 1 then c1 - 1 else c1) * wPostK 1 + wFin ≤ W_rem - wPostK ki) := by
        rcases hw2 with hU | hK
        · have : (m + 1) * max (wPostK 0) (wPostK 1) = m * max (wPostK 0) (wPostK 1) + max (wPostK 0) (wPostK 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          have := Nat.le_max_left (wPostK 0) (wPostK 1); have := Nat.le_max_right (wPostK 0) (wPostK 1)
          by_cases hk1 : bhQueryKind gq = 1 <;> simp only [ki, hk1, ↓reduceIte] <;> exact ⟨by omega, Or.inl (by omega)⟩
        · by_cases hk1 : bhQueryKind gq = 1 <;> simp only [ki, hk1, ↓reduceIte] at hKindPos ⊢
          · have := subMul (a := wPostK 1) hKindPos; exact ⟨by omega, Or.inr (by omega)⟩
          · have := subMul (a := wPostK 0) hKindPos; exact ⟨by omega, Or.inr (by omega)⟩
      exact ⟨wPostK ki, hW_step.1, hWO, fun p hp hNe => ih _ _ _ p.2 (hNext2 p hp hNe) hW_step.2⟩
  have hCD_arm : ∀ {m c0 c1 W_rem : ℕ} {snap : RAMSnapshot R.r}, Inv1 m c0 c1 snap →
      (m * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) + wFin ≤ W_rem ∨
        c0 * max (wPreK 0) (wPostK 0) + c1 * max (wPreK 1) (wPostK 1) + max wCD wRes + wFin ≤ W_rem) →
      ∀ b_out : Bool, ∃ wCD' : ℕ, wCD' ≤ W_rem ∧
        RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w R.chDoneP R.tCD wCD'
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) snap (BitCodec.encode b_out) ∧
        ∀ p ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD snap (BitCodec.encode b_out)),
          ∀ x₂ : Bool, ∃ wF : ℕ, wF ≤ W_rem - wCD' ∧
            RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w R.finishP R.tFin wF
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) p.2 (BitCodec.encode b_out ++ BitCodec.encode x₂) := by
    intro m c0 c1 W_rem snap hI1 hw1 b_out
    obtain ⟨hWCD, hDone⟩ := hCD hI1 b_out
    have := Nat.le_max_left wCD (wRes + qTot * max (wPostK 0) (wPostK 1)); have := Nat.le_max_left wCD wRes
    have hWCD_le : wCD + wFin ≤ W_rem := by rcases hw1 with hU | hK <;> omega
    exact ⟨wCD, by omega, hWCD, fun p hp x₂ => ⟨wFin, by omega, hFinDone (hDone p hp) x₂⟩⟩
  have hStage1 : ∀ (m c0 c1 W_rem : ℕ) (snap : RAMSnapshot R.r), c0 ≤ cnt0 → c1 ≤ cnt1 →
      Inv1 m c0 c1 snap →
      (m * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) + wFin ≤ W_rem ∨
        c0 * max (wPreK 0) (wPostK 0) + c1 * max (wPreK 1) (wPostK 1) + max wCD wRes + wFin ≤ W_rem) →
      PrefixStage1LoopWordsWithin (Pt := Pt) S ℓ w nIO nAns qTot R m c0 c1 W_rem snap := by
    intro m; induction m with
    | zero => intro c0 c1 W_rem snap _ _ hI1 hw1; exact hCD_arm hI1 hw1
    | succ m ih =>
      intro c0 c1 W_rem snap hc0Le hc1Le hI1 hw1
      refine ⟨hCD_arm hI1 hw1, fun gq hLen hKindPos => ?_⟩
      obtain ⟨hWPre, hNext1⟩ := hPre hI1 gq hLen hKindPos
      let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
      let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
      let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
      have hW_step : wPreK ki ≤ W_rem ∧
          (m * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) + wFin ≤ W_rem - wPreK ki ∨
            c0' * max (wPreK 0) (wPostK 0) + c1' * max (wPreK 1) (wPostK 1) + max wCD wRes + wFin ≤ W_rem - wPreK ki) ∧
          (wRes + qTot * max (wPostK 0) (wPostK 1) + wFin ≤ W_rem - wPreK ki ∨
            wRes + c0' * wPostK 0 + c1' * wPostK 1 + wFin ≤ W_rem - wPreK ki) := by
        rcases hw1 with hU | hK
        · have : (m + 1) * max (wPreK 0) (wPreK 1) = m * max (wPreK 0) (wPreK 1) + max (wPreK 0) (wPreK 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          have := Nat.le_max_right wCD (wRes + qTot * max (wPostK 0) (wPostK 1))
          have := Nat.le_max_left (wPreK 0) (wPreK 1); have := Nat.le_max_right (wPreK 0) (wPreK 1)
          by_cases hk1 : bhQueryKind gq = 1 <;> simp only [ki, hk1, ↓reduceIte] <;>
            exact ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
        · have := Nat.le_max_right wCD wRes
          have hc0Post := Nat.mul_le_mul_left c0' (Nat.le_max_right (wPreK 0) (wPostK 0))
          have hc1Post := Nat.mul_le_mul_left c1' (Nat.le_max_right (wPreK 1) (wPostK 1))
          by_cases hk1 : bhQueryKind gq = 1 <;> simp only [ki, c0', c1', hk1, ↓reduceIte] at hKindPos hc0Post hc1Post ⊢
          · have := subMul (a := max (wPreK 1) (wPostK 1)) hKindPos; have := Nat.le_max_left (wPreK 1) (wPostK 1)
            exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
          · have := subMul (a := max (wPreK 0) (wPostK 0)) hKindPos; have := Nat.le_max_left (wPreK 0) (wPostK 0)
            exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
      refine ⟨wPreK ki, hW_step.1, hWPre, fun p hp => ?_⟩
      have hpInv := hNext1 p hp
      rcases hp1 : p.1 with _ | ⟨_ | _, _⟩
      · trivial
      · rw [hp1] at hpInv; exact ih c0' c1' _ p.2 (by dsimp [c0']; split_ifs <;> omega) (by dsimp [c1']; split_ifs <;> omega) hpInv hW_step.2.1
      · rw [hp1] at hpInv; intro x₂
        obtain ⟨hWRes, hNextRes⟩ := hRes hpInv x₂
        have hW2_sub : wRes ≤ W_rem - wPreK ki ∧
            (qTot * max (wPostK 0) (wPostK 1) + wFin ≤ W_rem - wPreK ki - wRes ∨
              c0' * wPostK 0 + c1' * wPostK 1 + wFin ≤ W_rem - wPreK ki - wRes) := by
          rcases hW_step.2.2 with hU2 | hK2
          · exact ⟨by omega, Or.inl (by omega)⟩
          · exact ⟨by omega, Or.inr (by omega)⟩
        exact ⟨wRes, hW2_sub.1, hWRes, fun p₁ hp₁ hNe => hStage2 x₂ qTot c0' c1' _ p₁.2 (hNextRes p₁ hp₁ hNe) hW2_sub.2⟩
  obtain ⟨hWI, hI0⟩ := hInit
  have hWI_le : wInit ≤ W_R ∧
      (qTot * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) + wFin ≤ W_R - wInit ∨
        cnt0 * max (wPreK 0) (wPostK 0) + cnt1 * max (wPreK 1) (wPostK 1) + max wCD wRes + wFin ≤ W_R - wInit) := by
    rcases hW with hU | hK
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  exact ⟨wInit, hWI_le.1, hWI, fun p hp => hStage1 qTot cnt0 cnt1 _ p.2 le_rfl le_rfl (hI0 p hp) hWI_le.2⟩

/-- Parametric body shared by `CompiledHaltedPrefixWordsForNative` and
`CompiledHaltedPrefixWordsForNativeLinear`. -/
abbrev CompiledHaltedPrefixWordsForNativeGen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P_desc : TwoStageRAMTransducer → Prop) (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n : ℕ) (hWin : RAMWordWindow w),
    modelWireMin ≤ n →
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec;
    ∀ k < qStart,
      ∃ (R : TwoStageRAMTransducer) (c_R1 c_R2 W_R_exec : ℕ),
        R.descBits ≤ 2 ^ 50 ∧ P_desc R ∧ R.r ≤ 256 ∧ c_R1 ≤ 2 * c_min ∧ c_R2 ≤ 2 * c_min ∧
        PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) W_R_exec R ∧
        (∃ (S_R T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
          S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
          2 * T_unif + 16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
              qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
            3 * modelRAMTime S ℓ qep b qStart qs nIO + 2 ^ 17 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ∧
          2 * T_split + 16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
              counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
            3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO + 2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
          2 * min T_unif T_split + 16 * min
              (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD + qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
              (qInit + counts 0 * max (qPreK 0) (qPostK 0) + counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
            600 * (c_R1 + c_R2) + 12 * W_R_exec + 64 ≤
            4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
          R.tPre ≤ T_unif ∧ R.tPost ≤ T_unif ∧
          RAMTwoStageTotalTime R qTot T_unif ∧
          RAMKindBudget2 R w nIO 2 counts T_split ∧
          RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
            qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True)
            (fun _ bs => bs.head? = some false)
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq)) ∧
        RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
          (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
          (fun _ => True) (fun _ _ => True)
          (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
        (∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
          BhTargetAdvPerInstanceBounded S oa b qStart qs →
          AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
          (∀ j : Fin 2,
            IsQueryBoundP
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
              (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
              (![0, min c_R1 c] j)) ∧
          (∀ p ∈ support
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
            ∀ (flip : Bool) (j : Fin 2),
              IsQueryBoundP
                (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                  (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
                (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
                (![qs k, min c_R2 c] j))) ∧
        (∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
          BhTargetAdvPerInstanceBounded S B_A b qStart qs →
          AllGameQueriesFit nIO B_A →
          ∀ flip : Bool,
            let hw0 := pos_of_ramWordWindow hWin
            let oa_raw := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
            let oa_rs := stageOneAsProbComp
              ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1
                (fun _ => B_A) () qTot false)
            ∃ J : ProbComp ((PrefixCtx × _) × (PrefixCtx × _)),
              Prod.fst <$> J =ᵈ oa_rs ∧
              Prod.snd <$> J =ᵈ oa_raw ∧
              ∀ p ∈ support J,
                p.1.1 = p.2.1 ∧
                deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
                  ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2
                    p.1.2 flip qTot false)
                  (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip))

/-- **Compiled 2-stage `redsHalted.prefixRed k` transducer certificate with `(c_R1, c_R2, W_R_exec)`
retention (`CompiledHaltedPrefixWordsForNative`).** -/
@[expose] def CompiledHaltedPrefixWordsForNative {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  CompiledHaltedPrefixWordsForNativeGen (Pt := Pt) (fun R => 250 * R.descBits + 2 ^ 21 ≤ D_comp) S ℓ

/-- **Linear-relocation `#67` compiled prefix transducer interface
(`CompiledHaltedPrefixWordsForNativeLinear D_comp S ℓ`).** -/
@[expose] def CompiledHaltedPrefixWordsForNativeLinear {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  CompiledHaltedPrefixWordsForNativeGen (Pt := Pt) (fun R => PrefRelocLinearOK R D_comp) S ℓ

theorem CompiledHaltedPrefixWordsForNative.toCompiledHaltedPrefixForNative
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (h : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ) :
    CompiledHaltedPrefixForNative (Pt := Pt) D_comp S ℓ := by
  dsimp only [CompiledHaltedPrefixForNative]
  intro hLaw hPt hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n hWin hnMin hW k hk
  obtain ⟨R, _, _, _, hDesc, hDComp, hr, _, _, _,
    ⟨S_R, T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
      hSR, hTU, hTS, _, htPre, htPost, hTot, hKB, hChain⟩,
    hHon, hQC, hRS⟩ :=
    h hLaw hPt hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
      b qStart qs hq32 w n hWin hnMin hW k hk
  refine ⟨R, hDesc, hDComp, hr,
    ⟨S_R, T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
      hSR, hTU, hTS, htPre, htPost, hTot, hKB, hChain⟩,
    hHon, fun oa hBh hAdv => ?_, hRS⟩
  obtain ⟨h1, h2⟩ := hQC oa hBh hAdv
  exact ⟨fun j => isQueryBoundP_mono_nat (h1 j) (by fin_cases j <;> simp),
    fun p hp flip j => isQueryBoundP_mono_nat (h2 p hp flip j) (by fin_cases j <;> simp)⟩

end Section1_Interfaces

/-! ## §3. Time-Independent `ramMPrimWordsStepPost` Zipping, `PrefixChainWithin → IsQueryBoundP`,
`PrefLink2ExecSoundWords`, & `PrefixSessMPrimLinkerWordsAt` / `PrefixSessMPrimLinkerSlack` -/

section Section3_PrivateHelpers

private theorem isQueryBoundP_of_bind_right_mem_support_local {ι : Type} {T : OracleSpec ι} {α β : Type}
    (M : OracleComp T α) (N : α → OracleComp T β) (p : ι → Prop) [DecidablePred p] :
    ∀ {b : ℕ} {o : α}, o ∈ support M → IsQueryBoundP (M >>= N) p b → IsQueryBoundP (N o) p b := by
  induction M using OracleComp.inductionOn with
  | pure x => intro _ _ ho h; simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; simpa using h
  | query_bind _ mx ih =>
      intro b o ho h
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
      rcases (mem_support_bind_iff _ _ _).1 ho with ⟨u, _, hou⟩
      exact isQueryBoundP_mono_nat (ih u hou (h.2 u)) (by split_ifs <;> omega)

private theorem isQueryBoundP_map_iff_local {ι : Type} {T : OracleSpec ι} {α β : Type}
    (f : α → β) (M : OracleComp T α) (p : ι → Prop) [DecidablePred p] (b : ℕ) :
    IsQueryBoundP (f <$> M) p b ↔ IsQueryBoundP M p b := by
  induction M using OracleComp.inductionOn generalizing b with
  | pure _ => simp
  | query_bind i mx ih =>
      change IsQueryBoundP (liftM (T.query i) >>= fun u => f <$> mx u) p b ↔
        IsQueryBoundP (liftM (T.query i) >>= mx) p b
      rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      exact and_congr_right fun _ => forall_congr' fun u => ih u _

end Section3_PrivateHelpers

public section Section3_WordsCombinatorsAndLinker

open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (
  abortLongQueries abortOnCap advGameBounded_of_bhTargetAdvPerInstanceBounded
  allGameQueriesFit_abortLongQueries allGameQueriesFit_abortOnCap
  allQueriesFit_of_canonQueriesWhere_sess deqOnAnsPred_mono
  eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt eqOnAnsPred_abortLongQueries_of_noLong
  eqOnAnsPred_abortOnCap_of_isQueryBoundP eqOnAnsPred_of_eqOnAnsAt_imp
  evalRAMPhase_eqOnAnsAt_of_halts_le isQueryBoundP_abortOnCap_self
  isQueryBoundP_restrictAnsPred_of_deqOnAnsPred isQueryBoundP_restrictAnsPred_pres
  isQueryBoundP_simMPrimAdv_inr liftPred liftPred_inl liftPred_inr mkBCap mkBCap_spec
  shortAnsAt_bh_mono simulateQ_restrictAnsAt_simMPrimAdv support_simulateQ_subset
  support_stageOneAsProbComp_subset_restrictAnsAt)

/-- Time-independent (`ramStep`, no `maxTime` gate) cumulative `false :: _` (`MPrimGA`) `.query`
word-budget certificate with halt postcondition `postW out c_end W_rem`. -/
@[expose] def ramMPrimWordsStepPost {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r)
    (ansBudget : spec.Domain → ℕ)
    (postW : List Bool → RAMCfg r → ℕ → Prop) : ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _ => True
  | fuel + 1, W_rem, c =>
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStep (spec := spec) w RAMMacros.none p c),
        match st with
        | .next c' =>
            match p[c.pc]? with
            | some (.query ptr len _ _) =>
                if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? =
                    some false then
                  c'.time - c.time - 1 ≤ W_rem ∧
                    ramMPrimWordsStepPost spec w p ansBudget postW fuel (W_rem - (c'.time - c.time - 1)) c'
                else ramMPrimWordsStepPost spec w p ansBudget postW fuel W_rem c'
            | _ => ramMPrimWordsStepPost spec w p ansBudget postW fuel W_rem c'
        | .halt out c' => postW out c' W_rem
        | .fault => True

/-- Time-bounded counterpart of `ramMPrimWordsStepPost` along `ramStepWithin`. -/
@[expose] def ramMPrimWordsPostAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (postW : List Bool → RAMCfg r → ℕ → Prop) : ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _ => True
  | fuel + 1, W_rem, c =>
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .next c' =>
            match p[c.pc]? with
            | some (.query ptr len _ _) =>
                if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? =
                    some false then
                  c'.time - c.time - 1 ≤ W_rem ∧
                    ramMPrimWordsPostAt spec w p maxTime ansBudget postW fuel (W_rem - (c'.time - c.time - 1)) c'
                else ramMPrimWordsPostAt spec w p maxTime ansBudget postW fuel W_rem c'
            | _ => ramMPrimWordsPostAt spec w p maxTime ansBudget postW fuel W_rem c'
        | .halt out c' => postW out c' W_rem
        | .fault => True

theorem mem_supportAnsAt_ramStep_of_within {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {ansB : spec.Domain → ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hst : st ∈ supportAnsAt (spec := spec) ansB (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c))
    (hNF : st ≠ .fault) :
    st ∈ supportAnsAt (spec := spec) ansB (ramStep (spec := spec) w RAMMacros.none p c) := by
  unfold ramStepWithin at hst
  rcases hp : p[c.pc]? with _ | instr
  · rw [hp] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; exact absurd hst hNF
  · rw [hp] at hst; dsimp only at hst
    split_ifs at hst with hPre
    · dsimp only [supportAnsAt] at hst ⊢
      rw [simulateQ_bind, mem_support_bind_iff] at hst
      obtain ⟨st₀, hst₀, hPost⟩ := hst
      cases st₀ <;> dsimp only at hPost <;> try split_ifs at hPost
      all_goals simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hPost
      all_goals first | (rwa [hPost]) | exact absurd hPost hNF
    · simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; exact absurd hst hNF

theorem ramMPrimWordsStepPost_to_postAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {postW : List Bool → RAMCfg r → ℕ → Prop} :
    ∀ {fuel W_rem : ℕ} {c : RAMCfg r},
      ramMPrimWordsStepPost spec w p ansB postW fuel W_rem c →
      ramMPrimWordsPostAt spec w p maxTime ansB postW fuel W_rem c
  | 0, _, _, _ => trivial
  | _ + 1, _, _, hStep => fun st hst => by
      cases st with
      | fault => trivial
      | halt out c' => exact hStep (.halt out c') (mem_supportAnsAt_ramStep_of_within hst (by simp))
      | next c' =>
          have h := hStep (.next c') (mem_supportAnsAt_ramStep_of_within hst (by simp))
          dsimp only at h ⊢; rcases hp : p[_]? with _ | instr <;> rw [hp] at h
          · exact ramMPrimWordsStepPost_to_postAt maxTime h
          · cases instr with
            | query _ _ _ _ => dsimp only at h ⊢; split_ifs at h ⊢; exact ⟨h.1, ramMPrimWordsStepPost_to_postAt maxTime h.2⟩; exact ramMPrimWordsStepPost_to_postAt maxTime h
            | _ => exact ramMPrimWordsStepPost_to_postAt maxTime h

theorem ramMPrimWordsPostAt_to_wordsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {postW : List Bool → RAMCfg r → ℕ → Prop} :
    ∀ {fuel W_rem : ℕ} {c : RAMCfg r},
      ramMPrimWordsPostAt spec w p maxTime ansB postW fuel W_rem c →
      ramMPrimWordsAt spec w p maxTime ansB fuel W_rem c
  | 0, _, _, _ => trivial
  | _ + 1, _, _, hP => fun st hst => by
      have h := hP st hst
      cases st with
      | fault | halt _ _ => trivial
      | next _ =>
          dsimp only [ramMPrimWordsAt] at h ⊢; rcases hp : p[_]? with _ | instr <;> rw [hp] at h
          · exact ramMPrimWordsPostAt_to_wordsAt h
          · cases instr with
            | query _ _ _ _ => dsimp only at h ⊢; split_ifs at h ⊢; exact ⟨h.1, ramMPrimWordsPostAt_to_wordsAt h.2⟩; exact ramMPrimWordsPostAt_to_wordsAt h
            | _ => exact ramMPrimWordsPostAt_to_wordsAt h

theorem ramMPrimWordsStepPost_to_wordsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {postW : List Bool → RAMCfg r → ℕ → Prop} {fuel W_rem : ℕ} {c : RAMCfg r}
    (h : ramMPrimWordsStepPost spec w p ansB postW fuel W_rem c) :
    ramMPrimWordsAt spec w p maxTime ansB fuel W_rem c :=
  ramMPrimWordsPostAt_to_wordsAt (ramMPrimWordsStepPost_to_postAt maxTime h)

theorem ramMPrimWordsStepPost_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {post₁ post₂ : List Bool → RAMCfg r → ℕ → Prop}
    (hPost : ∀ out c' w₁ w₂, w₁ ≤ w₂ → post₁ out c' w₁ → post₂ out c' w₂) :
    ∀ {fuel W₁ W₂ : ℕ} {c : RAMCfg r},
      W₁ ≤ W₂ → ramMPrimWordsStepPost spec w p ansB post₁ fuel W₁ c →
      ramMPrimWordsStepPost spec w p ansB post₂ fuel W₂ c
  | 0, _, _, _, _, _ => trivial
  | _ + 1, W₁, W₂, c, hLe, h1 => fun st hst => by
      have h := h1 st hst
      cases st with
      | fault => trivial
      | halt out c' => exact hPost out c' W₁ W₂ hLe h
      | next _ =>
          dsimp only at h ⊢; rcases hp : p[c.pc]? with _ | instr <;> rw [hp] at h
          · exact ramMPrimWordsStepPost_mono hPost hLe h
          · cases instr with
            | query _ _ _ _ => dsimp only at h ⊢; split_ifs at h ⊢; exact ⟨le_trans h.1 hLe, ramMPrimWordsStepPost_mono hPost (Nat.sub_le_sub_right hLe _) h.2⟩; exact ramMPrimWordsStepPost_mono hPost hLe h
            | _ => exact ramMPrimWordsStepPost_mono hPost hLe h

theorem ramMPrimWordsAt_mono_words {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} :
    ∀ {fuel W₁ W₂ : ℕ} {c : RAMCfg r},
      W₁ ≤ W₂ → ramMPrimWordsAt spec w p maxTime ansB fuel W₁ c →
      ramMPrimWordsAt spec w p maxTime ansB fuel W₂ c
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, c, hLe, h1 => fun st hst => by
      have h := h1 st hst
      cases st with
      | fault | halt _ _ => trivial
      | next _ =>
          dsimp only [ramMPrimWordsAt] at h ⊢; rcases hp : p[c.pc]? with _ | instr <;> rw [hp] at h
          · exact ramMPrimWordsAt_mono_words hLe h
          · cases instr with
            | query _ _ _ _ => dsimp only at h ⊢; split_ifs at h ⊢; exact ⟨le_trans h.1 hLe, ramMPrimWordsAt_mono_words (Nat.sub_le_sub_right hLe _) h.2⟩; exact ramMPrimWordsAt_mono_words hLe h
            | _ => exact ramMPrimWordsAt_mono_words hLe h

/-- **Master Stage-1 + Stage-2 Word-Budget Zipping Lemma.** -/
theorem ramRunHaltsTimedWords_of_timed_and_wordsPost {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S W_mp : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₀ : List Bool → RAMSnapshot r → ℕ → ℕ → Prop}
    {postW : List Bool → RAMCfg r → ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop}
    (hZip : ∀ out (c' : RAMCfg r) w₁, w₁ ≤ W_mp →
      post₀ out ⟨c'.data, c'.touched⟩ c'.time c'.queries → postW out c' (W_mp - w₁) →
      post out ⟨c'.data, c'.touched⟩ c'.time c'.queries w₁) :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r}, wAcc ≤ W_mp →
      ramRunHaltsStepAtTimed spec w p maxTime Q S ansB memOK post₀ fuel c →
      ramMPrimWordsPostAt spec w p maxTime ansB postW fuel (W_mp - wAcc) c →
      ramRunHaltsTimedWords spec w p maxTime Q S ansB memOK post fuel wAcc c
  | 0, _, _, _, hf, _ => False.elim hf
  | _ + 1, wAcc, c, hwAcc, ⟨ht, hq, htc, hm, hpre, hst⟩, hWP =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h1 := hst st hmem; have h2 := hWP st hmem
        cases st with
        | fault => exact h1
        | halt out c' => exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, hZip out c' wAcc hwAcc h1.2.2.2.2 h2⟩
        | next c' =>
            dsimp only at h2 ⊢; rcases hp : p[c.pc]? with _ | instr <;> rw [hp] at h2
            · simpa using ramRunHaltsTimedWords_of_timed_and_wordsPost spec hZip hwAcc h1 h2
            · cases instr with
              | query _ _ _ _ =>
                  dsimp only at h2 ⊢; split_ifs at h2 ⊢ with hHead
                  · obtain ⟨hdw, h2'⟩ := h2
                    rw [Nat.sub_sub W_mp wAcc _] at h2'
                    have hle : wAcc + (c'.time - c.time - 1) ≤ W_mp := by omega
                    exact ramRunHaltsTimedWords_of_timed_and_wordsPost spec hZip hle h1 h2'
                  · simpa using ramRunHaltsTimedWords_of_timed_and_wordsPost spec hZip hwAcc h1 h2
              | _ => simpa using ramRunHaltsTimedWords_of_timed_and_wordsPost spec hZip hwAcc h1 h2⟩

theorem ramPhaseHaltsTimedWords_of_timed_and_wordsStep {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S W_mp : ℕ} {p₁ p₂ : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₂ : List Bool → RAMSnapshot r → Prop} {qBuf₂ : ℕ → List Bool → Prop}
    {Q₂_base : ℕ} {snap₀ : RAMSnapshot r} {bs₀ : List Bool} {DecOut : List Bool → Prop}
    (hTimed : RAMPhaseHaltsStepAtTimed spec w p₁ T Q S ansB memOK
      (fun out snap₁ t₁ q₁ =>
        DecOut out ∧ ∃ T₂ c₂ : ℕ, t₁ + T₂ ≤ T ∧ q₁ + c₂ ≤ Q ∧
          RAMPhaseHaltsStepAt spec w p₂ T₂ (Q₂_base + c₂) S ansB memOK post₂ snap₁ [] ∧
          RAMPhaseCanonQueriesWhere spec w qBuf₂ p₂ T₂ ansB snap₁ [])
      snap₀ bs₀)
    (hWords₁ : ∀ c₀, ramLoad w snap₀ bs₀ = some c₀ →
      ∀ fuel, ramMPrimWordsStepPost spec w p₁ ansB
        (fun _ c_end wRem => ∀ T₂ : ℕ, RAMPhaseMPrimWordsAt spec w p₂ T₂ wRem ansB ⟨c_end.data, c_end.touched⟩ [])
        fuel W_mp c₀) :
    RAMPhaseMPrimWordsAt spec w p₁ T W_mp ansB snap₀ bs₀ ∧
    RAMPhaseHaltsTimedWords spec w p₁ T Q S ansB memOK
      (fun out snap₁ t₁ q₁ w₁ =>
        DecOut out ∧ ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T ∧ q₁ + c₂ ≤ Q ∧ w₁ + W₂ ≤ W_mp ∧
          RAMPhaseMPrimWordsAt spec w p₂ T₂ W₂ ansB snap₁ [] ∧
          RAMPhaseHaltsStepAt spec w p₂ T₂ (Q₂_base + c₂) S ansB memOK post₂ snap₁ [] ∧
          RAMPhaseCanonQueriesWhere spec w qBuf₂ p₂ T₂ ansB snap₁ [])
      snap₀ bs₀ := by
  refine ⟨fun c₀ hL => ramMPrimWordsStepPost_to_wordsAt T (hWords₁ c₀ hL T), ?_⟩
  obtain ⟨c₀, hL, hRun⟩ := hTimed
  refine ⟨c₀, hL, ramRunHaltsTimedWords_of_timed_and_wordsPost spec
      (postW := fun _ c_end wRem => ∀ T₂ : ℕ, RAMPhaseMPrimWordsAt spec w p₂ T₂ wRem ansB ⟨c_end.data, c_end.touched⟩ [])
      (fun _ _ w₁ hw₁ ⟨hDec, T₂, c₂, ht, hq, hH₂, hC₂⟩ hW₂ => ⟨hDec, T₂, c₂, W_mp - w₁, ht, hq, by omega, hW₂ T₂, hH₂, hC₂⟩)
      (Nat.zero_le W_mp) hRun (by simpa using ramMPrimWordsStepPost_to_postAt T (hWords₁ c₀ hL T))⟩

private theorem ramRunHaltsTimedWords_supportAnsAt_local {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxT Q Sp : ℕ} {p : RAMProgram r} {ansBudget : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop} :
    ∀ (fuel wAcc : ℕ) (c : RAMCfg r),
      ramRunHaltsTimedWords W w p maxT Q Sp ansBudget memOK post fuel wAcc c →
      ∀ res ∈ supportAnsAt (spec := W) ansBudget (ramRunWithin w RAMMacros.none p maxT fuel c),
        ∃ out c' w₁, res = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩ c'.time c'.queries w₁
  | 0, _, _, h => False.elim h
  | fuel + 1, _, c, ⟨_, _, _, _, _, hStep⟩ => fun res hres => by
      unfold ramRunWithin at hres; dsimp only [supportAnsAt] at hres hStep ⊢; rw [simulateQ_bind] at hres
      rcases (mem_support_bind_iff _ _ _).1 hres with ⟨st, hst, hcont⟩
      have hst' := hStep st hst
      cases st with
      | fault => exact False.elim hst'
      | halt out c' => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hcont; exact ⟨out, c', _, hcont, hst'.2.2.2.2⟩
      | next c' => exact ramRunHaltsTimedWords_supportAnsAt_local fuel _ c' hst' res hcont

theorem evalRAMPhase_supportAnsAt_of_haltsTimedWords {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q Sp : ℕ} {p : RAMProgram r} {ansBudget : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsTimedWords W w p T Q Sp ansBudget memOK post snap bs) :
    ∀ o ∈ supportAnsAt (spec := W) ansBudget (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs),
      ∃ t₁ q₁ w₁, post o.1 o.2 t₁ q₁ w₁ := by
  obtain ⟨c₀, hLoad, hRun⟩ := h; intro o ho
  dsimp only [supportAnsAt, evalRAMPhase, ramRunPhase] at ho; rw [hLoad, simulateQ_bind] at ho
  rcases (mem_support_bind_iff _ _ _).1 ho with ⟨res, hres, hcont⟩
  obtain ⟨out, c', w₁, rfl, hPost⟩ := ramRunHaltsTimedWords_supportAnsAt_local T 0 c₀ hRun res hres
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hcont; subst hcont
  exact ⟨c'.time, c'.queries, w₁, hPost⟩

/-! ### §3C. `BhMPrimOrGameRAMWithinAt`, `PrefLink2ExecSoundWords`, `PrefixSessMPrimLinkerWordsAt` -/

/-- Parameterized-slack counterpart of `BhMPrimOrGameRAMWithin` (`k_tb * c_B_exec` in `.withMPrim`). -/
inductive BhMPrimOrGameRAMWithinAt (k_tb : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (w nIO nAns T_B D_B_in qTot c_B : ℕ) (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) : Prop where
  | pureGame {addrBound n_q : ℕ}
      (hC : c_B = 0) (hAddr : addrBound ≤ 3 * 2 ^ (w - 4)) (hnq : n_q ≤ nIO)
      (hGame : GameAdvRAMWithinAt (BhGA S ℓ) addrBound w n_q (fun _ => nAns) T_B qTot D_B_in B_A)
  | withMPrim {ansB : (BhGA S ℓ).Domain → ℕ} {T_B_exec c_B_exec W_B_exec : ℕ}
      (hAns_lo : ∀ q, bhAnsBudgetBit0 S ℓ q ≤ ansB q) (hAns_hi : ∀ q, ansB q ≤ nAns)
      (hT_slack : T_B_exec + k_tb * c_B_exec + 12 * W_B_exec ≤ T_B) (hc_slack : c_B_exec ≤ c_B)
      (g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
      (hQ_bh : IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) qTot)
      (hQ_mp : IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) c_B_exec)
      (hSp : ∃ Sp, RAMComputesWithinCanonWordsWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
        (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4))
        (fun rawLen bs =>
          match bs with
          | false :: _ => True
          | _ => rawLen ≤ nIO + 1 ∧ ∃ q : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode q)
        g 0 (ansBudgetSum (mprimAnsBudget ℓ) ansB) T_B_exec (qTot + c_B_exec) W_B_exec Sp D_B_in)
      (hEqOn : deqOnAnsPred (spec := BhG S ℓ)
        (fun q a => ShortAnsAt (BhG S ℓ) ansB q a ∧ BhAnsWordWFSat w S ℓ q a) B_A
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (g ())))

theorem bhMPrimOrGameRAMWithin_to_at640 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt}
    {w nIO nAns T_B D_B_in qTot c_B : ℕ} {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    (h : BhMPrimOrGameRAMWithin S ℓ MP w nIO nAns T_B D_B_in qTot c_B B_A) :
    BhMPrimOrGameRAMWithinAt 640 S ℓ MP w nIO nAns T_B D_B_in qTot c_B B_A := by
  cases h with
  | pureGame hC hAddr hnq hGame => exact .pureGame hC hAddr hnq hGame
  | withMPrim hLo hHi hT hc g hQbh hQmp hSp hEq => exact .withMPrim hLo hHi hT hc g hQbh hQmp hSp hEq

theorem bhMPrimOrGameRAMWithin_c0_to_at {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (k_tb : ℕ) {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt}
    {w nIO nAns T_B D_B_in qTot c_B : ℕ} {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hc0 : c_B = 0)
    (h : BhMPrimOrGameRAMWithin S ℓ MP w nIO nAns T_B D_B_in qTot c_B B_A) :
    BhMPrimOrGameRAMWithinAt k_tb S ℓ MP w nIO nAns T_B D_B_in qTot c_B B_A := by
  cases h with
  | pureGame hC hAddr hnq hGame => exact .pureGame hC hAddr hnq hGame
  | @withMPrim _ _ c_B_exec _ hLo hHi hT hc g hQbh hQmp hSp hEq =>
      have hcB0 : c_B_exec = 0 := by omega
      exact .withMPrim hLo hHi (by rw [hcB0] at hT ⊢; omega) hc g hQbh hQmp hSp hEq

private theorem extractBRawWords_local {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {k_tb : ℕ} {S : Setup} {ℓ qep w n T_B D_B_in qTot c_B : ℕ}
    {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hBhRAM : BhMPrimOrGameRAMWithinAt k_tb S ℓ MP w (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) T_B D_B_in qTot c_B B_A) :
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    let P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
      fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    ∃ (hasMPrimTag : Bool) (r_B : ℕ) (p_B : RAMProgram r_B) (dOut_B : Bool)
      (T_B_exec c_B_exec W_B_exec Sp_B : ℕ) (ansB : (BhGA S ℓ).Domain → ℕ)
      (B_raw : OracleComp (unifSpec + BhG S ℓ) Bool),
      ramProgramBits p_B + 1 ≤ D_B_in ∧ T_B_exec + k_tb * c_B_exec + 12 * W_B_exec ≤ T_B ∧
      c_B_exec ≤ c_B ∧ (∀ q, bhAnsBudgetBit0 S ℓ q ≤ ansB q) ∧ (∀ q, ansB q ≤ nAns) ∧
      deqOnAnsPred P_bh B_A B_raw ∧
      (if hasMPrimTag then
        RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w p_B T_B_exec (qTot + c_B_exec) Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) ansB) (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
          (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ q : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode q)
          p_B T_B_exec (ansBudgetSum (mprimAnsBudget ℓ) ansB) (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + BhGA S ℓ) w p_B T_B_exec W_B_exec
          (ansBudgetSum (mprimAnsBudget ℓ) ansB) (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB))
            (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ()))
          (fun q => q matches .inr (.inl _)) c_B_exec ∧
        B_raw = simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ())
       else
        c_B = 0 ∧ c_B_exec = 0 ∧ W_B_exec = 0 ∧
        RAMPhaseHaltsStepAt (BhGA S ℓ) w p_B T_B_exec qTot Sp_B (fun _ => nAns)
          (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        RAMPhaseCanonQueriesWhere (BhGA S ℓ) w
          (fun rawLen bs => rawLen ≤ nIO ∧ ∃ q : (BhGA S ℓ).Domain, bs = BitCodec.encode q)
          p_B T_B_exec (fun _ => nAns) (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        B_raw = evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ()) := by
  let nIO := sessionIOBound ℓ qep n; let nAns := sessionGameAnsBound ℓ qep n
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  let P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
    fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  cases hBhRAM with
  | @pureGame addrBound n_q hC0 hAddr hnq hGame =>
    rcases hGame with ⟨⟨Sp_B, r_B, p_B, dOut_B, hDB, hRun⟩, _⟩
    obtain ⟨hHalts0, hCanon0, hEqA⟩ := hRun () (by simp [BitCodec.encode])
    rw [show (BitCodec.encode dOut_B).length = 1 by cases dOut_B <;> rfl] at hDB
    have hHalts : RAMPhaseHaltsStepAt (BhGA S ℓ) w p_B T_B qTot Sp_B (fun _ => nAns)
        (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4))
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty r_B) (BitCodec.encode ()) := by
      obtain ⟨c₀, hLoad, hRH⟩ := hHalts0; refine ⟨c₀, hLoad, ?_⟩
      have mono : ∀ fuel c, ramRunHaltsAt (BhGA S ℓ) w p_B T_B qTot Sp_B (fun _ => nAns)
            (fun touched => ∀ a ∈ touched, a < addrBound) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c →
          ramRunHaltsAt (BhGA S ℓ) w p_B T_B qTot Sp_B (fun _ => nAns)
            (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4)) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c := by
        intro fuel; induction fuel with
        | zero => intro _ h; exact False.elim h
        | succ _ ih =>
          rintro c ⟨ht, hq, hs, hm, hqp, hst⟩
          refine ⟨ht, hq, hs, fun a ha => lt_of_lt_of_le (hm a ha) hAddr, ?_, fun st hsupp => ?_⟩
          · unfold ramQueryPreOK at hqp ⊢; rcases hp : p_B[c.pc]? with _ | ins <;> rw [hp] at hqp
            · trivial
            · cases ins with | query _ _ _ _ => exact ⟨hqp.1, hqp.2.1, fun a ha => lt_of_lt_of_le (hqp.2.2 a ha) hAddr⟩ | _ => trivial
          · have hs' := hst st hsupp
            cases st with
            | fault => exact hs'
            | next c' => exact ih c' hs'
            | halt _ _ => exact ⟨hs'.1, hs'.2.1, hs'.2.2.1, fun a ha => lt_of_lt_of_le (hs'.2.2.2.1 a ha) hAddr, hs'.2.2.2.2⟩
      exact mono T_B c₀ hRH
    have hCanon : RAMPhaseCanonQueriesWhere (BhGA S ℓ) w
        (fun rawLen bs => rawLen ≤ nIO ∧ ∃ q : (BhGA S ℓ).Domain, bs = BitCodec.encode q)
        p_B T_B (fun _ => nAns) (RAMSnapshot.empty r_B) (BitCodec.encode ()) := fun c₀ hLoad => by
      have mono : ∀ fuel c, ramCanonQueriesWhere (BhGA S ℓ) w (fun rawLen bs => rawLen ≤ n_q ∧ ∃ q : (BhGA S ℓ).Domain, bs = BitCodec.encode q) p_B T_B (fun _ => nAns) fuel c →
          ramCanonQueriesWhere (BhGA S ℓ) w (fun rawLen bs => rawLen ≤ nIO ∧ ∃ q : (BhGA S ℓ).Domain, bs = BitCodec.encode q) p_B T_B (fun _ => nAns) fuel c := by
        intro fuel; induction fuel with
        | zero => intro _ _; trivial
        | succ _ ih =>
          intro c hC; refine ⟨?_, fun st hst => by cases st with | next c' => exact ih c' (hC.2 _ hst) | _ => trivial⟩
          have h1 := hC.1; rcases hp : p_B[c.pc]? with _ | ins <;> rw [hp] at h1
          · trivial
          · cases ins with | query _ _ _ _ => exact fun hT => ⟨le_trans (h1 hT).1 hnq, (h1 hT).2⟩ | _ => trivial
      exact mono T_B c₀ (hCanon0 c₀ hLoad)
    have hEqPred := eqOnAnsPred_of_eqOnAnsAt_imp
      (fun q a (hP : P_bh q a) => shortAnsAt_bh_mono (bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n) q a hP.1) hEqA
    exact ⟨false, r_B, p_B, dOut_B, T_B, 0, 0, Sp_B, fun _ => nAns, evalOracleRAM w RAMMacros.none p_B dOut_B T_B (),
      hDB, by omega, Nat.zero_le _, bhAnsBudgetBit0_le_sessionGameAnsBound S ℓ qep n, fun _ => le_rfl,
      deqOnAnsPred.of_eqOnAnsPred hEqPred.symm, hC0, rfl, rfl, hHalts, hCanon, rfl⟩
  | @withMPrim ansB T_B_exec c_B_exec W_B_exec hAns_lo hAns_hi hT_slack hc_slack g _ hQ_mp hSp hEqOn =>
    rcases hSp with ⟨Sp_B, r_B, p_B, dOut_B, hDB, hRun⟩
    obtain ⟨hHalts, hCanon, hWordsB, hEqG⟩ := hRun () (by simp [BitCodec.encode])
    rw [show (BitCodec.encode dOut_B).length = 1 by cases dOut_B <;> rfl] at hDB
    have hMp := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
    let B_raw := simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ())
    have hQ_mp_eval : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB))
        (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ())) (fun q => q matches .inr (.inl _)) c_B_exec := by
      have hPres : ∀ (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) {m : ℕ},
          IsQueryBoundP X (fun q => q matches .inr (.inl _)) m →
          IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB)) X)
            (fun q => q matches .inr (.inl _)) m := by
        intro X; induction X using OracleComp.inductionOn with
        | pure _ => intro _ _; simp
        | query_bind i mx ih =>
          intro m hB; rw [isQueryBoundP_query_bind_iff] at hB; rw [simulateQ_bind, simulateQ_spec_query]
          rcases i with u | (mpq | bhq)
          · dsimp only [restrictAnsAt]
            change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ _).query (.inl u)) >>= _) _ m
            rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun v => ih v (by simpa using hB.2 v)⟩
          · dsimp only [restrictAnsAt]; rw [bind_map_left]
            change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB)).query (Sum.inr (Sum.inl mpq))) >>= _) _ m
            rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inr (hB.1.resolve_left (by simp)), fun a => ih a.1 (by simpa using hB.2 a.1)⟩
          · dsimp only [restrictAnsAt]; rw [bind_map_left]
            change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB)).query (Sum.inr (Sum.inr bhq))) >>= _) _ m
            rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun a => ih a.1 (by simpa using hB.2 a.1)⟩
      unfold eqOnAnsAt at hEqG; rw [hEqG]; exact hPres (g ()) hQ_mp
    have hAns_loT : ∀ q, bhAnsBudgetTight S ℓ q ≤ ansB q := fun q => (bhAnsBudgetTight_le_bit0 S ℓ q).trans (hAns_lo q)
    have hEqPredRaw := eqOnAnsPred_of_eqOnAnsAt_imp
      (fun q a (hP : P_bh q a) => shortAnsAt_bh_mono hAns_loT q a hP.1)
      (eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt ℓ MP (BhGA S ℓ) ansB hMp hEqG)
    have hDeqA := deqOnAnsPred_mono (fun q a (hP : P_bh q a) => ⟨shortAnsAt_bh_mono hAns_loT q a hP.1, hP.2⟩) hEqOn
    exact ⟨true, r_B, p_B, dOut_B, T_B_exec, c_B_exec, W_B_exec, Sp_B, ansB, B_raw,
      hDB, hT_slack, hc_slack, hAns_lo, hAns_hi, hDeqA.trans (deqOnAnsPred.of_eqOnAnsPred hEqPredRaw.symm),
      hHalts, hCanon, hWordsB, hQ_mp_eval, rfl⟩

/-- Parametric body shared by `PrefLink2ExecSoundWords` and `PrefLink2ExecSoundWordsLinear`. -/
abbrev PrefLink2ExecSoundWordsProp {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P_desc : TwoStageRAMTransducer → Prop) (k_c k_b D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  SetupFits32 S →
  ∀ (P_prim : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P_prim →
    SpqrOutBounded P_prim →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_B D_B_in c_B : ℕ),
    RAMWordWindow w →
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let D_B := ramLinkFactor * D_B_in + D_comp
    modelWireMin ≤ n →
    RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) nIO →
    Fits w D_B →
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P_prim, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P_prim, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let T_ki := modelTimeKi S ℓ qep b qStart qs T_B n
    let c_pref := c_B + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs
    let ansChal := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec;
    ∀ (k : ℕ), k < qStart → ∀ (flip hasMPrimTag dOut_B : Bool)
      (R : TwoStageRAMTransducer) (c_R1 c_R2 W_R_exec S_R : ℕ)
      (r_B : ℕ) (p_B : RAMProgram r_B) (T_B_exec c_B_exec W_B_exec Sp_B : ℕ)
      (ansB : (BhGA S ℓ).Domain → ℕ)
      (B_cap B_raw : OracleComp (unifSpec + BhG S ℓ) Bool),
      R.descBits ≤ 2 ^ 50 → P_desc R → R.r ≤ 256 → c_R1 ≤ 2 * c_min → c_R2 ≤ 2 * c_min →
      PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) W_R_exec R →
      (∃ (T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
        S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
        2 * T_unif + 16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD + qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
          3 * modelRAMTime S ℓ qep b qStart qs nIO + 2 ^ 17 * c ∧
        2 * T_split + 16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) + counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
          3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO + 2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
        2 * min T_unif T_split + 16 * min
            (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD + qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
            (qInit + counts 0 * max (qPreK 0) (qPostK 0) + counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
          600 * (c_R1 + c_R2) + 12 * W_R_exec + 64 ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
        R.tPre ≤ T_unif ∧ R.tPost ≤ T_unif ∧ RAMTwoStageTotalTime R qTot T_unif ∧ RAMKindBudget2 R w nIO 2 counts T_split ∧
        RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
          qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True)
          (fun _ bs => bs.head? = some false)
          (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq)) →
      RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) →
      ((∀ j : Fin 2,
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B_cap) () qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![0, min c_R1 c] j)) ∧
        (∀ p ∈ support
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B_cap) () qTot)),
          ∀ j : Fin 2,
            IsQueryBoundP
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
              (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
              (![qs k, min c_R2 c] j))) →
      ramProgramBits p_B + 1 ≤ D_B_in →
      T_B_exec + (20 + k_c) * c_B_exec + 12 * W_B_exec ≤ T_B →
      c_B_exec ≤ c_B →
      (∀ q, bhAnsBudgetBit0 S ℓ q ≤ ansB q) →
      (∀ q, ansB q ≤ nAns) →
      BhTargetAdvPerInstanceBounded S B_cap b qStart qs →
      AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO B_cap →
      eqOnAnsPred (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a) B_cap B_raw →
      (if hasMPrimTag then
        RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w p_B T_B_exec (qTot + c_B_exec) Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) ansB) (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
          (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ q : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode q)
          p_B T_B_exec (ansBudgetSum (mprimAnsBudget ℓ) ansB) (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + BhGA S ℓ) w p_B T_B_exec W_B_exec
          (ansBudgetSum (mprimAnsBudget ℓ) ansB) (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB))
            (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ()))
          (fun q => q matches .inr (.inl _)) c_B_exec ∧
        B_raw = simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ())
       else
        c_B = 0 ∧ c_B_exec = 0 ∧ W_B_exec = 0 ∧
        RAMPhaseHaltsStepAt (BhGA S ℓ) w p_B T_B_exec qTot Sp_B (fun _ => nAns)
          (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        RAMPhaseCanonQueriesWhere (BhGA S ℓ) w
          (fun rawLen bs => rawLen ≤ nIO ∧ ∃ q : (BhGA S ℓ).Domain, bs = BitCodec.encode q)
          p_B T_B_exec (fun _ => nAns) (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        B_raw = evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ()) →
      let ctx₀ : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
      ∃ (r : ℕ) (p₁ p₂ : RAMProgram r) (Sp T_exec c_exec W_mp : ℕ),
        ramProgramBits p₁ + ramProgramBits p₂ + 769 ≤ D_B ∧
        T_exec + k_c * c_exec + 12 * W_mp + k_b ≤ T_ki ∧ c_exec ≤ c_pref ∧
        RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp ansChal (RAMSnapshot.empty r) [] ∧
        RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansChal
          (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
          (fun out snap₁ t₁ q₁ w₁ =>
            (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
            ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
              RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂ ansChal snap₁ [] ∧
              RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (qs k + c₂) Sp ansChal
                (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
                (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem)) snap₁ [] ∧
              RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
                (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
                p₂ T₂ ansChal snap₁ [])
          (RAMSnapshot.empty r) [] ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (fun _ bs => bs.head? = some false)
          p₁ T_exec ansChal (RAMSnapshot.empty r) [] ∧
        (∀ maxTime₁ maxTime₂ : ℕ,
          IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
            (RAMSnapshot.empty r) []) (fun q => q matches .inr (.inr _)) 0 ∧
          IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
            (RAMSnapshot.empty r) [] >>= fun res => evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
            (fun q => q matches .inr (.inr _)) (qs k) ∧
          IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
            (RAMSnapshot.empty r) [] >>= fun res => evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
            (fun q => q matches .inr (.inl _)) c_pref) ∧
        (let g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × RAMSnapshot r) :=
           (fun p => (decodeOrDefault ctx₀ p.1, p.2)) <$>
             evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r) []
         let g₂ (o : PrefixCtx × RAMSnapshot r) : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
           (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T_exec o.2 []) >>=
             fun out => pure (decodeOrDefault false out)
         let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁)
         let oa_cap := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_cap)
         ∃ J_lk : ProbComp ((PrefixCtx × _) × (PrefixCtx × RAMSnapshot r)),
           Prod.fst <$> J_lk =ᵈ oa_cap ∧ Prod.snd <$> J_lk =ᵈ oa_ram ∧
           ∀ z ∈ support J_lk,
             z.1.1 = z.2.1 ∧
             deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
               (prefixStage2 (S := S) MP_args w qTot c R z.1.2 flip)
               (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ z.2)))

/-- **Slack- and word-retaining 2-stage machine-execution contract (`PrefLink2ExecSoundWords`).** -/
structure PrefLink2ExecSoundWords {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (k_c k_b : ℕ) (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop where
  exec_link_words : PrefLink2ExecSoundWordsProp (Pt := Pt) (fun R => 250 * R.descBits + 2 ^ 21 ≤ D_comp) k_c k_b D_comp S ℓ

/-- **Linear-relocation 2-stage machine-execution contract (`PrefLink2ExecSoundWordsLinear`).** -/
structure PrefLink2ExecSoundWordsLinear {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (k_c k_b : ℕ) (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop where
  exec_link_words : PrefLink2ExecSoundWordsProp (Pt := Pt) (fun R => PrefRelocLinearOK R D_comp) k_c k_b D_comp S ℓ

/-- Parametric body shared by all `PrefixSessMPrimLinkerWords*` definitions. -/
abbrev PrefixSessMPrimLinkerWordsGen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (k_c k_b D_comp : ℕ) (S : Setup) (ℓ : ℕ)
    (CompProp : Prop)
    (BhRAM : ModelPrimBundle ℓ Pt → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → OracleComp (unifSpec + BhG S ℓ) Bool → Prop) : Prop :=
  CompProp →
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_B D_B_in c_B : ℕ) (hWin : RAMWordWindow w),
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let D_B := ramLinkFactor * D_B_in + D_comp
    modelWireMin ≤ n →
    RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) nIO →
    Fits w D_B →
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let T_ki := modelTimeKi S ℓ qep b qStart qs T_B n
    let c_pref := c_B + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs →
      AllGameQueriesFit nIO B_A →
      BhRAM MP w nIO nAns T_B D_B_in qTot c_B B_A →
      ∀ k < qStart, ∀ flip : Bool,
        let hw0 := pos_of_ramWordWindow hWin
        let MidT := Mid (BhG S ℓ) Bool (Re.prefixRed k).π.denote (Re.prefixRed k).σ.denote PrefixCtx
        let oa_rs : ProbComp (PrefixCtx × MidT) := stageOneAsProbComp
          ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1 (fun _ => B_A) () qTot false)
        let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
            3 qep (configRefuseEarlyBobCorr decT encT) X
        ∃ (St : Type) (oa_ram : ProbComp (PrefixCtx × St))
          (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
          PrefixSessMPrimRAMWithinWordsAt k_c k_b ℓ MP w nIO nAns T_ki D_B (qs k) c_pref oa_ram A_sm_ram ∧
          (oa_rs >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2
              ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2 o.2 flip qTot false)) =ᵈ
            (oa_ram >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_ram o))

/-- **Parameterized bank-`3` 2-stage native linker (`PrefixSessMPrimLinkerWordsFrom`).** -/
@[expose] def PrefixSessMPrimLinkerWordsFrom {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (k_tb k_c k_b : ℕ) (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  PrefixSessMPrimLinkerWordsGen (Pt := Pt) k_c k_b D_comp S ℓ
    (CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (BhMPrimOrGameRAMWithinAt (Pt := Pt) k_tb S ℓ)

/-- **Bank-`3` 2-stage native linker against `AbstractBridge.BhMPrimOrGameRAMWithin`.** -/
@[expose] def PrefixSessMPrimLinkerWordsAt {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (k_c k_b : ℕ) (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  PrefixSessMPrimLinkerWordsGen (Pt := Pt) k_c k_b D_comp S ℓ
    (CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (BhMPrimOrGameRAMWithin (Pt := Pt) S ℓ)

/-- **Full `(600, 20000)` slack- and word-retaining bank-`3` linker (`PrefixSessMPrimLinkerSlack`).** -/
abbrev PrefixSessMPrimLinkerSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  PrefixSessMPrimLinkerWordsAt (Pt := Pt) 600 20000 D_comp S ℓ

/-- **Pure-game (`c_B = 0`, Lemma 3) unconditional `(600, 20000)` slack linker.** -/
@[expose] def PrefixSessMPrimLinkerPureGameSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ →
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P → SpqrOutBounded P → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ), (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_B D_B_in : ℕ) (hWin : RAMWordWindow w),
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let D_B := ramLinkFactor * D_B_in + D_comp
    modelWireMin ≤ n → RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) nIO → Fits w D_B →
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let T_ki := modelTimeKi S ℓ qep b qStart qs T_B n
    let c_pref := 0 + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs → AllGameQueriesFit nIO B_A →
      BhMPrimOrGameRAMWithin S ℓ MP w nIO nAns T_B D_B_in qTot 0 B_A →
      ∀ k < qStart, ∀ flip : Bool,
        let hw0 := pos_of_ramWordWindow hWin
        let MidT := Mid (BhG S ℓ) Bool (Re.prefixRed k).π.denote (Re.prefixRed k).σ.denote PrefixCtx
        let oa_rs : ProbComp (PrefixCtx × MidT) := stageOneAsProbComp
          ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1 (fun _ => B_A) () qTot false)
        let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
            3 qep (configRefuseEarlyBobCorr decT encT) X
        ∃ (St : Type) (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
          PrefixSessMPrimRAMWithinSlack ℓ MP w nIO nAns T_ki D_B (qs k) c_pref oa_ram A_sm_ram ∧
          (oa_rs >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2
              ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2 o.2 flip qTot false)) =ᵈ
            (oa_ram >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_ram o))

/-- **Linear-relocation parameterized bank-`3` 2-stage native linker.** -/
@[expose] def PrefixSessMPrimLinkerWordsFromLinear {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (k_tb k_c k_b : ℕ) (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  PrefixSessMPrimLinkerWordsGen (Pt := Pt) k_c k_b D_comp S ℓ
    (CompiledHaltedPrefixWordsForNativeLinear (Pt := Pt) D_comp S ℓ)
    (BhMPrimOrGameRAMWithinAt (Pt := Pt) k_tb S ℓ)

/-- **Linear-relocation bank-`3` 2-stage native linker against `BhMPrimOrGameRAMWithin`.** -/
@[expose] def PrefixSessMPrimLinkerWordsAtLinear {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (k_c k_b : ℕ) (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  PrefixSessMPrimLinkerWordsGen (Pt := Pt) k_c k_b D_comp S ℓ
    (CompiledHaltedPrefixWordsForNativeLinear (Pt := Pt) D_comp S ℓ)
    (BhMPrimOrGameRAMWithin (Pt := Pt) S ℓ)

/-- **Linear-relocation `(600, 20000)` slack- and word-retaining bank-`3` linker.** -/
abbrev PrefixSessMPrimLinkerSlackLinear {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  PrefixSessMPrimLinkerWordsAtLinear (Pt := Pt) 600 20000 D_comp S ℓ

/-- Generic core for `prefixSessMPrimLinkerWordsFrom_of_exec` and
`prefixSessMPrimLinkerWordsFromLinear_of_exec`, parameterized by `P_desc`. -/
private theorem prefixSessMPrimLinkerWordsFromGen_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {k_tb k_c k_b D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (P_desc : TwoStageRAMTransducer → Prop)
    (hk_tb : 20 + k_c ≤ k_tb)
    (hExec : PrefLink2ExecSoundWordsProp (Pt := Pt) P_desc k_c k_b D_comp S ℓ) :
    PrefixSessMPrimLinkerWordsGen (Pt := Pt) k_c k_b D_comp S ℓ
      (CompiledHaltedPrefixWordsForNativeGen (Pt := Pt) P_desc S ℓ)
      (BhMPrimOrGameRAMWithinAt (Pt := Pt) k_tb S ℓ) := by
  dsimp only [PrefixSessMPrimLinkerWordsGen, CompiledHaltedPrefixWordsForNativeGen]
  intro hComp hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n T_B D_B_in c_B hWin hnMin hW hFitsDB B_A hBh hFitIO hBhRAM k hk flip
  let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
  let D_B := ramLinkFactor * D_B_in + D_comp
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR; let counts := bhKindCounts b qStart qDR
  let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  let T_ki := modelTimeKi S ℓ qep b qStart qs T_B n
  let c_pref := c_B + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs
  let ansChal := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
  let hw0 := pos_of_ramWordWindow hWin
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  obtain ⟨kPt, hkPt512, hkPtEq⟩ := hPtFixed
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => by rw [hkPtEq p]; exact hkPt512
  have hMp := mprim_shortAnsAt ℓ Pt hPt512 MP hP hSpqr
  obtain ⟨R, c_R1, c_R2, W_R_exec, hRDesc50, hRDComp, hRr, hcR1, hcR2, hWordsR,
      ⟨S_R, T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
        hSR, hTUnif, hTSplit, hCombSlack, htPre, htPost, hTotTime, hKindB, hChainHalt⟩,
      hHonestR, hQueryCapsR, hReSampCoup⟩ :=
    hComp hLaw ⟨kPt, hkPt512, hkPtEq⟩ hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
      b qStart qs hq32 w n hWin hnMin (modelRAMWidthOK_comp_nIO_of_addrBudget hW) k hk
  obtain ⟨hasMPrimTag, r_B, p_B, dOut_B, T_B_exec, c_B_exec, W_B_exec, Sp_B, ansB, B_raw,
      hPB_bits, hTB_slack_ktb, hcB_le, hAns_lo, hAns_hi, hDeqARaw, hBranchB⟩ :=
    extractBRawWords_local (qep := qep) (n := n) hPt512 hP hSpqr hBhRAM
  have hTB_slack : T_B_exec + (20 + k_c) * c_B_exec + 12 * W_B_exec ≤ T_B := by
    have := Nat.mul_le_mul_right c_B_exec hk_tb; omega
  obtain ⟨hBhCap, hAdvCap, hEqCapRaw, hDeqACap⟩ := mkBCap_spec (Pt := Pt) w S ℓ b qStart qs nIO hBh hFitIO hDeqARaw
  let B_cap := mkBCap b qStart qs nIO B_raw
  have hAdvA := advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs nIO hBh hFitIO
  have hCapsA := hQueryCapsR B_A hBh hAdvA; have hCapsCap := hQueryCapsR B_cap hBhCap hAdvCap
  obtain ⟨r, p₁, p₂, Sp, T_exec, c_exec, W_mp, hDescP, hTExecSlack, hcExecLe,
      hWordsP1, hHaltsP1, hCanonP1, hSyntQ, ⟨J_lk, hJ_lk1, hJ_lk2, hJ_lk_supp⟩⟩ :=
    hExec hLaw ⟨kPt, hkPt512, hkPtEq⟩ hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
      b qStart qs hq32 w n T_B D_B_in c_B hWin hnMin hW hFitsDB k hk flip hasMPrimTag dOut_B
      R c_R1 c_R2 W_R_exec S_R r_B p_B T_B_exec c_B_exec W_B_exec Sp_B ansB B_cap B_raw
      hRDesc50 hRDComp hRr hcR1 hcR2 hWordsR
      ⟨T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
        hSR, hTUnif, hTSplit, hCombSlack, htPre, htPost, hTotTime, hKindB, hChainHalt⟩
      hHonestR ⟨hCapsCap.1, fun p hp j => hCapsCap.2 p hp flip j⟩
      hPB_bits hTB_slack hcB_le hAns_lo hAns_hi hBhCap hAdvCap hEqCapRaw hBranchB
  let ctx₀ : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
  let g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × RAMSnapshot r) :=
    (fun p => (decodeOrDefault ctx₀ p.1, p.2)) <$>
      evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r) []
  let g₂ (o : PrefixCtx × RAMSnapshot r) : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
    (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T_exec o.2 []) >>=
      fun out => pure (decodeOrDefault false out)
  let oa_ram : ProbComp (PrefixCtx × RAMSnapshot r) := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁)
  let A_sm_raw (o : PrefixCtx × RAMSnapshot r) : SessAdv ℓ := simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o)
  let A_sm_ram (o : PrefixCtx × RAMSnapshot r) : SessAdv ℓ :=
    abortOnCap (fun _ => true) (qs k) false (abortLongQueries nIO false (A_sm_raw o))
  have hg1_inr : IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0 := by
    dsimp only [g₁]; rw [isQueryBoundP_map_iff_local]; exact (hSyntQ T_exec T_exec).1
  have hg12_bind_eq : (g₁ >>= g₂) =
      ((evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T_exec res.2 []) >>=
        fun res2 => pure (decodeOrDefault false res2.1)) := by
    dsimp only [g₁, g₂]; rw [bind_map_left]; simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
  have hg12_inr : IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inr _)) (qs k) := by
    rw [hg12_bind_eq]; exact isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (m := 0) (hSyntQ T_exec T_exec).2.1 fun _ _ => by simp) (Nat.add_zero _).le
  have hg12_inl : IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inl _)) c_pref := by
    rw [hg12_bind_eq]; exact isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (m := 0) (hSyntQ T_exec T_exec).2.2 fun _ _ => by simp) (Nat.add_zero _).le
  have hg2_inr : ∀ o ∈ support g₁, IsQueryBoundP (g₂ o) (fun q => q matches .inr (.inr _)) (qs k) :=
    fun o ho => isQueryBoundP_of_bind_right_mem_support_local g₁ g₂ _ ho hg12_inr
  have hMQ_ram : ∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k) := fun o _ =>
    isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp at hq ⊢) (isQueryBoundP_abortOnCap_self (fun _ => true) (qs k) false _)
  have hFit_ram : ∀ o ∈ support oa_ram, AllGameQueriesFit nIO (A_sm_ram o) := fun o _ =>
    allGameQueriesFit_abortOnCap _ _ false (allGameQueriesFit_abortLongQueries nIO false (A_sm_raw o))
  have hEqAt_ram : ∀ o ∈ support oa_ram, eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns) (A_sm_ram o) (A_sm_raw o) := fun o ho_ram => by
    have hSim1_inr0 := isQueryBoundP_simMPrimAdv_inr ℓ MP (SessGA ℓ) g₁ (m := 0)
      (isQueryBoundP_mono_pred _ (fun q h => by rcases q with _ | (_ | _) <;> simp at h ⊢) hg1_inr)
    have ho_sim1 := support_stageOneAsProbComp_subset_restrictAnsAt (fun _ => nAns) _
      (isQueryBoundP_mono_pred _ (fun q h => by rcases q with _ | _ <;> simp at h ⊢) hSim1_inr0) ho_ram
    rw [simulateQ_restrictAnsAt_simMPrimAdv ℓ MP (SessGA ℓ) (fun _ => nAns) hMp g₁] at ho_sim1
    have ho_ans1 : o ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansChal g₁ := support_simulateQ_subset _ _ ho_sim1
    have ho_g1 : o ∈ support g₁ := support_simulateQ_subset _ _ ho_ans1
    dsimp only [g₁, supportAnsAt] at ho_ans1; rw [simulateQ_map, support_map, Set.mem_image] at ho_ans1
    obtain ⟨res₁, hres₁, hresEq⟩ := ho_ans1; have ho2_eq : o.2 = res₁.2 := by rw [← hresEq]
    obtain ⟨t₁, q₁, w₁, -, T₂, c₂, W₂, hT2_le, -, -, -, hHaltsP2, hCanonP2⟩ :=
      evalRAMPhase_supportAnsAt_of_haltsTimedWords hHaltsP1 res₁ hres₁
    rw [← ho2_eq] at hHaltsP2 hCanonP2
    let g₂_T₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
      (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ o.2 []) >>=
        fun out => pure (decodeOrDefault false out)
    have hg2_eqAt : eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansChal g₂_T₂ (g₂ o) := by
      have hPhaseEq := evalRAMPhase_eqOnAnsAt_of_halts_le (by omega : T₂ ≤ T_exec) hHaltsP2
      unfold eqOnAnsAt at hPhaseEq ⊢; dsimp only [g₂_T₂, g₂]
      rw [simulateQ_bind, simulateQ_bind, simulateQ_map, simulateQ_map, hPhaseEq]
    have hRaw_eqAt := eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt ℓ MP (SessGA ℓ) (fun _ => nAns) hMp hg2_eqAt
    have hNoLong_raw : IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) (ShortAnsAt (SessGA ℓ) (fun _ => nAns))) (A_sm_raw o))
        (fun q => liftPred (spec := SessGA ℓ) (fun t : (SessGA ℓ).Domain => decide (nIO < (BitCodec.encode t).length)) q = true) 0 := by
      change IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) (fun _ => nAns)) (A_sm_raw o)) _ 0
      unfold eqOnAnsAt at hRaw_eqAt; rw [← hRaw_eqAt]; exact allQueriesFit_of_canonQueriesWhere_sess hw0 MP hMp hCanonP2
    have hEqLong := eqOnAnsPred_abortLongQueries_of_noLong _ nIO false (A_sm_raw o) hNoLong_raw
    have hRawQ : IsQueryBoundP (A_sm_raw o) (fun q => liftPred (spec := SessGA ℓ) (fun _ => true) q = true) (qs k) :=
      isQueryBoundP_mono_pred _ (fun q h => by rcases q with _ | _ <;> simp at h ⊢)
        (isQueryBoundP_simMPrimAdv_inr ℓ MP (SessGA ℓ) (g₂ o) (m := qs k)
          (isQueryBoundP_mono_pred _ (fun q h => by rcases q with _ | (_ | _) <;> simp at h ⊢) (hg2_inr o ho_g1)))
    have hLongQ : IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) (ShortAnsAt (SessGA ℓ) (fun _ => nAns))) (abortLongQueries nIO false (A_sm_raw o)))
        (fun q => liftPred (spec := SessGA ℓ) (fun _ => true) q = true) (qs k) := by
      unfold eqOnAnsPred at hEqLong; rw [hEqLong]; exact isQueryBoundP_restrictAnsPred_pres _ (fun _ => true) (A_sm_raw o) hRawQ
    exact (eqOnAnsPred_abortOnCap_of_isQueryBoundP _ (fun _ => true) (qs k) false _ hLongQ).trans hEqLong
  refine ⟨RAMSnapshot r, oa_ram, A_sm_ram,
    ⟨hMQ_ram, hFit_ram, r, T_exec, c_exec, W_mp, p₁, p₂, id, Sp, hDescP, hTExecSlack, hcExecLe,
      hWordsP1, hHaltsP1, hCanonP1, hSyntQ, ctx₀, g₁, g₂, hg1_inr, hg2_inr, hg12_inl,
      by unfold eqOnAnsAt; rw [Prod.map_id, id_map], EvalDistEq.refl _, fun _ _ => rfl, hEqAt_ram⟩, ?_⟩
  let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
    Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
      3 qep (configRefuseEarlyBobCorr decT encT) X
  let oa_rs := stageOneAsProbComp ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1 (fun _ => B_A) () qTot false)
  let oa_raw := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
  let oa_cap := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_cap)
  have hNE_sess : ∀ q : (SessG ℓ).Domain, ∃ a, SessHonestAns ℓ q a := fun q => ⟨sessNoneDflt ℓ q, sessNoneDflt_honest ℓ q⟩
  have hMQ_dsl := (Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound.sessionTracked_bias_le_redsHalted
    (Pt := Pt) S ℓ P C K qep decT encT hP.toWellFormedPrimitivesδ b qStart qs B_A
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound.targetAdvPerInstanceBounded_of_bh hBh)).2.1
  have hMQ_rs : ∀ o₂ ∈ support oa_rs, MakesAtMostQueries ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2 o₂.2 flip qTot false) (qs k) := fun o₂ ho₂ => by
    have ho_dsl : o₂ ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)) := by
      rwa [← support_stageOne_reSampR2 w hw0 (Re.prefixRed k) (fun _ => B_A) () qTot false]
    exact (isQueryBoundP_eval2_reSampR2_iff (e2eSessionReSampFn ℓ Pt w hw0)
      (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampR_deq w hw0)
      (fun _ _ => by dsimp only [CryptoVerification.E2E.Costed.e2eSessionTargetIface]; simp)
      (fun u => by
        change (liftM ((unifSpec + SessG ℓ).query (.inl u)) : OracleComp (unifSpec + SessG ℓ) _).IsQueryBoundP (· matches Sum.inr _) 0
        rw [isQueryBoundP_query_iff]; intro h; simp at h)
      (Re.prefixRed k) o₂.2 flip qTot false (qs k)).mpr (hMQ_dsl k hk o₂ ho_dsl flip)
  obtain ⟨J_comp, hJ_comp1, hJ_comp2, hJ_comp_supp⟩ := hReSampCoup B_A hBh hFitIO flip
  have hDeq1 : (oa_rs >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2 o.2 flip qTot false)) =ᵈ
      (oa_raw >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip)) :=
    deq_bind_of_joint J_comp hJ_comp1 hJ_comp2 _ _ fun p hp => by
      obtain ⟨hCtx, hDeqP⟩ := hJ_comp_supp p hp
      rcases p with ⟨⟨⟨idA₁, idB₁, s₁⟩, st₁⟩, ⟨⟨idA₂, idB₂, s₂⟩, st₂⟩⟩
      rcases Prod.mk.inj hCtx with ⟨rfl, hCtx'⟩; rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
      have hMQ1 := hMQ_rs _ (by
        dsimp only [oa_rs, Re, qTot, qDR, qInst]; rw [← OracleComp.support_eq_of_evalDistEq hJ_comp1, support_map]
        exact ⟨(((idA₁, idB₁, s₁), st₁), ((idA₁, idB₁, s₁), st₂)), hp, rfl⟩)
      have hMQ1_lift : IsQueryBoundP ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2 st₁ flip qTot false)
          (fun q => liftPred (spec := SessG ℓ) (fun _ => true) q = true) (qs k) :=
        isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp at hq ⊢) hMQ1
      have hHon2 : (simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ))
          (prefixStage2 (S := S) MP_args w qTot c R st₂ flip)).IsQueryBoundP (fun q => q matches .inr _) (qs k) :=
        isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp at hq ⊢)
          (isQueryBoundP_restrictAnsPred_of_deqOnAnsPred hNE_sess hDeqP hMQ1_lift)
      exact (gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ C K idA₁ idB₁ qep (qs k) (hq32 k hk) s₁ decT encT _ _ hMQ1 hHon2 hDeqP).map Prod.fst
  have hqk_le_qTot : qs k ≤ qTot := by
    have := Finset.single_le_sum (f := qs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk); dsimp only [qTot, qDR]; omega
  have hDeq2 : (oa_raw >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip)) =ᵈ
      (oa_cap >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip)) :=
    prefixStage_runTrack_deq_of_deqOnAnsPred S ℓ MP_args qep w qTot (qs k) c nIO counts R flip
      hPt512 hP hSpqr (hq32 k hk) hqk_le_qTot hHonestR hAdvA hAdvCap
      ⟨fun j => isQueryBoundP_mono_nat (hCapsA.1 j) (by fin_cases j <;> [exact le_rfl; exact Nat.min_le_right _ _]),
       fun p hp j => isQueryBoundP_mono_nat (hCapsA.2 p hp flip j) (by fin_cases j <;> [exact le_rfl; exact Nat.min_le_right _ _])⟩
      ⟨fun j => isQueryBoundP_mono_nat (hCapsCap.1 j) (by fin_cases j <;> [exact le_rfl; exact Nat.min_le_right _ _]),
       fun p hp j => isQueryBoundP_mono_nat (hCapsCap.2 p hp flip j) (by fin_cases j <;> [exact le_rfl; exact Nat.min_le_right _ _])⟩ hDeqACap
  have hHonImp : ∀ (smq : (SessG ℓ).Domain) (a : (SessG ℓ).Range smq), SessHonestAns ℓ smq a → ShortAnsAt (SessG ℓ) (fun _ => nAns) smq a :=
    fun smq a ⟨hSh, _⟩ => by
      have hTightLe : bhAnsBudgetTight S ℓ (.inr ⟨0, smq⟩) ≤ nAns := bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n (.inr ⟨0, smq⟩)
      have hEq := ModelSessLeafLink.sessHonestAnsBudget_eq_bhAnsBudgetTight S ℓ 0 smq
      unfold ShortAnsAt at hSh ⊢; dsimp only [nAns] at hTightLe hSh ⊢; omega
  have hDeq3 : (oa_cap >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip)) =ᵈ
      (oa_ram >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_ram o)) :=
    deq_bind_of_joint J_lk hJ_lk1 hJ_lk2 _ _ fun z hz => by
      obtain ⟨hCtx, hDeqZ⟩ := hJ_lk_supp z hz
      rcases z with ⟨⟨⟨idA₁, idB₁, s₁⟩, st₁⟩, ⟨⟨idA₂, idB₂, s₂⟩, st₂⟩⟩
      rcases Prod.mk.inj hCtx with ⟨rfl, hCtx'⟩; rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
      have hz2 : ((idA₁, idB₁, s₁), st₂) ∈ support oa_ram := by
        rw [← OracleComp.support_eq_of_evalDistEq hJ_lk2, support_map, Set.mem_image]
        exact ⟨(((idA₁, idB₁, s₁), st₁), ((idA₁, idB₁, s₁), st₂)), hz, rfl⟩
      have hMQ_z := hMQ_ram _ hz2
      have hDeq_ram_pref : deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
          (A_sm_ram ((idA₁, idB₁, s₁), st₂)) (prefixStage2 (S := S) MP_args w qTot c R st₁ flip) :=
        (deqOnAnsPred.of_eqOnAnsPred (eqOnAnsPred_of_eqOnAnsAt_imp hHonImp (hEqAt_ram _ hz2))).trans hDeqZ.symm
      have hMQ_z_lift : IsQueryBoundP (A_sm_ram ((idA₁, idB₁, s₁), st₂))
          (fun q => liftPred (spec := SessG ℓ) (fun _ => true) q = true) (qs k) :=
        isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp at hq ⊢) hMQ_z
      have hHon_pref : (simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ))
          (prefixStage2 (S := S) MP_args w qTot c R st₁ flip)).IsQueryBoundP (fun q => q matches .inr _) (qs k) :=
        isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp at hq ⊢)
          (isQueryBoundP_restrictAnsPred_of_deqOnAnsPred hNE_sess hDeq_ram_pref hMQ_z_lift)
      exact ((gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ C K idA₁ idB₁ qep (qs k) (hq32 k hk) s₁ decT encT _ _ hMQ_z hHon_pref hDeq_ram_pref).map Prod.fst).symm
  exact hDeq1.trans (hDeq2.trans hDeq3)

/-- **Master `PrefixSessMPrimLinkerWordsFrom` assembly from `PrefLink2ExecSoundWords`.** -/
theorem prefixSessMPrimLinkerWordsFrom_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {k_tb k_c k_b D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (hk_tb : 20 + k_c ≤ k_tb) (hExec : PrefLink2ExecSoundWords (Pt := Pt) k_c k_b D_comp S ℓ) :
    PrefixSessMPrimLinkerWordsFrom (Pt := Pt) k_tb k_c k_b D_comp S ℓ :=
  prefixSessMPrimLinkerWordsFromGen_of_exec (fun R => 250 * R.descBits + 2 ^ 21 ≤ D_comp) hk_tb hExec.exec_link_words

/-- **Linear-relocation `PrefixSessMPrimLinkerWordsFromLinear` assembly from
`PrefLink2ExecSoundWordsLinear`.** -/
theorem prefixSessMPrimLinkerWordsFromLinear_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {k_tb k_c k_b D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (hk_tb : 20 + k_c ≤ k_tb) (hExec : PrefLink2ExecSoundWordsLinear (Pt := Pt) k_c k_b D_comp S ℓ) :
    PrefixSessMPrimLinkerWordsFromLinear (Pt := Pt) k_tb k_c k_b D_comp S ℓ :=
  prefixSessMPrimLinkerWordsFromGen_of_exec (fun R => PrefRelocLinearOK R D_comp) hk_tb hExec.exec_link_words

/-- **Linear-relocation `PrefixSessMPrimLinkerWordsAtLinear` assembly against
`AbstractBridge.BhMPrimOrGameRAMWithin` (`640 * c_B_exec`).** -/
theorem prefixSessMPrimLinkerWordsAtLinear_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {k_c k_b D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (hk_c : 20 + k_c ≤ 640) (hExec : PrefLink2ExecSoundWordsLinear (Pt := Pt) k_c k_b D_comp S ℓ) :
    PrefixSessMPrimLinkerWordsAtLinear (Pt := Pt) k_c k_b D_comp S ℓ :=
  fun hComp hLaw hPt hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n T_B D_B_in c_B hWin hnMin hW hFitsDB B_A hBh hFitIO hBhRAM k hk flip =>
  prefixSessMPrimLinkerWordsFromGen_of_exec (fun R => PrefRelocLinearOK R D_comp)
    (k_tb := 640) hk_c hExec.exec_link_words
    hComp hLaw hPt hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n T_B D_B_in c_B hWin hnMin hW hFitsDB
    B_A hBh hFitIO (bhMPrimOrGameRAMWithin_to_at640 hBhRAM) k hk flip

/-- **Linear-relocation `PrefixSessMPrimLinkerSlackLinear` (`k_c = 600`, `k_b = 20000`) assembly
from `PrefLink2ExecSoundWordsLinear 600 20000`.** -/
theorem prefixSessMPrimLinkerSlackLinear_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (hExec : PrefLink2ExecSoundWordsLinear (Pt := Pt) 600 20000 D_comp S ℓ) :
    PrefixSessMPrimLinkerSlackLinear (Pt := Pt) D_comp S ℓ :=
  prefixSessMPrimLinkerWordsAtLinear_of_exec (by decide : 20 + 600 ≤ 640) hExec

/-- **Master `PrefixSessMPrimLinkerWordsAt` assembly against `AbstractBridge.BhMPrimOrGameRAMWithin`
(`640 * c_B_exec`).** -/
theorem prefixSessMPrimLinkerWordsAt_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {k_c k_b D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (hk_c : 20 + k_c ≤ 640) (hExec : PrefLink2ExecSoundWords (Pt := Pt) k_c k_b D_comp S ℓ) :
    PrefixSessMPrimLinkerWordsAt (Pt := Pt) k_c k_b D_comp S ℓ :=
  fun hComp hLaw hPt hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n T_B D_B_in c_B hWin hnMin hW hFitsDB B_A hBh hFitIO hBhRAM k hk flip =>
  prefixSessMPrimLinkerWordsFromGen_of_exec (fun R => 250 * R.descBits + 2 ^ 21 ≤ D_comp)
    (k_tb := 640) hk_c hExec.exec_link_words
    hComp hLaw hPt hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n T_B D_B_in c_B hWin hnMin hW hFitsDB
    B_A hBh hFitIO (bhMPrimOrGameRAMWithin_to_at640 hBhRAM) k hk flip

/-- **Master `PrefixSessMPrimLinkerSlack` (`k_c = 600`, `k_b = 20000`) assembly from
`PrefLink2ExecSoundWords 600 20000`.** -/
theorem prefixSessMPrimLinkerSlack_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (hExec : PrefLink2ExecSoundWords (Pt := Pt) 600 20000 D_comp S ℓ) :
    PrefixSessMPrimLinkerSlack (Pt := Pt) D_comp S ℓ :=
  prefixSessMPrimLinkerWordsAt_of_exec (by decide : 20 + 600 ≤ 640) hExec

/-- **Pure-game (`c_B = 0`, Lemma 3) `(600, 20000)` slack linker assembly from
`PrefLink2ExecSoundWords 600 20000`.** -/
theorem prefixSessMPrimLinkerPureGameSlack_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (hExec : PrefLink2ExecSoundWords (Pt := Pt) 600 20000 D_comp S ℓ) :
    PrefixSessMPrimLinkerPureGameSlack (Pt := Pt) D_comp S ℓ :=
  fun hComp hLaw hPt hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n T_B D_B_in hWin hnMin hW hFitsDB B_A hBh hFitIO hBhRAM k hk flip =>
  prefixSessMPrimLinkerWordsFromGen_of_exec (fun R => 250 * R.descBits + 2 ^ 21 ≤ D_comp)
    (k_tb := 620) (le_refl 620) hExec.exec_link_words
    hComp hLaw hPt hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n T_B D_B_in 0 hWin hnMin hW hFitsDB
    B_A hBh hFitIO (bhMPrimOrGameRAMWithin_c0_to_at 620 rfl hBhRAM) k hk flip

end Section3_WordsCombinatorsAndLinker

end Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
