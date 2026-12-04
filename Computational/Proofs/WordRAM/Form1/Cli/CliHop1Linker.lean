/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import supportHonest, liftPred, clsPredTwoSum
import Computational.Proofs.LibsignalCli.CliKemFailCoupling
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MainHaltedOnline
import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
# Hop-1 Native Word-RAM CLI Adapter Linker (`CliHop1Linker`, A2)

Untrusted, proofs only (`Computational/Proofs/`). Links any bank-`0` (`< 2 ^ (w - 4)`) native
word-RAM CLI adversary `A` (`GameAdvRAMWithinAns (BhCliGA S ℓ) w n nAns T_A qTot D_A`) with a
compiled `w = 64`-safe Hop-1 CLI adapter transducer `R` (`CompiledCliHop1ForNative S ℓ`) in bank `1`
(`< 2 * 2 ^ (w - 4) < 3 * 2 ^ (w - 4)`), producing `B_A := cliDslBA_hop1 S ℓ b qStart A` inside
SC5's `BhMPrimOrGameRAMWithin.withMPrim` at `bhAnsBudgetTight S ℓ` and `D_step1 = 2 ^ 51`:

1. **DSL coupling & query-fit conjuncts 1–4 (`§1`):**
   `TargetAdvPerInstanceBounded`, `CliHaltedPointwiseCoupled`, `AllGameQueriesFit nIO`, and
   `AllBhKiQueriesFit S ℓ n` on `B_A := cliDslBA_hop1 S ℓ b qStart A`.
2. **`LawfulBitCodec (BhCliGA S ℓ).Domain`, `ShortAnsNonemptyAt`, 9-instruction `bhCliFallbackCode`,
   `LayoutOK`, and `ramProgramBits` arithmetic (`§2`):**
   discharges all static side conditions of `Link1Params` (`mode := .twoSum`, `n_q := 2 ^ w - 1`)
   and proves `ramProgramBits P_lk.prog + 1 ≤ ramLinkFactor * D_A + 2 ^ 51` + `(T_B_exec, W_B_exec)`
   slack inside `cliTimeAdapted`.
3. **Cumulative `MPrimGA` word budget (`RAMPhaseMPrimWordsAt`, `W_B_exec := 4096 * c_B_exec`, `§3`):**
   combines `wellFormedCapProg_cfgQueryBudget (P_lk.wf_cap ...)` at class `0` (`MPrimGA`) with
   `hop1QBufOK S ℓ nIO` (`rawLen ≤ 1024`, `mprimAnsBudget ℓ mq ≤ 2 ^ 17`).
4. **Canonical query-buffer propagation (`RAMPhaseCanonQueriesWhere`, `§4`):**
   uses `DetNonQuery` + `detNonQuery_of_halt_probe` across `bootAndAbortSeg`, `qPreSeg`, `qPostSeg`,
   `boolLoadAtBankCode`, `compileAdvUnit`, and `relocProg` (`mode := .twoSum`).
5. **`simMPrimAdv` `deqOnAnsPred` bridge & `cliHop1AdapterMPrimLink_of_compiled` (`§5`):**
   proves `CompiledCliHop1ForNative S ℓ → CliHop1AdapterMPrimLink (2 ^ 51) S ℓ`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinAns LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesAt
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK
  RAMWordWindow ShortAnsAt TargetRAMWithin ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM
  evalRAMPhase linkOverhead natFieldBits packBits ramCanonQueriesAt ramCanonQueriesWhere
  ramInstrBits ramInstrPreCost ramLinkFactor ramLoad ramProgramBits ramQueryIOK ramRunHaltsAt
  ramRunPhase ramStep ramStepWithin ramTime ramTime0 ramTimeK restrictAnsAt specAnsAt stepFuel
  supportAnsAt unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (AllGameQueriesFit)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KemDeltaCorrect KeyIndQuery KeyIndResponse
  KeyIndState Primitives QueryBudget Setup keyIndSpec pqxdhKeyIndImpl1KeyReal)
open _root_.SignalPqxdh.Security (kemDecapsFailureTerm)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded pqxdhAddrBudget)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.SM (ConfigR deliverR injectR)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (CliRun CliSpecPqxdh realPEParams)
open CryptoVerification.E2E (BHDRCtlQuery Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  L_bh SampledSessionKey UnreachedPqxdhPrimitives bhAdapterCostBudget bhAdapterCostBudgetByKind
  bhDecodePreKeyMsgE bhE2ECostBudget bhE2ECostBudgetByKindN bhE2EDrvInstClean bhE2EInstIkACorr
  bhIsBobRecvSMQuery bhKindCounts bhQueryKind bhTargetGameSpec cliCoinsTape? cliGameAdversaryReassoc
  cliGameDrSpec cliGameSmSpec cliPqxdhExpFlagged deliverRM injectRM liftStateT modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle
  cliAdapterStepCostMin cliAddrBudget cliModelPrimsA cliTimeAdapted cliWireMin
  modelAddrBudget mprimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound
  sessionTimeH simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG adapterWire)
open Computational.Proofs.LibsignalCli.CliKemFailCoupling (exists_cliKemFail_e2eCoinLogged_bound)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_commutes x25519Dh_zero x25519EncT_ne_dummyKey x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded kemFailCoreTracker
  validSessionHaltTracker_kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhE2EExpWithKiSessionTracked)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
  (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_nat lawfulBitCodec_prod
  lawfulBitCodec_sum)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt modelPrims_spqrOutBounded
  mprim_shortAnsAt shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff
  shortAns_cliDrSigma_iff shortAns_modelDrSigma_iff)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (CliHop1AdapterMPrimLink
  x25519Pt_encode_le_512)
open Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh (CliHaltedPointwiseCoupled)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (AllKiQueriesFit cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds
  cliE2EExpWithKiCoinLogged_cliDslBA_hop1_eq_L_bh)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  BhAnsWordWFSat BhMPrimOrGameRAMWithin RAMComputesWithinCanonWordsWhere RAMPhaseMPrimWordsAt
  bhAnsBudgetTight deqOnAnsPred eqOnAnsPred ramMPrimWordsAt restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_libsignalMsgPublicPart
  lawful_party lawful_publicKey)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt ProgAt.split_append
  binTreeAux liftPred natFieldBits_le_of_lt_pow ramExec ramExec_det_halt
  ramExec_eq_none_of_le ramExec_step ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapCfgB CapCfgInv CapInertInstr CapMode
  IsRelocPreservedReg ModeSpec PhaseRel RAMDataFits ShortAnsNonemptyAt StreamAppendRegs
  ValidCapTarget WellFormedCapProg activeCapSum activeCapSum_congr capLeafCode capReg
  capReg_injective capReg_ne_fR capReg_ne_other_sys clsPredTwoSum concatPackToACode
  concatPackToACode_exec concatPackToACode_length constBootHeader constBootHeader_exec
  constBootHeader_length exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false
  exec_branch_lt_true exec_const exec_copy exec_jump exec_load exec_store fA fR fR_injective
  fits_min_two_pow_sub_one isQueryBoundP_map_iff isRelocPreservedReg_sys leafBitTag leafOff
  linkRegs modeCapTotal modeNumClasses modeSpec_twoSum not_isProtectedCapReg_sys packBits_length
  packBits_mem_lt packBits_nil queryAddrPre queryAddrPre_exec queryAddrPre_length
  queryDispatchCode queryDispatchCode_length queryDispatchLen queryDispatch_tree_exec
  ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin ramLoadAtBankCode
  ramLoadAtBankCode_exec regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2 regCap3
  regCur regOne regOutLen regOutPtr regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  relocHaltCode relocHaltCode_exec relocInstr relocInstrLen relocOff relocOff_succ_of_lt
  relocOff_zero relocProg relocProg_progAt relocQueryCode relocTarget streamAppendCode
  streamAppendCode_exec streamAppendCode_length supportAnsAt_subset_support sysReg sysReg_ne
  sysReg_ne_fR unpackWords_bank_eq unpackWords_congr unpackWords_getElem unpackWords_length
  wellFormedCapProg_cfgQueryBudget wordsFor_mono wordsFor_zero writeWords_bank_eq writeWords_cons
  writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (FallbackSpec Link1Params
  boolLoadAtBankCode boolLoadAtBankCode_exec boolLoadAtBankCode_length embA1 embA1_injective
  embA1_ne_regAbortPtr fR_ne_embA1 fR_ne_regAbortPtr isQueryBoundP_ramExec_of_oa
  isRelocPreservedReg_embA1 isRelocPreservedReg_regAbortLen isRelocPreservedReg_regAbortPtr
  np_ramRunHaltsAt_iff np_ramRunHaltsAt_of_phaseSupport ramCanonQueriesAt_at_query_local
  ramCanonQueriesAt_step_det ramCanonQueriesAt_step_rand randStep_mem_eq regAbortLen regAbortPtr
  restrictHonest specHonest supportHonest sysReg_ne_embA1 sysReg_ne_regAbortPtr
  tl2_ramRunHaltsAt_bounds tl2_ramRunHaltsAt_iff unpackWords_writeWords_packBits
  wordsFor_le_one_of_le wordsFor_one_of_le zeroMemBelow zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt advDispBasePC advDispFuel
  advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux advQuerySitesAux adv_step_classify_at
  compileAdvBodyAux compileAdvBodyAux_getElem compileAdvBodyAux_length compileAdvUnit
  compileHaltStub compileHaltStubs compileHaltStubs_length compileQueryStub compileQueryStubsAux
  compileQueryStubsAux_length copyMemRange copyWordsCode copyWordsCode_exec copyWordsCode_length
  exec_advHaltStub exec_advQueryStub le_two_pow_advDispFuel mapCond ramCanonQueriesAt_at_query)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open SessionPrim (sessPrimImpl)

/-! ## 1. Conjuncts 1–4 of `CliHop1AdapterMPrimLink` on `cliDslBA_hop1` -/

private def toCouplingTrackerLinker {St Msg Coins C Key τ : Type}
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker
      St Msg Coins C Key τ) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker
      St Msg Coins C Key τ where
  init := T.init
  checkSend s₁ P coins tr :=
    let r := T.onSend s₁ P coins tr
    (r.1, r.2.1)
  commitSend s₁ P coins ct tr :=
    (T.onSend s₁ P coins tr).2.2 ct
  onDeliver := T.onDeliver

private theorem validSessionHaltTracker_toCouplingLinker {St Msg Coins C Key τ : Type}
    {badGlobal : List Coins → Bool}
    {T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker
      St Msg Coins C Key τ}
    {TrInv : τ → List Coins → Prop}
    (hT : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.ValidSessionHaltTracker
      badGlobal T TrInv) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.ValidSessionHaltTracker
      badGlobal (toCouplingTrackerLinker T) TrInv :=
  ⟨hT.inv_init, hT.inv_mono, hT.inv_deliver, hT.send_good⟩

private theorem liftM_state_run_lk {τ α : Type} (p : ProbComp α) (tr : τ) :
    (liftM p : StateT τ ProbComp α).run tr = (fun a => (a, tr)) <$> p := by
  show (StateT.lift p).run tr = _; simp [StateT.run_lift, map_eq_bind_pure_comp]

private theorem liftStateT_run_state_lk {σ τ α : Type} (m : StateT σ ProbComp α) (s : σ)
    (tr : τ) :
    ((liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (fun x => (x, tr)) <$> m.run s :=
  liftM_state_run_lk (m.run s) tr

private theorem rawState_run_lk {τ α : Type} (f : τ → ProbComp (α × τ)) (tr : τ) :
    StateT.run f tr = f tr := rfl

private theorem raw_set_bind_lk {τ β : Type} (x : τ) (f : PUnit → StateT τ ProbComp β)
    (tr : τ) : (set x >>= f) tr = (f ()).run x := rfl

private theorem raw_pure_apply_lk {τ α : Type} (a : α) (tr : τ) :
    (pure a : StateT τ ProbComp α) tr = pure (a, tr) := rfl

private theorem deliverRM_track_eq_lk {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party × C) :
    deliverRM (Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState
      (τ := τ) sm) cfg q = liftStateT (deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_lk]
  unfold deliverRM deliverR Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
  cases s.inTransit P.other c with
  | none => simp
  | some _ =>
    dsimp only
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_lk, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext rc
    rcases hrecv : sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩ <;>
      dsimp only <;>
      (try split_ifs) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, Function.comp_apply, pure_bind]

private theorem injectRM_track_eq_lk {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    injectRM (Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState
      (τ := τ) sm) Δ qep cfg = fun q => liftStateT (injectR sm Δ qep cfg q) := by
  funext ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_lk]
  unfold injectRM injectR Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_lift, liftM_state_run_lk, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    congr 1; funext rc
    rcases hrecv : sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩ <;>
      dsimp only <;>
      (try split_ifs) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, Function.comp_apply, pure_bind]
  · simp [StateT.run_pure, map_eq_bind_pure_comp]

private theorem bhE2EExpWithKiSessionTracked_coupling_eq_lk {τ : Type} {ℓ : ℕ}
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EExpWithKiSessionTracked
        (toCouplingTrackerLinker T) secb S P ki C K qep decT encT B =
      bhE2EExpWithKiSessionTracked T secb S P ki C K qep decT encT B := by
  have hTr : ∀ {RCoins}
      (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
      (Δ : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes),
      Computational.Proofs.LibsignalCli.MainHaltedCoupling.transmitRSessionTracked
        (toCouplingTrackerLinker T) sm Δ qep cfg =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked T sm Δ qep cfg := by
    intro RCoins sm Δ cfg
    rcases T with ⟨init, onSend, onDeliver⟩
    funext ⟨P, m, r⟩; funext s tr
    unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.transmitRSessionTracked
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked
      toCouplingTrackerLinker
    dsimp only
    change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_lk,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext ⟨coins, bad⟩
    rcases hep : s.epMgmt Δ qep P bad with _ | s₁ <;> dsimp only
    cases hbad : (onSend s₁ P coins tr).1 <;>
      (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, hbad, ↓reduceIte]
       simp [hbad, raw_set_bind_lk, raw_pure_apply_lk, rawState_run_lk,
          StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
          map_eq_bind_pure_comp, bind_assoc])
  have hCh : ∀ {RCoins}
      (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
      (Δ : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes),
      Computational.Proofs.LibsignalCli.MainHaltedCoupling.challRSessionTracked
        (toCouplingTrackerLinker T) sm Δ qep cfg =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked T sm Δ qep cfg := by
    intro RCoins sm Δ cfg
    rcases T with ⟨init, onSend, onDeliver⟩
    funext ⟨P, m₀, m₁, r⟩; funext s tr
    unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.challRSessionTracked
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked
      toCouplingTrackerLinker
    dsimp only
    change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_lk,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext ⟨coins, bad⟩
    rcases hep : s.epMgmt Δ qep P bad with _ | s₁ <;> dsimp only
    cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases hbad : (onSend s₁ P coins tr).1 <;>
      (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, hbad, ↓reduceIte]
       simp [hbad, raw_set_bind_lk, raw_pure_apply_lk, rawState_run_lk,
          StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
          map_eq_bind_pure_comp, bind_assoc])
  have hDl : ∀ {RCoins} [SampleableType RCoins]
      (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
      (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes),
      Computational.Proofs.LibsignalCli.MainHaltedCoupling.deliverRSessionTracked
        (toCouplingTrackerLinker T) sm cfg =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked T sm cfg := by
    intro RCoins _ sm cfg
    funext ⟨P, c⟩
    unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.deliverRSessionTracked
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked
    simp only [deliverRM_track_eq_lk]
    ext s tr
    simp only [toCouplingTrackerLinker, StateT.run_bind, StateT.run_get, StateT.run_lift,
      StateT.run_set, StateT.run_pure, liftStateT_run_state_lk, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    simp [rawState_run_lk]
  have hOr : ∀ {RCoins} [SampleableType RCoins]
      (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
      (Δ : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes),
      Computational.Proofs.LibsignalCli.MainHaltedCoupling.oracleImplRSessionTracked
        (toCouplingTrackerLinker T) sm Δ qep cfg =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.oracleImplRSessionTracked T sm Δ qep cfg := by
    intro RCoins _ sm Δ cfg
    unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.oracleImplRSessionTracked
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.oracleImplRSessionTracked
    rw [hTr, hCh, hDl, injectRM_track_eq_lk]
  have hDrv : Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EDrvImplWithSessionTracked
      (toCouplingTrackerLinker T) P ki C K qep decT encT =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhE2EDrvImplWithSessionTracked
        T P ki C K qep decT encT := by
    funext q
    rcases q with _ | ((_ | _) | ⟨i, sq⟩)
    · rfl
    · rfl
    · rfl
    · dsimp only [Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EDrvImplWithSessionTracked,
        Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhE2EDrvImplWithSessionTracked]
      congr 1; funext σH
      unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EStepLocalSmSessionTracked
        Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhE2EStepLocalSmSessionTracked
      dsimp only
      by_cases hClean : (!bhE2EDrvInstClean σH.1 i) = true
      · simp only [hClean, ↓reduceIte]
      · simp only [hClean, Bool.false_eq_true, ↓reduceIte]
        cases σH.1.insts[i]? with
        | none => rfl
        | some d =>
          cases σH.1.instMeta[i]? with
          | none => rfl
          | some im =>
            dsimp only
            by_cases hEarly : (!im.bobAccepted && bhIsBobRecvSMQuery sq &&
                bhE2EInstIkACorr σH.1 d) = true
            · simp only [hEarly, ↓reduceIte]
            · simp only [hEarly, Bool.false_eq_true, ↓reduceIte]
              cases d.gs with
              | none => rfl
              | some _ =>
                have hInit : (toCouplingTrackerLinker T).init = T.init := rfl
                simp only [hInit, hOr]
                rcases sq with (((_ | _) | ⟨pD, cD⟩) | ⟨pI, cI⟩) | _
                · rfl
                · rfl
                · cases pD <;> dsimp only [Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhDecodeSmWireQuery]
                  · cases (bhDecodePreKeyMsgE cD).isSome <;> rfl
                  · cases im.bobAccepted <;>
                      (cases bhDecodePreKeyMsgE cD with
                       | none => rfl
                       | some _ => dsimp only; first | rfl | (split_ifs <;> rfl))
                · cases pI <;> dsimp only [Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhDecodeSmWireQuery]
                  · cases (bhDecodePreKeyMsgE cI).isSome <;> rfl
                  · cases im.bobAccepted
                    · rfl
                    · cases bhDecodePreKeyMsgE cI with
                      | none => rfl
                      | some _ => dsimp only; first | rfl | (split_ifs <;> rfl)
                · rfl
  unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EExpWithKiSessionTracked
    bhE2EExpWithKiSessionTracked
  rw [hDrv]

private theorem prEvent_eq_evalDist_singleton_lk (p : ProbComp Bool) (v : Bool) :
    Pr{let b ← p}[b = v] = 𝒟[p] {v} :=
  prEvent_eq_evalDist_singleton p v

/-- `cliDslBA_hop1 S ℓ b qStart A` satisfies `CliHaltedPointwiseCoupled` under
`CliGameAdversaryPerInstanceBounded A b qStart qs`. -/
theorem cliHaltedPointwiseCoupled_cliDslBA_hop1 (S : Setup) (ℓ : ℕ)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliHaltedPointwiseCoupled S ℓ X qep A (cliDslBA_hop1 S ℓ b qStart A) := by
  intro run₀ hCli₀ δ_kem hKemBin
  let Wp := realPEParams
  let B_A := cliDslBA_hop1 S ℓ b qStart A
  let B_Lbh := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
    (fun _ => cliGameAdversaryReassoc A) ()
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := Wp.Q.K) rfl
  have hD : ∀ k x, Wp.C.D k (Wp.C.E k x) = x := aes256Dec_aes256Enc
  obtain ⟨δ_extra, hδ_le, hCliCoupl⟩ := exists_cliKemFail_e2eCoinLogged_bound S ℓ run₀ X Wp
    hCli₀ hK_tot hP δ_kem hKemBin x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey
    x25519Dh_zero hD b qStart qs hq32 A hA
  refine ⟨δ_extra, hδ_le, fun v => ?_⟩
  have hEqAd :
      Computational.Proofs.LibsignalCli.MainHaltedCoupling.cliE2EExpWithKiCoinLogged true S
          (modelPrims X Wp) (pqxdhKeyIndImpl1KeyReal S (modelPrims X Wp)) Wp.C Wp.Q.K ℓ qep
          x25519DecT x25519EncT B_A =
        Computational.Proofs.LibsignalCli.CliKemFailCoupling.cliE2EExpWithKiCoinLogged true S
          (modelPrims X Wp) (pqxdhKeyIndImpl1KeyReal S (modelPrims X Wp)) Wp.C Wp.Q.K ℓ qep
          x25519DecT x25519EncT B_Lbh :=
    cliE2EExpWithKiCoinLogged_cliDslBA_hop1_eq_L_bh S (modelPrims X Wp) Wp.C Wp.Q.K ℓ qep
      b qStart qs A hA
  have hOnline :=
    Computational.Proofs.LibsignalCli.MainHaltedOnline.cliE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr
      (Computational.Proofs.LibsignalCli.MainHaltedCoupling.validBadLog_kemFailBadLog Wp.Q.K)
      (validSessionHaltTracker_toCouplingLinker
        (validSessionHaltTracker_kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ)
          (C := Bytes) Wp.C.F Wp.Q.K))
      true S (modelPrims X Wp) (pqxdhKeyIndImpl1KeyReal S (modelPrims X Wp)) Wp.C Wp.Q.K qep
      x25519DecT x25519EncT B_A v
  dsimp only [Computational.Proofs.LibsignalCli.MainHaltedCoupling.kemFailBadLog] at hOnline
  rw [hEqAd, bhE2EExpWithKiSessionTracked_coupling_eq_lk] at hOnline
  rw [prEvent_eq_evalDist_singleton_lk _ v] at hOnline
  exact (hCliCoupl v).trans (add_le_add hOnline le_rfl)

/-- Bridge from `Hop1AdapterList.AllKiQueriesFit` to `Composition.AbstractBridge.AllBhKiQueriesFit`. -/
theorem allBhKiQueriesFit_cliDslBA_hop1 (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllBhKiQueriesFit S ℓ n (cliDslBA_hop1 S ℓ b qStart A) := by
  have hKi := (cliDslBA_hop1_allQueriesFit S ℓ qep n b qStart A hFitA).2.1
  have hConv : ∀ {α : Type} (oa : OracleComp (unifSpec + BhG S ℓ) α),
      AllKiQueriesFit S
        (fun q : (BhG S ℓ).Domain => match q with | .inl (.inl kq) => some kq | _ => none) n oa →
      AllBhKiQueriesFit S ℓ n oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _; trivial
    | query_bind t mx ih =>
        intro h
        rcases t with u | q
        · exact fun v => ih v (h v)
        · rcases q with (kq | cq) | sq
          · exact ⟨h.1, fun v => ih v (h.2 v)⟩
          · exact ⟨trivial, fun v => ih v (h.2 v)⟩
          · exact ⟨trivial, fun v => ih v (h.2 v)⟩
  exact hConv _ hKi

/-! ## 2. `LawfulBitCodec`, `ShortAnsNonemptyAt`, `bhCliFallbackCode`, & Budget Arithmetic -/

/-- `LawfulBitCodec` for `(BhCliGA S ℓ).Domain` (`(KeyIndQuery S ⊕ BHDRCtlQuery S) ⊕ (ℕ × SM)`). -/
theorem lawful_bhCliGA_domain (S : Setup) (ℓ : ℕ) : LawfulBitCodec (BhCliGA S ℓ).Domain := by
  have hKi : LawfulBitCodec (KeyIndQuery S) := lawful_keyIndQuery S
  have hCtl : LawfulBitCodec (BHDRCtlQuery S) := by
    intro q rest
    cases q with
    | startDR sid =>
        have hSid : LawfulBitCodec (SignalPqxdh.SessionId S) :=
          Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_sessionId S
        change Option.map (fun x => (BHDRCtlQuery.startDR x.1, x.2))
          (BitCodec.decode (BitCodec.encode sid ++ rest)) = some (BHDRCtlQuery.startDR sid, rest)
        rw [hSid sid rest]; rfl
  have hSmDom : LawfulBitCodec (cliGameSmSpec ℓ (BitVec 512)).Domain := by
    have := lawful_libsignalMsgPublicPart
    have := lawful_publicKey
    have := lawful_party
    lawful_codec
  exact lawfulBitCodec_sum (lawfulBitCodec_sum hKi hCtl)
    (lawfulBitCodec_prod lawfulBitCodec_nat hSmDom)

private theorem encode_sm_sigma_none {St Msg PQC C : Type}
    [BitCodec St] [BitCodec Msg] [BitCodec PQC] [BitCodec C]
    (sq : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain) :
    ∃ dAns : (_root_.CryptoGames.SM.spec St Msg PQC C).Range sq,
      BitCodec.encode (⟨sq, dAns⟩ :
          Σ q' : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain,
            (_root_.CryptoGames.SM.spec St Msg PQC C).Range q') =
        BitCodec.encode sq ++ [false] := by
  rcases sq with (((q1 | q2) | q3) | q4) | q5
  · refine ⟨none, ?_⟩
    change false :: false :: false :: false :: (BitCodec.encode q1 ++ [false]) =
      (false :: false :: false :: false :: BitCodec.encode q1) ++ [false]
    simp
  · refine ⟨none, ?_⟩
    change false :: false :: false :: true :: (BitCodec.encode q2 ++ [false]) =
      (false :: false :: false :: true :: BitCodec.encode q2) ++ [false]
    simp
  · refine ⟨none, ?_⟩
    change false :: false :: true :: (BitCodec.encode q3 ++ [false]) =
      (false :: false :: true :: BitCodec.encode q3) ++ [false]
    simp
  · refine ⟨none, ?_⟩
    change false :: true :: (BitCodec.encode q4 ++ [false]) =
      (false :: true :: BitCodec.encode q4) ++ [false]
    simp
  · refine ⟨none, ?_⟩
    change true :: (BitCodec.encode q5 ++ [false]) =
      (true :: BitCodec.encode q5) ++ [false]
    simp

private theorem cliModelPrimsA_P (ℓ : ℕ) (P₀ : Primitives) :
    (cliModelPrimsA ℓ P₀).P = P₀ := rfl

private theorem shortAnsNonempty_mprim (ℓ : ℕ) (MP : ModelPrimBundle ℓ X25519Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (mq : (MPrimGA ℓ X25519Pt).Domain) :
    ∃ a, ShortAnsAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) mq a := by
  have hFit := mprim_shortAnsAt ℓ X25519Pt x25519Pt_encode_le_512 MP hP hSpqr
  obtain ⟨a, ha⟩ := ((SignalPqxdh.primImpl MP.P +
    sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
      MP.sP.decT MP.sP.lam) mq).support_nonempty
  exact ⟨a, hFit mq a ha⟩

/-- Nonempty `ShortAnsAt` witness for `MPrimGA ℓ X25519Pt + BhGA S ℓ` at
`ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)`. -/
theorem shortAnsNonemptyAt_hop1 (S : Setup) (ℓ : ℕ) (P₀ : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P₀) (hSpqr : SpqrOutBounded P₀) :
    ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) := by
  intro q
  rcases q with mq | bq
  · obtain ⟨a, ha⟩ := shortAnsNonempty_mprim ℓ (cliModelPrimsA ℓ P₀)
      ((cliModelPrimsA_P ℓ P₀).symm ▸ hP) ((cliModelPrimsA_P ℓ P₀).symm ▸ hSpqr) mq
    refine ⟨a, ?_⟩
    change ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) (.inl mq) a
    exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) mq a).2 ha
  · rcases bq with (kq | cq) | ⟨idx, sq⟩
    · refine ⟨KeyIndResponse.noneResp, ?_⟩
      change ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) (.inr (.inl (.inl kq)))
        KeyIndResponse.noneResp
      rw [shortAnsAt_sum_inr_iff]
      have hNone : BitCodec.encode KeyIndResponse.noneResp = [false, false] := by
        simp [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits]
      unfold ShortAnsAt bhAnsBudgetTight
      change (false :: false :: (BitCodec.encode kq ++ BitCodec.encode KeyIndResponse.noneResp)).length ≤
        (false :: false :: BitCodec.encode kq).length + 2 ^ 17
      rw [hNone, List.length_cons, List.length_cons, List.length_append]
      have hNoneLen : ([false, false] : List Bool).length = 2 := rfl
      rw [hNoneLen]
      change ((BitCodec.encode kq).length + 2) + 1 + 1 ≤
        (false :: false :: BitCodec.encode kq).length + 2 ^ 17
      rw [List.length_cons, List.length_cons]
      have h2 : (2 : ℕ) ≤ 2 ^ 17 := by decide
      have hEqL : ((BitCodec.encode kq).length + 2) + 1 + 1 =
          ((BitCodec.encode kq).length + 1 + 1) + 2 := by omega
      rw [hEqL]
      exact Nat.add_le_add_left h2 _
    · refine ⟨(none : (BhG S ℓ).Range (.inl (.inr cq))), ?_⟩
      change ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) (.inr (.inl (.inr cq))) none
      rw [shortAnsAt_sum_inr_iff]
      unfold ShortAnsAt bhAnsBudgetTight
      change (false :: true :: (BitCodec.encode cq ++ [false])).length ≤
        (false :: true :: BitCodec.encode cq).length + 2 ^ 17
      have hFLen : ([false] : List Bool).length = 1 := rfl
      rw [List.length_cons, List.length_cons, List.length_append, hFLen,
        List.length_cons, List.length_cons]
      have h1 : (1 : ℕ) ≤ 2 ^ 17 := by decide
      have hEqL : ((BitCodec.encode cq).length + 1) + 1 + 1 =
          ((BitCodec.encode cq).length + 1 + 1) + 1 := by omega
      rw [hEqL]
      exact Nat.add_le_add_left h1 _
    · obtain ⟨dAns, hdAns⟩ := encode_sm_sigma_none sq
      refine ⟨dAns, ?_⟩
      change ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) (.inr (.inr (idx, sq))) dAns
      rw [shortAnsAt_sum_inr_iff]
      have h1 : 1 ≤ bhAnsBudgetTight S ℓ (.inr ⟨idx, sq⟩) := by
        rcases sq with (((_ | _) | _) | _) | _ <;> dsimp only [bhAnsBudgetTight] <;> omega
      unfold ShortAnsAt
      change (true :: (BitCodec.encode idx ++
          BitCodec.encode (⟨sq, dAns⟩ :
            Σ q' : (_root_.CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain,
              (_root_.CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q'))).length ≤
        (true :: (BitCodec.encode idx ++ BitCodec.encode sq)).length +
          bhAnsBudgetTight S ℓ (.inr ⟨idx, sq⟩)
      have hFLen : ([false] : List Bool).length = 1 := rfl
      rw [hdAns, List.length_cons, List.length_append, List.length_append, hFLen,
        List.length_cons, List.length_append]
      omega

/-- `bhAnsBudgetTight S ℓ q ≤ sessionGameAnsBound ℓ qep n` for every `q : (BhG S ℓ).Domain`. -/
theorem bhAnsBudgetTight_le_sessionGameAnsBound (S : Setup) (ℓ qep n : ℕ)
    (q : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ q ≤ sessionGameAnsBound ℓ qep n := by
  unfold sessionGameAnsBound sessionAnsSlack
  rcases q with (kq | cq) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
    (dsimp only [bhAnsBudgetTight]; omega)

/-- `RAMWidthOK` on `16 * cliAddrBudget` implies both `< 2 ^ (w - 4)` bank addressability and
`RAMWidthOK w (16 * ramTime c qTot nIO) nIO`. -/
theorem cliAddrBudget_lt_bank_and_ramWidthOK (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n T_A : ℕ)
    (hwWin : RAMWordWindow w)
    (hwOK : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let c := cliAdapterStepCostMin S ℓ b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    cliAddrBudget S ℓ qep b qStart qs T_A n + nIO + 1 < 2 ^ (w - 4) ∧
    cliTimeAdapted S ℓ qep b qStart qs T_A n ≤ cliAddrBudget S ℓ qep b qStart qs T_A n ∧
    ramTime c qTot nIO ≤ cliAddrBudget S ℓ qep b qStart qs T_A n ∧
    RAMWidthOK w (16 * ramTime c qTot nIO) nIO := by
  intro qDR qTot c nIO
  obtain ⟨hw64, _⟩ := hwWin
  have hPowSplit : 16 * 2 ^ (w - 4) = 2 ^ w := by
    have hEq : w = (w - 4) + 4 := by omega
    (conv_rhs => rw [hEq, Nat.pow_add]); ring
  have hW_lt : (16 * cliAddrBudget S ℓ qep b qStart qs T_A n + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hwOK
    dsimp only [nIO] at hwOK ⊢
    by_cases h0 : (16 * cliAddrBudget S ℓ qep b qStart qs T_A n + sessionIOBound ℓ qep n + 1) * (w + 1) = 0
    · have := Nat.two_pow_pos w; omega
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by omega)
  have h16Le : 16 * (cliAddrBudget S ℓ qep b qStart qs T_A n + nIO + 1) ≤
      (16 * cliAddrBudget S ℓ qep b qStart qs T_A n + nIO + 1) * (w + 1) := by
    have hw16 : 16 ≤ w + 1 := by omega
    nlinarith
  have hLtBank : cliAddrBudget S ℓ qep b qStart qs T_A n + nIO + 1 < 2 ^ (w - 4) := by omega
  have hAdaptLe : cliTimeAdapted S ℓ qep b qStart qs T_A n ≤
      cliAddrBudget S ℓ qep b qStart qs T_A n := by
    unfold cliAddrBudget modelAddrBudget
    dsimp only
    omega
  have hRTLe : ramTime c qTot nIO ≤ cliAddrBudget S ℓ qep b qStart qs T_A n := by
    have : ramTime c qTot nIO ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n := by
      unfold cliTimeAdapted; dsimp only [c, qTot, qDR, nIO]; omega
    exact le_trans this hAdaptLe
  have hWOK_rt : RAMWidthOK w (16 * ramTime c qTot nIO) nIO := by
    unfold RAMWidthOK at hwOK ⊢
    have hMono : (16 * ramTime c qTot nIO + nIO + 1) * (w + 1) ≤
        (16 * cliAddrBudget S ℓ qep b qStart qs T_A n + nIO + 1) * (w + 1) :=
      Nat.mul_le_mul_right (w + 1) (by omega)
    exact le_trans (Nat.add_le_add_right (Nat.log_mono_right hMono) 1) hwOK
  exact ⟨hLtBank, hAdaptLe, hRTLe, hWOK_rt⟩

/-! ## 3. `hop1QBufOK` & Cumulative `MPrimGA` Word Budget (`RAMPhaseMPrimWordsAt`) -/

/-- Canonical query-buffer invariant for the compiled Hop-1 CLI adapter transducer `R`:
* `false :: _` (`MPrimGA ℓ X25519Pt`): `rawLen ≤ 1024` and every decoded `mq` has
  `(BitCodec.encode mq).length ≤ 1024` and `mprimAnsBudget ℓ mq ≤ 2 ^ 17` (satisfied by all
  `curveTbl` queries in Stage B);
* otherwise (`BhGA S ℓ`): `rawLen ≤ nIO + 1` and `bs = true :: BitCodec.encode bq`. -/
@[expose] def hop1QBufOK (S : Setup) (ℓ nIO rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ =>
      rawLen ≤ 1024 ∧
      ∀ (mq : (MPrimGA ℓ X25519Pt).Domain) (rem : List Bool),
        BitCodec.decode (α := (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) bs = some (.inl mq, rem) →
        (BitCodec.encode mq).length ≤ 1024 ∧ mprimAnsBudget ℓ mq ≤ 2 ^ 17
  | _ =>
      rawLen ≤ nIO + 1 ∧
      ∃ bq : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode bq

/-! ## 5. `simMPrimAdv` `deqOnAnsPred` Bridge & `cliHop1AdapterMPrimLink_of_compiled` -/

/-- Combined answer predicate on `BhG S ℓ` required by `BhMPrimOrGameRAMWithin.withMPrim.hEqOn`. -/
@[expose] def bhGoodAns (w : ℕ) (S : Setup) (ℓ : ℕ) (q : (BhG S ℓ).Domain)
    (a : (BhG S ℓ).Range q) : Prop :=
  ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧ BhAnsWordWFSat w S ℓ q a

/-- Honest answer predicate on `MPrimGA ℓ X25519Pt + BhGA S ℓ` for `Link1Params.transducerLink1_target`. -/
abbrev hop1HonestW (w : ℕ) (S : Setup) (ℓ : ℕ) :
    (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop
  | .inl mq, a => ShortAnsAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) mq a
  | .inr bq, a => bhGoodAns w S ℓ bq a

private theorem simulateQ_restrictAnsPred_liftM_probComp {ι α : Type} {W : OracleSpec ι}
    (P : (q : W.Domain) → W.Range q → Prop) (c : ProbComp α) :
    simulateQ (restrictAnsPred (spec := W) P) (liftM c : OracleComp (unifSpec + W) α) =
      (liftM c : OracleComp (unifSpec + specAnsPred W P) α) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      simp only [liftM_bind, simulateQ_bind]
      change (query (spec := unifSpec + specAnsPred W P) (.inl u) >>= fun r =>
          simulateQ (restrictAnsPred (spec := W) P) (liftM (mx r))) =
        (query (spec := unifSpec + specAnsPred W P) (.inl u) >>= fun r => liftM (mx r))
      exact bind_congr fun r => ih r

/-- Transport `simulateQ (restrictHonest ...)` equality on `MPrimGA ℓ X25519Pt + BhGA S ℓ` directly
to `eqOnAnsPred (bhGoodAns w S ℓ)` after `simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))`! -/
theorem eqOnAnsPred_simMPrimAdv_of_restrictHonest {w : ℕ} (S : Setup) (ℓ : ℕ)
    (P₀ : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P₀)
    (hSpqr : SpqrOutBounded P₀)
    {α : Type} {Y₁ Y₂ : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α}
    (hEqH :
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
        hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW q a
      simulateQ (restrictHonest honestW') Y₁ = simulateQ (restrictHonest honestW') Y₂) :
    let MP := cliModelPrimsA ℓ P₀
    eqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₁)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₂) := by
  let MP := cliModelPrimsA ℓ P₀
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
    hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW q a
  have hFit := mprim_shortAnsAt ℓ X25519Pt x25519Pt_encode_le_512 MP
    ((cliModelPrimsA_P ℓ P₀).symm ▸ hP) ((cliModelPrimsA_P ℓ P₀).symm ▸ hSpqr)
  have hFitL : ∀ p a, MonadAttach.CanReturn (SignalPqxdh.primImpl MP.P p) a →
      ShortAnsAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) (.inl p) a :=
    fun p a ha => hFit (.inl p) a ha
  have hFitR : ∀ p a, MonadAttach.CanReturn (sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh
      MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p) a →
      ShortAnsAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) (.inr p) a :=
    fun p a ha => hFit (.inr p) a ha
  have hBhShort : ∀ bq a, bhGoodAns w S ℓ bq a →
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) bq a :=
    fun _ _ h => h.1
  let TgtSpec := unifSpec + specAnsPred (BhGA S ℓ) (bhGoodAns w S ℓ)
  let evalHonestMPrim : QueryImpl (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestW')
      (OracleComp TgtSpec)
    | .inl u => (query (spec := TgtSpec) (.inl u) : OracleComp TgtSpec (unifSpec.Range u))
    | .inr (.inl (.inl p)) =>
        let c := SignalPqxdh.primImpl MP.P p
        liftM ((fun x : Subtype (MonadAttach.CanReturn c) =>
          have hSh : ShortAnsAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) (.inl p) x.1 :=
            hFitL p x.1 x.2
          (⟨x.1, ⟨hSh, (shortAnsAt_sum_inl_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
            (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) (.inl p) x.1).2 hSh⟩⟩ :
            { a // honestW' (.inl (.inl p)) a })) <$> MonadAttach.attach c)
    | .inr (.inl (.inr p)) =>
        let c := sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
          MP.sP.decT MP.sP.lam p
        liftM ((fun x : Subtype (MonadAttach.CanReturn c) =>
          have hSh : ShortAnsAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) (.inr p) x.1 :=
            hFitR p x.1 x.2
          (⟨x.1, ⟨hSh, (shortAnsAt_sum_inl_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
            (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) (.inr p) x.1).2 hSh⟩⟩ :
            { a // honestW' (.inl (.inr p)) a })) <$> MonadAttach.attach c)
    | .inr (.inr bq) =>
        (fun s : { a : (BhGA S ℓ).Range bq // bhGoodAns w S ℓ bq a } =>
          (⟨s.1, ⟨s.2, (shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
            (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) bq s.1).2 (hBhShort bq s.1 s.2)⟩⟩ :
            { a // honestW' (.inr bq) a })) <$>
          (query (spec := TgtSpec) (.inr bq) :
            OracleComp TgtSpec { a : (BhGA S ℓ).Range bq // bhGoodAns w S ℓ bq a })
  have hMapLift : ∀ {α β : Type} (f : α → β) (c : ProbComp α),
      f <$> (liftM c : OracleComp TgtSpec α) = (liftM (f <$> c) : OracleComp TgtSpec β) := by
    intro α β f c
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx _ => simp [map_eq_bind_pure_comp, bind_assoc]
  have hCompEq : evalHonestMPrim ∘ₛ restrictHonest honestW' =
      restrictAnsPred (spec := BhGA S ℓ) (bhGoodAns w S ℓ) ∘ₛ
        simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ) := by
    funext t
    rcases t with u | ((p | p) | bq)
    · simp [QueryImpl.compose, restrictHonest, simMPrimAdv, restrictAnsPred, evalHonestMPrim,
        TgtSpec]
    · simp only [QueryImpl.compose, restrictHonest, simMPrimAdv]
      rw [simulateQ_map, simulateQ_spec_query]
      dsimp only [evalHonestMPrim]
      rw [simulateQ_restrictAnsPred_liftM_probComp, hMapLift, Functor.map_map]
      change liftM (Subtype.val <$> MonadAttach.attach (SignalPqxdh.primImpl MP.P p)) = _
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp only [QueryImpl.compose, restrictHonest, simMPrimAdv]
      rw [simulateQ_map, simulateQ_spec_query]
      dsimp only [evalHonestMPrim]
      rw [simulateQ_restrictAnsPred_liftM_probComp, hMapLift, Functor.map_map]
      let c := sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
        MP.sP.decT MP.sP.lam p
      change liftM (Subtype.val <$> MonadAttach.attach c) = _
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp [QueryImpl.compose, restrictHonest, simMPrimAdv, restrictAnsPred, evalHonestMPrim,
        Functor.map_map, TgtSpec]
  dsimp only
  unfold eqOnAnsPred
  change simulateQ (restrictAnsPred (spec := BhGA S ℓ) (bhGoodAns w S ℓ))
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₁) =
    simulateQ (restrictAnsPred (spec := BhGA S ℓ) (bhGoodAns w S ℓ))
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₂)
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, ← hCompEq,
      QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, hEqH]

/-- Total query count `IsQueryBoundP` (`qTot`) and 2-kind `bhKindCounts` `IsQueryBoundP` on
`cliGameAdversaryReassoc A` from `CliGameAdversaryPerInstanceBounded A b qStart qs`. -/
theorem isQueryBoundP_cliGameAdversaryReassoc_counts (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun q => liftPred (fun _ => true) q = true) qTot ∧
    ∀ k : Fin 2,
      IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun q => liftPred (fun t => decide (bhQueryKind t = k)) q = true)
        (bhKindCounts b qStart qDR k) := by
  intro qDR qTot
  obtain ⟨⟨hRo, _, _, hTot, hOn, _, hDr⟩, hStart, _⟩ := hA
  have hImp : ∀ {ι α : Type} {spec : OracleSpec ι} {p q : ι → Prop}
      [DecidablePred p] [DecidablePred q]
      (hpq : ∀ x, q x → p x) {oa : OracleComp spec α} {n : ℕ},
      IsQueryBoundP oa p n → IsQueryBoundP oa q n := by
    intro ι α spec p q _ _ hpq oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp
    | query_bind t mx ih =>
        intro n h
        rw [isQueryBoundP_query_bind_iff] at h ⊢
        refine ⟨h.1.imp (mt (hpq t)) id, fun u => ?_⟩
        by_cases hqt : q t
        · have hpt := hpq t hqt; simpa [hqt, hpt] using ih u (by simpa [hpt] using h.2 u)
        · by_cases hpt : p t
          · exact (ih u (by simpa [hpt] using h.2 u)).mono (by simp [hqt])
          · simpa [hqt] using ih u (by simpa [hpt] using h.2 u)
  have hMin : ∀ {ι α : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
      {oa : OracleComp spec α} {n m : ℕ},
      IsQueryBoundP oa p n → IsQueryBoundP oa p m → IsQueryBoundP oa p (min n m) := by
    intro ι α spec p _ oa n m hn hm
    by_cases hle : n ≤ m
    · rwa [Nat.min_eq_left hle]
    · rwa [Nat.min_eq_right (by omega)]
  have hOrAdd : ∀ {ι α : Type} {spec : OracleSpec ι} {p q : ι → Prop}
      [DecidablePred p] [DecidablePred q]
      (hDisj : ∀ x, ¬ (p x ∧ q x)) {oa : OracleComp spec α} {n m : ℕ},
      IsQueryBoundP oa p n → IsQueryBoundP oa q m →
      IsQueryBoundP oa (fun x => p x ∨ q x) (n + m) := by
    intro ι α spec p q _ _ hDisj oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _; simp
    | query_bind t mx ih =>
        intro n m hn hm
        rw [isQueryBoundP_query_bind_iff] at hn hm ⊢
        by_cases hpt : p t
        · have hnqt : ¬ q t := fun hq => hDisj t ⟨hpt, hq⟩
          have hnPos : 0 < n := hn.1.resolve_left (not_not.mpr hpt)
          refine ⟨Or.inr (by omega), fun u => ?_⟩
          have h1 := ih u (by simpa [hpt] using hn.2 u) (by simpa [hnqt] using hm.2 u)
          simpa [hpt, show n - 1 + m = n + m - 1 by omega] using h1
        · by_cases hqt : q t
          · have hmPos : 0 < m := hm.1.resolve_left (not_not.mpr hqt)
            refine ⟨Or.inr (by omega), fun u => ?_⟩
            have h1 := ih u (by simpa [hpt] using hn.2 u) (by simpa [hqt] using hm.2 u)
            simpa [hqt, show n + (m - 1) = n + m - 1 by omega] using h1
          · refine ⟨Or.inl (by simp [hpt, hqt]), fun u => ?_⟩
            simpa [hpt, hqt] using ih u (by simpa [hpt] using hn.2 u) (by simpa [hqt] using hm.2 u)
  have hPushReassoc : ∀ (P_tgt : (BhCliGA S ℓ).Domain → Bool) {m : ℕ},
      IsQueryBoundP A.run
        (fun q => (match q with
          | .inl (.inl (.inl _)) => false
          | .inl (.inl (.inr kq)) => P_tgt (.inl (.inl kq))
          | .inl (.inr cq) => P_tgt (.inl (.inr cq))
          | .inr sq => P_tgt (.inr sq)) = true) m →
      IsQueryBoundP (cliGameAdversaryReassoc A) (fun q => liftPred P_tgt q = true) m := by
    intro P_tgt
    unfold cliGameAdversaryReassoc
    generalize A.run = oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp
    | query_bind t mx ih =>
        intro m h
        rw [isQueryBoundP_query_bind_iff] at h
        rw [simulateQ_bind, simulateQ_spec_query]
        rcases t with ((u | kq) | cq) | sq
        · dsimp only
          change IsQueryBoundP
            (liftM (OracleSpec.query (spec := unifSpec + BhCliGA S ℓ) (.inl u)) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or,
            true_and] at h ⊢
          exact fun v => ih v (h v)
        · dsimp only
          change IsQueryBoundP
            (liftM (OracleSpec.query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inl (.inl kq)))) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun v => ih v (h.2 v)⟩
        · dsimp only
          change IsQueryBoundP
            (liftM (OracleSpec.query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inl (.inr cq)))) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun v => ih v (h.2 v)⟩
        · dsimp only
          change IsQueryBoundP
            (liftM (OracleSpec.query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inr sq))) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun v => ih v (h.2 v)⟩
  refine ⟨?_, fun k => ?_⟩
  · apply hPushReassoc (fun _ => true)
    have h12 := hOrAdd
      (by rintro (((_ | _) | _) | _) ⟨h1, h2⟩ <;> simp at h1 h2) hTot hStart
    have h123 := hOrAdd
      (by rintro (((_ | _) | _) | _) ⟨h1, h2⟩ <;> simp at h1 h2)
      h12 hDr
    refine hImp (fun x hx => ?_) h123
    rcases x with ((_ | _) | _) | _ <;> simp at hx ⊢
  · rcases k with ⟨_ | _ | n, hn⟩
    · apply hPushReassoc (fun t => decide (bhQueryKind t = 0))
      have hOnMin := hMin hOn
        (hImp (by rintro (((_ | kq) | _) | _) h <;> simp at h ⊢) hTot)
      have h12 := hOrAdd
        (by rintro (((_ | _) | _) | _) ⟨h1, h2⟩ <;> simp at h1 h2) hOnMin hStart
      have h123 := hOrAdd
        (by rintro (((_ | _) | _) | _) ⟨h1, h2⟩ <;> simp at h1 h2) h12 hDr
      change IsQueryBoundP A.run _ (min b.q_on b.q_total + qStart + qDR)
      refine hImp (fun x hx => ?_) h123
      rcases x with ((_ | kq) | cq) | sq
      · simp at hx
      · cases kq <;> simp [bhQueryKind] at hx ⊢
      · simp
      · simp
    · apply hPushReassoc (fun t => decide (bhQueryKind t = 1))
      have hRoMin := hMin hRo
        (hImp (by rintro (((_ | kq) | _) | _) h <;> simp at h ⊢) hTot)
      change IsQueryBoundP A.run _ (min b.q_ro b.q_total)
      refine hImp (fun x hx => ?_) hRoMin
      rcases x with ((_ | kq) | cq) | sq
      · simp at hx
      · cases kq <;> simp [bhQueryKind] at hx ⊢
      · simp [bhQueryKind] at hx
      · simp [bhQueryKind] at hx
    · omega

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
