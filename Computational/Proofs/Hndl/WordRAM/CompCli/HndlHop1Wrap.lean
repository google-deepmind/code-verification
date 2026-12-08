/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base -- proof-setup: allow-public-import hndlHop1BaseResidual appears in public definitions
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec -- proof-setup: allow-public-import wrapper gadgets and PureExec specs appear in public statements
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile -- proof-setup: allow-public-import hop1KindMatchQBufOK appears in public definitions
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import cliHop1Transducer, hop1KFuel0/1, hop1OnlyBhQBufOK appear in public definitions
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal -- proof-setup: allow-public-import cliHop1QueryCodecSpecTotal appears in public hndlHop1Transducer definition
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 appears in public coupling statement
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, bhAnsBudgetTight, deqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public static bounds
public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Specifications.Assumptions.HndlAssumptions
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Native Word-RAM HNDL Hop-1 CLI Adapter Transducer (`HndlHop1Wrap`)

Wraps the existing compiled classical Hop-1 CLI adapter `cliHop1Transducer` **read-only** with
`hndlHop1FsPrologue` (112 instructions) and `corrEpilogueCode` (12 instructions) over 8 scratch
registers `s0..s7` and a `qStart`-word high-memory corruption-flag array `[corrBase, ramTime)` to
produce `hndlHop1Transducer`, which:

1. **Supports `.revealDhSecrets` at full HNDL answer budget** (`hndlBhAnsBudget`, up to
   `290 * min (min bK.q_on bK.q_total) S.N_dh + 2 ^ 17 ≤ sessionGameAnsBound ℓ qep n_hndl`),
   forwarding `.inl (.inl .revealDhSecrets)` directly to `BhGA S ℓ` with zero change to the
   inner persistent heap or registers;
2. **Enforces real Forward-Secrecy `guardPostCorrCli` natively:** permits real Double Ratchet
   `corr-P` queries on every session `i` (recording `mem[corrBase + i] := 1` in `corrEpilogueCode`
   when `i < qStart` and `R₁.handleP` returns `some _`), while intercepting subsequent non-`corr`
   SM queries on already-corrupted sessions `i < qStart` with 0 oracle queries and returning
   `[false]` (`none`);
3. **Preserves all existing time and relocation budgets** (`R_h.r = 24 ≤ 256`,
   `relocTransducer1BitsTight R_h ≤ 129_000_000`, `R_h.handleP.length ≤ 91_390`, and
   `tInit + ∑ counts * stepMax + tFin ≤ ramTime c1_exec qTot nIO`);
4. **Couples under `eqOnAnsPred (hndlBhGoodAns w S ℓ b qStart)`** to
   `cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)` for every `(b, qStart, qs)`-bounded CLI
   adversary `A`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg
  RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  RAMStep RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum bitsToNat evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramKindIO ramLoad ramRunHaltsAt ramRunWithin
  ramStep ramStepWithin ramTime ramTime0 ramTimeK ramQueryIOK restrictAnsAt runnerIOK specAnsAt
  stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery KeyIndResponse QueryBudget Setup
  SetupFits32 keyIndSpec)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhKindCounts bhQueryKind bhSmDefaultWithSpqr cliGameAdversaryReassoc
  keyIndReductionBudget modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliModelPrimsA mprimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG adapterWire)
open CryptoVerification.SignalSession (realPEParams)
open _root_.ReductionDsl (Env Iface)
open Computational.Proofs.Hndl.CompCli.Defs (guardPostCorrCli guardPostCorrCliStep)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base (hndlHop1BaseResidual
  hndlHop1Base_corrBase_gt_HB hndlHop1Base_finish_halts_canon_lt
  hndlHop1Base_handle_halts_canon_flat_lt hndlHop1Base_handle_last_eq
  hndlHop1Base_init_halts_canon_lt hndlHop1Base_invN_preserved_of_lowMem
  hndlHop1Base_relocBitsTight_le hndlHop1Base_sMem_eq lt13_numRegs lt14_numRegs)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftLtRel corrEpilogueCode
  corrEpilogueCode_haltSites corrEpilogueCode_length corrEpilogueCode_querySites corrHandlerCode
  emb8 encInRevDhBits encInRevDhBits_len encInRevDhBits_nat encOutRevDhBhBits encOutRevDhBhBits_len
  encOutRevDhBhBits_nat hndlHop1FsPrologue hndlHop1FsPrologue_haltSites hndlHop1FsPrologue_length
  hndlHop1FsPrologue_querySites liftRegs8 liftRegs8_relocPhaseBitsTight_le
  prepend_dropLast_append_relocPhaseBitsTight_le proj8Data proj8Data_set_hi proj8Lt proj8LtData
  proj8Lt_empty proj8Lt_touched proj8Lt_touched_lt revDhHandlerCode revDh_iff_len_word s0 s1 s2 s3
  s4 s5 s6 s7 scanSmGuardCode shiftLift8 shiftLiftInstr8)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec corrEpilogueMem
  corrEpilogueRegs corrEpilogueSnap corrEpilogueTouched corrHandlerCode_exec
  eqOnAnsAt_to_restrictHonest evalRAMPhase_of_ramRunWithin_lt_restrictHonest isBadSum
  proj8Lt_corrEpilogueSnap proj8Lt_unproj8Lt ramLoad_proj8Lt
  ramRunHaltsAt_congr_ansBudget_oneQuery ramRunHaltsAt_zeroRemQueries_congr
  ramRun_dropLast_epilogue_lt ramRun_shiftLift8_lt revDhHandlerCode_exec scanSmGuardCode_exec
  unproj8Lt)
open SessionPrim (sessPrimImpl)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_sum)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded
  mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (SimpleComp)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInOpt DesSerOKG PhaseOKG
  answersInOpt_liftImpl compQFit phaseOKG_coup phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (SimplePipeline)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight)
open _root_.MainSecurity.RAMBound (unifBridge)

local instance instBitCodecWRevDh (S : Setup) (ℓ : ℕ) :
    BitCodec ((MPrimGA ℓ X25519Pt + BhGA S ℓ).Range (.inr (.inl (.inl .revealDhSecrets)))) :=
  inferInstanceAs (BitCodec KeyIndResponse)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (lawful_x25519Pt x25519Pt_encode_le_512)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (Hop1Reach IsPureLeftOp hop1SatStateTy
  ofAtomicVal pSat_σ_eq)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidual CliHop1PhaseResidualOKOf
  Hop1StepRelCanon adapterCompileIfaceR adapterSampCodeR adapterWireIsoR cliAdapterHop1PureSat
  cliAdapterHop1PureSat_queriesIn_active cliAdapterHop1PureSat_static_bounds cliHop1Transducer
  e2eBhAdapterCodecSat hop1ActiveTag hop1EMF hop1EMF_extOKOn hop1KFuel0 hop1KFuel1
  hop1OnlyBhQBufOK hop1StepMax hop1_split_cost_le_two_stepCostMin lawful_bhGADomain
  simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhAnsBudgetTight_le_sessionGameAnsBound
  bhGoodAns hop1HonestW isQueryBoundP_cliGameAdversaryReassoc_counts)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  bhAnsBudgetTight deqOnAnsPred eqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (concreteCompileComp_okAtOn_on
  gen_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp phaseOKG_mono_rel ramPhaseHaltsAt_of_stepAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhDfltWF_short_and_wf)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (shortAnsNonemptyAt_bh)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery
  lawful_keyIndResponse)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt hp2Kind hp2Kind_mono)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport)

/-! ## §1. HNDL Wire & Answer Budgets and `simMPrimAdv` Transport -/

section HndlBudgets

/-- Unified HNDL CLI wire length bound: lifts `n` by the exact `.dhSecretsResp` payload slack
`290 * min (min bK.q_on bK.q_total) S.N_dh` so `hndlKeyIndAnsBound S bK n ≤
sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)`. -/
@[expose] def hndlCliWireBound (S : Setup) (b : QueryBudget) (qStart n : ℕ) : ℕ :=
  let bK := keyIndReductionBudget S qStart b
  n + 290 * min (min bK.q_on bK.q_total) S.N_dh

/-- Per-query answer-bit budget on `keyIndSpec S` for HNDL: `290 * n_dh + 2 ^ 17` on
`.revealDhSecrets` and `2 ^ 17` on all other `KeyIndQuery` constructors. -/
@[expose] def hndlKeyIndAnsBudget (S : Setup) (bK : QueryBudget) : KeyIndQuery S → ℕ
  | .revealDhSecrets => 290 * min (min bK.q_on bK.q_total) S.N_dh + 2 ^ 17
  | _ => 2 ^ 17

/-- Per-query answer-bit budget on `BhG S ℓ` for HNDL: equals `bhAnsBudgetTight S ℓ` everywhere
except `.inl (.inl .revealDhSecrets)`, where it permits `290 * n_dh + 2 ^ 17` bits. -/
@[expose] def hndlBhAnsBudget (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (BhG S ℓ).Domain → ℕ
  | .inl (.inl .revealDhSecrets) =>
      let bK := keyIndReductionBudget S qStart b
      290 * min (min bK.q_on bK.q_total) S.N_dh + 2 ^ 17
  | gq => bhAnsBudgetTight S ℓ gq

/-- HNDL good-answer predicate on `BhG S ℓ`: `ShortAnsAt` under `hndlBhAnsBudget` plus
`BhAnsWordWFSat w S ℓ`. -/
@[expose] def hndlBhGoodAns (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (q : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range q) : Prop :=
  ShortAnsAt (BhG S ℓ) (hndlBhAnsBudget S ℓ b qStart) q a ∧ BhAnsWordWFSat w S ℓ q a

/-- Honest answer predicate on `MPrimGA ℓ X25519Pt + BhGA S ℓ` for HNDL Hop-1. -/
abbrev hndlHop1HonestW (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop
  | .inl mq, a => ShortAnsAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) mq a
  | .inr bq, a => hndlBhGoodAns w S ℓ b qStart bq a

theorem hndlBhAnsBudget_eq_tight_of_ne (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    {bq : (BhG S ℓ).Domain} (hne : bq ≠ .inl (.inl .revealDhSecrets)) :
    hndlBhAnsBudget S ℓ b qStart bq = bhAnsBudgetTight S ℓ bq := by
  rcases bq with (kq | cq) | sm
  · cases kq with
    | revealDhSecrets => exact absurd rfl hne
    | _ => rfl
  · rfl
  · rfl

theorem bhAnsBudgetTight_le_hndlBhAnsBudget (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (bq : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ bq ≤ hndlBhAnsBudget S ℓ b qStart bq := by
  by_cases h : bq = .inl (.inl .revealDhSecrets)
  · subst h
    dsimp only [hndlBhAnsBudget, bhAnsBudgetTight]
    omega
  · rw [hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart h]

theorem hndlBhAnsBudget_le_sessionGameAnsBound (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart n : ℕ) (bq : (BhG S ℓ).Domain) :
    hndlBhAnsBudget S ℓ b qStart bq ≤ sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n) := by
  by_cases h : bq = .inl (.inl .revealDhSecrets)
  · subst h
    dsimp only [hndlBhAnsBudget, hndlCliWireBound]
    unfold sessionGameAnsBound sessionAnsSlack
    omega
  · rw [hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart h]
    exact bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep (hndlCliWireBound S b qStart n) bq

theorem hndlKeyIndAnsBudget_le_hndlKeyIndAnsBound (S : Setup) (bK : QueryBudget) {n : ℕ}
    (hn : 2 ^ 16 ≤ n) (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudget S bK kq ≤ hndlKeyIndAnsBound S bK n := by
  cases kq <;> (dsimp only [hndlKeyIndAnsBudget, hndlKeyIndAnsBound]; omega)

theorem hndlKeyIndAnsBound_le_sessionGameAnsBound (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart n : ℕ) :
    hndlKeyIndAnsBound S (keyIndReductionBudget S qStart b) n ≤
      sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n) := by
  dsimp only [hndlKeyIndAnsBound, hndlCliWireBound]
  unfold sessionGameAnsBound sessionAnsSlack
  omega

theorem hndlCliWireBound_ge_self (S : Setup) (b : QueryBudget) (qStart n : ℕ) :
    n ≤ hndlCliWireBound S b qStart n := by
  dsimp only [hndlCliWireBound]; omega

theorem shortAnsNonemptyAt_hndlBh (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    ShortAnsNonemptyAt (BhGA S ℓ) (hndlBhAnsBudget S ℓ b qStart) :=
  shortAnsNonemptyAt_bh (bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart)

theorem shortAnsNonemptyAt_hndlKeyInd (S : Setup) (bK : QueryBudget) :
    ShortAnsNonemptyAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) := by
  intro kq
  refine ⟨.noneResp, ?_⟩
  change (BitCodec.encode (⟨kq, KeyIndResponse.noneResp⟩ : Σ q', (keyIndSpec S).Range q')).length ≤
      (BitCodec.encode kq).length + hndlKeyIndAnsBudget S bK kq
  have hEnc : (BitCodec.encode (⟨kq, KeyIndResponse.noneResp⟩ : Σ q', (keyIndSpec S).Range q')).length =
      (BitCodec.encode kq).length + (BitCodec.encode KeyIndResponse.noneResp).length := by
    change (BitCodec.encode kq ++ BitCodec.encode KeyIndResponse.noneResp).length = _
    exact List.length_append
  have h0 := (bhDfltWF_short_and_wf 64 S 0 (.inl (.inl kq))).1
  have hNone : (BitCodec.encode KeyIndResponse.noneResp).length ≤ 2 ^ 17 := by
    change (BitCodec.encode (.inl (.inl kq) : (BhG S 0).Domain) ++
        BitCodec.encode KeyIndResponse.noneResp).length ≤
      (BitCodec.encode (.inl (.inl kq) : (BhG S 0).Domain)).length + 2 ^ 17 at h0
    rw [List.length_append] at h0
    omega
  rw [hEnc]
  cases kq <;> (dsimp only [hndlKeyIndAnsBudget]; omega)

private theorem simulateQ_restrictAnsPred_liftM_probComp_h {ι α : Type} {W : OracleSpec ι}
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

/-- Transport `simulateQ (restrictHonest (hndlHop1HonestW ...))` equality on
`MPrimGA ℓ X25519Pt + BhGA S ℓ` directly to `eqOnAnsPred (hndlBhGoodAns w S ℓ b qStart)` after
`simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))`. -/
theorem eqOnAnsPred_simMPrimAdv_of_restrictHonest_hndl {w : ℕ} (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart : ℕ) (P₀ : _root_.SignalPqxdh.Primitives)
    (hP : CryptoWellFormedPrimitivesδ P₀) (hSpqr : SpqrOutBounded P₀)
    {α : Type} {Y₁ Y₂ : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α}
    (hEqH :
      simulateQ (restrictHonest (hndlHop1HonestW w S ℓ b qStart)) Y₁ =
      simulateQ (restrictHonest (hndlHop1HonestW w S ℓ b qStart)) Y₂) :
    let MP := cliModelPrimsA ℓ P₀
    eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₁)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₂) := by
  let MP := cliModelPrimsA ℓ P₀
  let honestW := hndlHop1HonestW w S ℓ b qStart
  have hFit := mprim_shortAnsAt ℓ X25519Pt x25519Pt_encode_le_512 MP hP hSpqr
  let TgtSpec := unifSpec + specAnsPred (BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart)
  let evalHonestMPrim :
      QueryImpl (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestW)
        (OracleComp TgtSpec)
    | .inl u => (query (spec := TgtSpec) (.inl u) : OracleComp TgtSpec (unifSpec.Range u))
    | .inr (.inl (.inl p)) =>
        (fun x : { a // MonadAttach.CanReturn (_root_.SignalPqxdh.primImpl MP.P p) a } =>
          (⟨x.1, hFit (.inl p) x.1 x.2⟩ : { a // honestW (.inl (.inl p)) a })) <$>
        (liftM (MonadAttach.attach (_root_.SignalPqxdh.primImpl MP.P p)) : OracleComp TgtSpec _)
    | .inr (.inl (.inr p)) =>
        (fun x : { a // MonadAttach.CanReturn
            (sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh
              MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p) a } =>
          (⟨x.1, hFit (.inr p) x.1 x.2⟩ : { a // honestW (.inl (.inr p)) a })) <$>
        (liftM (MonadAttach.attach
          (sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh
            MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)) : OracleComp TgtSpec _)
    | .inr (.inr bq) =>
        (query (spec := TgtSpec) (.inr bq) : OracleComp TgtSpec { a // honestW (.inr bq) a })
  have hFactor : ∀ (Y : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α),
      simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y) =
      simulateQ evalHonestMPrim (simulateQ (restrictHonest honestW) Y) := by
    intro Y
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
    congr 1; funext q
    rcases q with u | ((p | p) | bq)
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsPred, restrictHonest, evalHonestMPrim]
    · simp only [QueryImpl.compose, simMPrimAdv, restrictHonest, simulateQ_map,
        simulateQ_spec_query, evalHonestMPrim, Functor.map_map]
      rw [simulateQ_restrictAnsPred_liftM_probComp_h, ← liftM_map]
      change liftM _ = liftM (Subtype.val <$> MonadAttach.attach _)
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp only [QueryImpl.compose, simMPrimAdv, restrictHonest, simulateQ_map,
        simulateQ_spec_query, evalHonestMPrim, Functor.map_map]
      rw [simulateQ_restrictAnsPred_liftM_probComp_h, ← liftM_map]
      change liftM _ = liftM (Subtype.val <$> MonadAttach.attach _)
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsPred, restrictHonest, evalHonestMPrim,
        Functor.map_map]; rfl
  dsimp only
  unfold eqOnAnsPred
  rw [hFactor Y₁, hFactor Y₂, hEqH]

end HndlBudgets

/-! ## §2. `hndlHop1Transducer` Definition, Static Lengths, Tight Relocation & Time Bounds -/

section TransducerAndStaticBounds

/-- Base address of the `qStart`-word high-memory FS corruption-flag array `[corrBase, ramTime)`
reserved at the top of the RAM address space, strictly above all addresses touched by `R₁`. -/
@[expose] def hndlHop1CorrBase (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (n : ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) (b.q_total + qStart + qDR)
    (sessionIOBound ℓ qep n) - qStart

/-- Concrete native Word-RAM HNDL Hop-1 CLI adapter transducer wrapping `cliHop1Transducer`
read-only with `hndlHop1FsPrologue` (112 instructions) and `corrEpilogueCode` (12 instructions)
over 8 scratch registers `s0..s7` and the `qStart`-word corruption-flag array `[corrBase, ramTime)`. -/
@[expose] noncomputable def hndlHop1Transducer (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) : OracleRAMTransducer :=
  let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
  let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
    (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
  let nIO := sessionIOBound ℓ qep n
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n
  { r := numRegs + 8
    initP := liftRegs8 (r := numRegs) R₁.initP
    handleP :=
      hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
        shiftLift8 (r := numRegs) 112 R₁.handleP.dropLast ++
        corrEpilogueCode (r := numRegs) qStart corrBase (112 + (R₁.handleP.length - 1))
          ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩
    finishP := liftRegs8 (r := numRegs) R₁.finishP
    tInit := R₁.tInit
    tStep := R₁.tStep + 5 * (nIO + 1)
    tFin := R₁.tFin
    tStepK := [hop1KFuel0 S ℓ b qStart nIO + 5 * (nIO + 1), hop1KFuel1 nIO + (nIO + 1)] }

/-- Per-kind `stepMax` vector (`Fin 2 → ℕ`) for `hndlHop1Transducer`: uses `605` (online) and
`381` (`.roQuery`) of the `1024` `(nIO + 1)` budget (`1 + 605 + 381 + 36 = 1023 ≤ 1024`). -/
@[expose] def hndlHop1StepMax (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ) :
    Fin 2 → ℕ :=
  ![hop1KFuel0 S ℓ b qStart nIO + 5 * (nIO + 1) + ramKindIO w nIO,
    hop1KFuel1 nIO + (nIO + 1) + ramKindIO w nIO]

private theorem ramInstrBits_small192_le {r : ℕ} (hr : r ≤ 248) (i : RAMInstr (r + 8))
    (hi : match i with
      | .const _ v => v < 2 ^ 192
      | .branch _ tgt => tgt < 2 ^ 18
      | .jump tgt => tgt < 2 ^ 18
      | .macro _ _ _ _ _ => False
      | _ => True) : ramInstrBits i ≤ 425 := by
  have hReg : ∀ j : Fin (r + 8), _root_.MainSecurity.natFieldBits j.val ≤ 30 := fun j =>
    (natFieldBits_le_of_lt_pow (k := 12) (by omega)).trans (by decide)
  have hTgt : ∀ x < 2 ^ 18, _root_.MainSecurity.natFieldBits x ≤ 38 := fun x hx =>
    (natFieldBits_le_of_lt_pow (k := 18) hx).trans (by decide)
  cases i with
  | const d v =>
      dsimp only [ramInstrBits]
      have := hReg d
      have : _root_.MainSecurity.natFieldBits v ≤ 386 :=
        (natFieldBits_le_of_lt_pow (k := 192) hi).trans (by decide)
      omega
  | branch cond tgt =>
      cases cond with
      | eq a b => dsimp only [ramInstrBits]; have := hReg a; have := hReg b; have := hTgt tgt hi; omega
      | lt a b => dsimp only [ramInstrBits]; have := hReg a; have := hReg b; have := hTgt tgt hi; omega
  | jump tgt => dsimp only [ramInstrBits]; have := hTgt tgt hi; omega
  | copy d s | load d s | store d s | halt d s | rand d s =>
      dsimp only [ramInstrBits]; have := hReg d; have := hReg s; omega
  | bin _ d a b =>
      dsimp only [ramInstrBits]; have := hReg d; have := hReg a; have := hReg b; omega
  | query p l o ol =>
      dsimp only [ramInstrBits]; have := hReg p; have := hReg l; have := hReg o; have := hReg ol; omega
  | «macro» _ _ _ _ _ => exact False.elim hi

private theorem ramInstrBits_sum_le_of_forall {r : ℕ} (B : ℕ) (xs : List (RAMInstr (r + 8)))
    (hxs : ∀ i ∈ xs, ramInstrBits i ≤ B) : (xs.map ramInstrBits).sum ≤ B * xs.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hxs a (List.mem_cons_self ..)
      have htl := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      rw [Nat.mul_add, Nat.mul_one]; omega

private theorem ramInstrBits_hndlHop1FsPrologue_le {r w qStart corrBase : ℕ}
    (hr : r ≤ 248) (hw192 : w ≤ 192) (hq192 : qStart < 2 ^ 192) (hcb192 : corrBase < 2 ^ 192) :
    ((hndlHop1FsPrologue (r := r) w qStart corrBase).map ramInstrBits).sum ≤ 50000 := by
  have hIns : ∀ i ∈ hndlHop1FsPrologue (r := r) w qStart corrBase, ramInstrBits i ≤ 425 := by
    have hAll : ∀ (xs : List (RAMInstr (r + 8))),
        xs.Forall (fun i => match i with
          | .const _ v => v < 2 ^ 192
          | .branch _ tgt => tgt < 2 ^ 18
          | .jump tgt => tgt < 2 ^ 18
          | .macro _ _ _ _ _ => False
          | _ => True) →
        ∀ i ∈ xs, ramInstrBits i ≤ 425 := fun xs hxs i hi =>
      ramInstrBits_small192_le hr i (List.forall_iff_forall_mem.mp hxs i hi)
    apply hAll
    have h192 : 8192 < (2 : ℕ) ^ 192 := by norm_num
    have h18 : 2048 < (2 : ℕ) ^ 18 := by norm_num
    unfold hndlHop1FsPrologue scanSmGuardCode corrHandlerCode revDhHandlerCode
      RamGadgets.shiftPrefixCode
    simp only [List.cons_append, List.nil_append, List.Forall, true_and, and_true]
    repeat (apply And.intro; · omega)
    omega
  exact (ramInstrBits_sum_le_of_forall 425 _ hIns).trans
    (by rw [hndlHop1FsPrologue_length]; omega)

private theorem ramInstrBits_corrEpilogueCode_le {r qStart corrBase epPC : ℕ} {ptr len : Fin r}
    (hr : r ≤ 248) (hq192 : qStart < 2 ^ 192) (hcb192 : corrBase < 2 ^ 192)
    (hep : epPC + 11 < 2 ^ 18) :
    ((corrEpilogueCode (r := r) qStart corrBase epPC ptr len).map ramInstrBits).sum ≤ 6000 := by
  have hIns : ∀ i ∈ corrEpilogueCode (r := r) qStart corrBase epPC ptr len, ramInstrBits i ≤ 425 := by
    have hAll : ∀ (xs : List (RAMInstr (r + 8))),
        xs.Forall (fun i => match i with
          | .const _ v => v < 2 ^ 192
          | .branch _ tgt => tgt < 2 ^ 18
          | .jump tgt => tgt < 2 ^ 18
          | .macro _ _ _ _ _ => False
          | _ => True) →
        ∀ i ∈ xs, ramInstrBits i ≤ 425 := fun xs hxs i hi =>
      ramInstrBits_small192_le hr i (List.forall_iff_forall_mem.mp hxs i hi)
    apply hAll
    have h192 : 8192 < (2 : ℕ) ^ 192 := by norm_num
    unfold corrEpilogueCode
    simp only [List.Forall, true_and, and_true]
    repeat (apply And.intro; · omega)
    omega
  exact (ramInstrBits_sum_le_of_forall 425 _ hIns).trans
    (by rw [corrEpilogueCode_length]; omega)

private theorem getD_two_zero (a b d : ℕ) : [a, b].getD 0 d = a := rfl
private theorem getD_two_one (a b d : ℕ) : [a, b].getD 1 d = b := rfl

private theorem stepFuel_two_le {ι : Type} {G : OracleSpec ι} (w tS k0 k1 : ℕ)
    (gc : _root_.MainSecurity.GameWireCodec G) (gq : G.Domain) (bound : Fin 2 → ℕ)
    (k : Fin 2) (hk : gc.kind gq = k.val)
    (h0 : k = 0 → k0 + runnerIOK * ((gc.encQ gq).length / w + 1) ≤ bound 0)
    (h1 : k = 1 → k1 + runnerIOK * ((gc.encQ gq).length / w + 1) ≤ bound 1) :
    stepFuel w tS [k0, k1] gc gq ≤ bound k := by
  unfold stepFuel
  rw [hk]
  rcases k with ⟨kval, hklt⟩
  match kval, hklt with
  | 0, _ => exact (Nat.min_le_right _ _).trans (by rw [getD_two_zero]; exact h0 rfl)
  | 1, _ => exact (Nat.min_le_right _ _).trans (by rw [getD_two_one]; exact h1 rfl)

private theorem adapterWire_game_kind (S : Setup) (ℓ : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl

private theorem adapterWire_game_encQ_len (S : Setup) (ℓ : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    ((adapterWire S ℓ).game.encQ gq).length = (BitCodec.encode gq).length := rfl

private theorem hndlHop1Wrap_reloc_aux {r w qStart corrBase : ℕ} {ptr len : Fin r}
    (hr : r ≤ 248) (hw192 : w ≤ 192) (hq192 : qStart < 2 ^ 192) (hcb192 : corrBase < 2 ^ 192)
    (pI pH pF : RAMProgram r)
    (hReloc1 : relocPhaseBitsTight pI + relocPhaseBitsTight pH + relocPhaseBitsTight pF ≤ 126500000)
    (hLH1 : pH.length ≤ 91267) :
    relocPhaseBitsTight (liftRegs8 pI) +
      relocPhaseBitsTight
        (hndlHop1FsPrologue w qStart corrBase ++
          shiftLift8 112 pH.dropLast ++
          corrEpilogueCode qStart corrBase (112 + (pH.length - 1)) ptr len) +
      relocPhaseBitsTight (liftRegs8 pF) ≤ 129000000 := by
  have hI := liftRegs8_relocPhaseBitsTight_le hr pI
  have hH := prepend_dropLast_append_relocPhaseBitsTight_le hr
    (pre := hndlHop1FsPrologue (r := r) w qStart corrBase)
    (post := corrEpilogueCode (r := r) qStart corrBase (112 + (pH.length - 1)) ptr len)
    (by rw [hndlHop1FsPrologue_length, corrEpilogueCode_length]; decide) pH
  have hF := liftRegs8_relocPhaseBitsTight_le hr pF
  have hPreBits := ramInstrBits_hndlHop1FsPrologue_le hr hw192 hq192 hcb192
  have hPostBits := ramInstrBits_corrEpilogueCode_le (epPC := 112 + (pH.length - 1))
    (ptr := ptr) (len := len)
    hr hq192 hcb192 (by rw [show (2 : ℕ) ^ 18 = 262144 by norm_num]; omega)
  have hPreQ : (Computational.Proofs.WordRAM.Link.TransducerLink2.advQuerySitesAux 0
      (hndlHop1FsPrologue (r := r) w qStart corrBase)).length = 1 :=
    hndlHop1FsPrologue_querySites w qStart corrBase 0
  have hPreH : (Computational.Proofs.WordRAM.Link.TransducerLink2.advHaltSitesAux 0
      (hndlHop1FsPrologue (r := r) w qStart corrBase)).length = 2 :=
    hndlHop1FsPrologue_haltSites w qStart corrBase 0
  have hPostQ : (Computational.Proofs.WordRAM.Link.TransducerLink2.advQuerySitesAux 0
      (corrEpilogueCode (r := r) qStart corrBase (112 + (pH.length - 1)) ptr len)).length = 0 :=
    corrEpilogueCode_querySites qStart corrBase (112 + (pH.length - 1)) ptr len 0
  have hPostH : (Computational.Proofs.WordRAM.Link.TransducerLink2.advHaltSitesAux 0
      (corrEpilogueCode (r := r) qStart corrBase (112 + (pH.length - 1)) ptr len)).length = 1 :=
    corrEpilogueCode_haltSites qStart corrBase (112 + (pH.length - 1)) ptr len 0
  rw [hndlHop1FsPrologue_length, corrEpilogueCode_length, hPreQ, hPreH, hPostQ, hPostH] at hH
  omega

private theorem hndlHop1Wrap_time_aux (w nIO qTot c1_exec cI cH cF tInit tFin k0 k1 : ℕ)
    (counts : Fin 2 → ℕ) (hw64 : 64 ≤ w) (hnIO512 : 512 ≤ nIO)
    (hc0 : counts 0 ≤ qTot) (hc1 : counts 1 ≤ qTot)
    (hCost2 : (cI + cF) + counts 0 * cH + counts 1 * 200 ≤ 2 * c1_exec)
    (hFixFuel : tInit + tFin ≤ 16384 * (cI + cF) + ((qTot + 1) * (nIO + 1) + 1024))
    (hk0 : k0 = 16384 * cH + 600 * (nIO + 1))
    (hk1 : k1 = 16384 * 200 + 380 * (nIO + 1)) :
    let stepMax : Fin 2 → ℕ := ![k0 + 5 * (nIO + 1) + ramKindIO w nIO, k1 + (nIO + 1) + ramKindIO w nIO]
    tInit + (∑ k : Fin 2, counts k * stepMax k) + tFin ≤ ramTime c1_exec qTot nIO := by
  intro stepMax
  have hVec : (∑ k : Fin 2, counts k * stepMax k) =
      counts 0 * (k0 + 5 * (nIO + 1) + ramKindIO w nIO) +
      counts 1 * (k1 + (nIO + 1) + ramKindIO w nIO) := by
    simp [Fin.sum_univ_two, stepMax]
  have hio := hio_of_scaled w nIO qTot counts hw64 hnIO512 hc0 hc1
    (XF := (qTot + 1) * (nIO + 1) + 1024)
    (Xa := 605 * (nIO + 1)) (Xb := 381 * (nIO + 1))
    (kF := 1) (kF0 := 1024) (kA := 605) (kB := 381)
    (by simp) le_rfl le_rfl (by decide) le_rfl
  have eRam : ramTime c1_exec qTot nIO = 65536 * c1_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hmul0 : ∀ a b c d : ℕ, a * (16384 * b + 600 * c + 5 * c + d) =
      16384 * (a * b) + a * (605 * c + d) := fun a b c d => by ring
  have hmul1 : ∀ a c d : ℕ, a * (16384 * 200 + 380 * c + c + d) =
      16384 * (a * 200) + a * (381 * c + d) := fun a c d => by ring
  rw [hVec, eRam, hk0, hk1, hmul0, hmul1]
  have hC := Nat.mul_le_mul_left 16384 hCost2
  omega

private theorem sessionIOBound_ge_512 (ℓ qep n : ℕ) : 512 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  have h28 : 512 ≤ 2 ^ 28 := by decide
  omega

private theorem hndlHop1Wrap_stepLe_aux {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (gc : _root_.MainSecurity.GameWireCodec G) (kindFn : G.Domain → Fin 2)
    (hKind : ∀ gq, gc.kind gq = (kindFn gq).val)
    (hEnc : ∀ gq, (gc.encQ gq).length = (BitCodec.encode gq).length)
    (w n nIO tStep k0 k1 : ℕ) (hn : n ≤ nIO) :
    let stepMax : Fin 2 → ℕ := ![k0 + 5 * (nIO + 1) + ramKindIO w nIO, k1 + (nIO + 1) + ramKindIO w nIO]
    ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w (tStep + 5 * (nIO + 1)) [k0 + 5 * (nIO + 1), k1 + (nIO + 1)]
        gc gq ≤ stepMax (kindFn gq) := by
  intro stepMax gq hlen
  have hnLe : (BitCodec.encode gq).length ≤ nIO := le_trans hlen hn
  have hioGq : runnerIOK * ((gc.encQ gq).length / w + 1) ≤ ramKindIO w nIO := by
    rw [hEnc]; dsimp only [ramKindIO]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hnLe) 1)
  exact stepFuel_two_le w (tStep + 5 * (nIO + 1)) (k0 + 5 * (nIO + 1)) (k1 + (nIO + 1))
    gc gq stepMax (kindFn gq) (hKind gq)
    (fun _ => Nat.add_le_add_left hioGq _)
    (fun _ => Nat.add_le_add_left hioGq _)

private theorem hndlHop1Wrap_static_of_opaque (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hq192 : qStart < 2 ^ 192) (hcb192 : hndlHop1CorrBase S ℓ qep b qStart qs n < 2 ^ 192)
    (R₁ : OracleRAMTransducer) (hr1 : R₁.r = numRegs)
    (hReloc1 : relocTransducer1BitsTight R₁ ≤ 126500000)
    (hLI1 : R₁.initP.length ≤ 340) (hLH1 : R₁.handleP.length ≤ 91267) (hLF1 : R₁.finishP.length ≤ 114)
    (cI cH cF : ℕ)
    (hCost2 : (cI + cF) +
      bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 0 * cH +
      bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFixFuel : R₁.tInit + R₁.tFin ≤
      16384 * (cI + cF) +
        ((b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k + 1) * (sessionIOBound ℓ qep n + 1) + 1024))
    (k0 k1 : ℕ)
    (hk0 : k0 = 16384 * cH + 600 * (sessionIOBound ℓ qep n + 1))
    (hk1 : k1 = 16384 * 200 + 380 * (sessionIOBound ℓ qep n + 1)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n
    let stepMax : Fin 2 → ℕ := ![k0 + 5 * (nIO + 1) + ramKindIO w nIO, k1 + (nIO + 1) + ramKindIO w nIO]
    let R_h : OracleRAMTransducer :=
      { r := R₁.r + 8
        initP := liftRegs8 R₁.initP
        handleP :=
          hndlHop1FsPrologue w qStart corrBase ++
            shiftLift8 112 R₁.handleP.dropLast ++
            corrEpilogueCode qStart corrBase (112 + (R₁.handleP.length - 1))
              ⟨13, hr1.symm ▸ lt13_numRegs⟩ ⟨14, hr1.symm ▸ lt14_numRegs⟩
        finishP := liftRegs8 R₁.finishP
        tInit := R₁.tInit
        tStep := R₁.tStep + 5 * (nIO + 1)
        tFin := R₁.tFin
        tStepK := [k0 + 5 * (nIO + 1), k1 + (nIO + 1)] }
    R_h.r ≤ 256 ∧
    relocTransducer1BitsTight R_h ≤ 129000000 ∧
    R_h.initP.length ≤ 340 ∧
    R_h.handleP.length ≤ 91390 ∧
    R_h.finishP.length ≤ 114 ∧
    R_h.tInit + (∑ k : Fin 2, counts k * stepMax k) + R_h.tFin ≤ ramTime c1_exec qTot nIO ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R_h.tStep R_h.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq)) := by
  intro qDR qTot nIO c1_exec counts corrBase stepMax R_h
  have hr1_248 : R₁.r ≤ 248 := by rw [hr1]; unfold numRegs; decide
  have hrH : R_h.r ≤ 256 := by dsimp only [R_h]; omega
  have hLI : R_h.initP.length ≤ 340 := by
    dsimp only [R_h, liftRegs8]; rw [RamGadgets.shiftLift8_length]; exact hLI1
  have hLH : R_h.handleP.length ≤ 91390 := by
    dsimp only [R_h]
    rw [List.length_append, List.length_append, hndlHop1FsPrologue_length,
      RamGadgets.shiftLift8_length, List.length_dropLast, corrEpilogueCode_length]
    omega
  have hLF : R_h.finishP.length ≤ 114 := by
    dsimp only [R_h, liftRegs8]; rw [RamGadgets.shiftLift8_length]; exact hLF1
  have hRelocH : relocTransducer1BitsTight R_h ≤ 129000000 :=
    hndlHop1Wrap_reloc_aux hr1_248 hwWin.2 hq192 hcb192 R₁.initP R₁.handleP R₁.finishP hReloc1 hLH1
  have hc0 : counts 0 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hc1 : counts 1 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hTimeH : R_h.tInit + (∑ k : Fin 2, counts k * stepMax k) + R_h.tFin ≤
      ramTime c1_exec qTot nIO :=
    hndlHop1Wrap_time_aux w nIO qTot c1_exec cI cH cF R₁.tInit R₁.tFin k0 k1 counts
      hwWin.1 (sessionIOBound_ge_512 ℓ qep n) hc0 hc1 hCost2 hFixFuel hk0 hk1
  have hnLeIO : n ≤ nIO := Nat.le_trans (Nat.le_add_right n _) (Nat.le_add_right _ _)
  have hStepLe := hndlHop1Wrap_stepLe_aux (adapterWire S ℓ).game bhQueryKind
    (adapterWire_game_kind S ℓ) (adapterWire_game_encQ_len S ℓ) w n nIO R₁.tStep k0 k1 hnLeIO
  exact ⟨hrH, hRelocH, hLI, hLH, hLF, hTimeH, hStepLe⟩

theorem hndlHop1Transducer_static_bounds (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let stepMax := hndlHop1StepMax w S ℓ b qStart nIO
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n hwWin hS hℓ hW
    R_h.r ≤ 256 ∧
    relocTransducer1BitsTight R_h ≤ 129000000 ∧
    R_h.initP.length ≤ 340 ∧
    R_h.handleP.length ≤ 91390 ∧
    R_h.finishP.length ≤ 114 ∧
    R_h.tInit + (∑ k : Fin 2, counts k * stepMax k) + R_h.tFin ≤ ramTime c1_exec qTot nIO ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R_h.tStep R_h.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq)) := by
  have hB := hndlHop1Base_relocBitsTight_le S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hW_lt : (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
      sessionIOBound ℓ qep n + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hwWin.2
  have hMul : 16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
      sessionIOBound ℓ qep n + 1 ≤
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
        sessionIOBound ℓ qep n + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hRamLt192 : ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) < 2 ^ 192 := by
    omega
  have hqLeRam : qStart ≤ ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) := by
    have := hndlHop1Base_corrBase_gt_HB S ℓ qep b qStart qs n
    omega
  have hq192 : qStart < 2 ^ 192 := by omega
  have hcb192 : hndlHop1CorrBase S ℓ qep b qStart qs n < 2 ^ 192 := by
    dsimp only [hndlHop1CorrBase]; omega
  exact hndlHop1Wrap_static_of_opaque S ℓ qep b qStart qs w n hwWin hq192 hcb192
    (cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ)
      (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW))
    rfl hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1
    (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
      x25519DecT x25519EncT).init.cost
    (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
      x25519DecT x25519EncT).handle.cost
    (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
      x25519DecT x25519EncT).finish.cost
    (hop1_split_cost_le_two_stepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
    (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).ok.2.2.2.2.2.2.1
    (hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
    (hop1KFuel1 (sessionIOBound ℓ qep n))
    rfl rfl

end TransducerAndStaticBounds

/-! ## §3. `hndlHop1FsPrologue` 4-Way Dispatch & Invariant Preservation -/

section PrologueDispatch

@[local simp] private theorem s1_ne_s2 {r : ℕ} : (s1 (r := r)) ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s1, s2] at this; omega
@[local simp] private theorem s1_ne_s3 {r : ℕ} : (s1 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s1, s3] at this; omega
@[local simp] private theorem s1_ne_s4 {r : ℕ} : (s1 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s1, s4] at this; omega
@[local simp] private theorem s2_ne_s3 {r : ℕ} : (s2 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s2, s3] at this; omega
@[local simp] private theorem s2_ne_s4 {r : ℕ} : (s2 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s2, s4] at this; omega
@[local simp] private theorem s3_ne_s4 {r : ℕ} : (s3 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s3, s4] at this; omega
@[local simp] private theorem s0_ne_s1 {r : ℕ} : (s0 (r := r)) ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [s0, s1] at this; omega
@[local simp] private theorem s0_ne_s2 {r : ℕ} : (s0 (r := r)) ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s0, s2] at this; omega
@[local simp] private theorem s0_ne_s3 {r : ℕ} : (s0 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s0, s3] at this; omega
@[local simp] private theorem s0_ne_s4 {r : ℕ} : (s0 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s0, s4] at this; omega
@[local simp] private theorem emb8_ne_s0 {r : ℕ} (j : Fin r) : emb8 j ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s0] at this; omega
@[local simp] private theorem emb8_ne_s1 {r : ℕ} (j : Fin r) : emb8 j ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s1] at this; omega
@[local simp] private theorem emb8_ne_s2 {r : ℕ} (j : Fin r) : emb8 j ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s2] at this; omega
@[local simp] private theorem emb8_ne_s3 {r : ℕ} (j : Fin r) : emb8 j ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s3] at this; omega
@[local simp] private theorem emb8_ne_s4 {r : ℕ} (j : Fin r) : emb8 j ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s4] at this; omega
@[local simp] private theorem emb8_ne_s7 {r : ℕ} (j : Fin r) : emb8 j ≠ s7 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s7] at this; omega

/-- Helper: `PureExec` for a single `.const` instruction. -/
private theorem pureExec_const_h {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {dst val : ℕ} {hdst : dst < r}
    (hp : p[c.pc]? = some (.const ⟨dst, hdst⟩ val))
    (hFit : Fits w val) (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := c.pc + 1, data := c.data.set ⟨dst, hdst⟩ val, time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := c.pc + 1, data := c.data.set ⟨dst, hdst⟩ val, time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by unfold ramStepWithin ramInstrPreCost ramStep; rw [hp]; simp [hFit, ht])
    (PureExec.refl _)

/-- Helper: `PureExec` for a single `.load` instruction whose address is already touched. -/
private theorem pureExec_load_h {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {dst addr : Fin r}
    (hp : p[c.pc]? = some (.load dst addr))
    (hTch : c.data.regs addr ∈ c.touched)
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := c.pc + 1, data := c.data.set dst (c.data.mem (c.data.regs addr)),
        time := c.time + 1 } := by
  have hIns : insert (c.data.regs addr) c.touched = c.touched := Finset.insert_eq_of_mem hTch
  exact PureExec.step
    (c₁ := { c with
      pc := c.pc + 1, data := c.data.set dst (c.data.mem (c.data.regs addr)),
      time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by unfold ramStepWithin ramInstrPreCost ramStep; rw [hp]; simp [ht, hIns])
    (PureExec.refl _)

/-- Helper: `PureExec` for a single `.bin .and` instruction. -/
private theorem pureExec_and_h {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {dst a b : Fin r}
    (hp : p[c.pc]? = some (.bin .and dst a b))
    (hFit : Fits w (c.data.regs a &&& c.data.regs b))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := c.pc + 1, data := c.data.set dst (c.data.regs a &&& c.data.regs b),
        time := c.time + 1 } :=
  PureExec.step
    (c₁ := { c with
      pc := c.pc + 1, data := c.data.set dst (c.data.regs a &&& c.data.regs b),
      time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by
      unfold ramStepWithin ramInstrPreCost ramStep
      rw [hp]
      simp [_root_.MainSecurity.RAMBinOp.eval, hFit, ht])
    (PureExec.refl _)

/-- Helper: `PureExec` for a single `.branch (.eq a b) tgt` instruction. -/
private theorem pureExec_branchEq_h {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {a b : Fin r} {tgt : ℕ}
    (hp : p[c.pc]? = some (.branch (.eq a b) tgt))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := if decide (c.data.regs a = c.data.regs b) then tgt else c.pc + 1,
        time := c.time + 1 } :=
  PureExec.step
    (c₁ := { c with
      pc := if decide (c.data.regs a = c.data.regs b) then tgt else c.pc + 1,
      time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by unfold ramStepWithin ramInstrPreCost ramStep; rw [hp]; simp [ht])
    (PureExec.refl _)

/-- Helper: `PureExec` for a single `.jump tgt` instruction. -/
private theorem pureExec_jump_h {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {tgt : ℕ}
    (hp : p[c.pc]? = some (.jump tgt))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c { c with pc := tgt, time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := tgt, time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by unfold ramStepWithin ramInstrPreCost ramStep; rw [hp]; simp [ht])
    (PureExec.refl _)

/-- Deterministic step upper bound for `hndlHop1FsPrologue` dispatch on `gq`. -/
@[expose] def hndlHop1FsPrologueSteps {S : Setup} {ℓ : ℕ} : (BhCliGA S ℓ).Domain → ℕ
  | .inl _ => 14
  | .inr gInr => 4 * (BitCodec.encode (Sum.inr gInr : (BhCliGA S ℓ).Domain)).length + 4506

/-- **4-way deterministic dispatch of `hndlHop1FsPrologue w qStart corrBase`:**
executes pure read-only prologue instructions (zero memory writes, preserving all `emb8` registers
and all `< corrBase` touched addresses) and lands at:
* `pc = 78` (`revDhHandlerCode`) in `≤ 14` steps when `gq = .inl (.inl .revealDhSecrets)`;
* `pc = 73` (`corrHandlerCode`) in `≤ 4 * bs.length + 4506` steps when `gq = .inr ⟨i, .inl _⟩`
  with `i < qStart` and `mem[corrBase + i] ≠ 0`;
* `pc = 112` (`shiftLift8 112 R₁.handleP.dropLast`) with `s7 = i` (if `i < qStart`) or
  `qStart ≤ s7` (if `qStart ≤ i`) when `gq = .inr ⟨i, .inr _⟩` (`SM.corr`);
* `pc = 112` with `qStart ≤ s7` on all other queries! -/
theorem hndlHop1FsPrologue_dispatch {S : Setup} {ℓ r w qStart corrBase T S_mem : ℕ}
    {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hPre : ∀ j < 112, p[j]? = (hndlHop1FsPrologue (r := r) w qStart corrBase)[j]?)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hQStartPow : qStart ≤ 2 ^ (w - 2))
    (hFitCorrEnd : Fits w (corrBase + qStart))
    (gq : (BhCliGA S ℓ).Domain)
    (hFitLen : Fits w (BitCodec.encode gq).length)
    (c : RAMCfg (r + 8)) (hpc : c.pc = 0)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S_mem) (hBaseMem : memOK touchedBase)
    (hSub : c.touched ⊆ touchedBase)
    (hCorrTch : ∀ k < qStart, corrBase + k ∈ touchedBase)
    (hInTch : Finset.range (wordsFor w (BitCodec.encode gq).length + 1) ⊆ c.touched)
    (hMem0 : c.data.mem 0 = (BitCodec.encode gq).length)
    (hMemW : ∀ j < wordsFor w (BitCodec.encode gq).length,
      c.data.mem (1 + j) = (packBits w (BitCodec.encode gq)).getD j 0)
    (hTime : c.time + hndlHop1FsPrologueSteps gq ≤ T) :
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ hndlHop1FsPrologueSteps gq ∧
      PureExec w T S_mem memOK p steps c c' ∧
      c'.data.mem = c.data.mem ∧
      c'.touched ⊆ touchedBase ∧
      (∀ a < corrBase, a ∈ c'.touched ↔ a ∈ c.touched) ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + steps ∧
      c'.queries = c.queries ∧
      (match gq with
      | .inl (.inl .revealDhSecrets) => c'.pc = 78
      | .inr ⟨i, .inl _⟩ =>
          if i < qStart ∧ c.data.mem (corrBase + i) ≠ 0 then
            c'.pc = 73
          else
            c'.pc = 112 ∧ qStart ≤ c'.data.regs s7
      | .inr ⟨i, .inr _⟩ =>
          c'.pc = 112 ∧
          (i < qStart → c'.data.regs s7 = i) ∧
          (qStart ≤ i → qStart ≤ c'.data.regs s7)
      | _ => c'.pc = 112 ∧ qStart ≤ c'.data.regs s7) := by
  let bs := BitCodec.encode gq
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFitW : Fits w w := Nat.lt_two_pow_self
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide) hPow64
  have hFit12 : Fits w 12 := lt_of_lt_of_le (by decide) hPow64
  have hFit884 : Fits w 884 := lt_of_lt_of_le (by decide) hPow64
  have hFitQStart : Fits w qStart := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hCard : c.touched.card ≤ S_mem := le_trans (Finset.card_le_card hSub) hBaseCard
  have hMemOK : memOK c.touched := hMemMono _ _ hSub hBaseMem
  have hBsPos : 0 < bs.length := by
    rcases gq with a | b <;> (change 0 < (_ :: _).length; simp)
  have hWfPos : 0 < wordsFor w bs.length := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    exact Nat.div_pos (by omega) hw0
  have h0Tch : 0 ∈ c.touched := hInTch (Finset.mem_range.mpr (by omega))
  have h1Tch : 1 ∈ c.touched := hInTch (Finset.mem_range.mpr (by dsimp only [bs] at hWfPos; omega))
  have hT6 : c.time + 6 ≤ T := by
    rcases gq with _ | _ <;> dsimp only [hndlHop1FsPrologueSteps] at hTime <;> omega
  -- Execute PC 0..5: load len (`s1`), load word0 (`s3`), extract bit0 (`s4 := s3 &&& 1`), branch eq 1 → 14
  have hp0 : p[c.pc]? = some (.const s0 0) := by rw [hpc]; exact hPre 0 (by decide)
  have e0 := pureExec_const_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp0 hFit0 (by omega) hCard hMemOK
  set c1 := { c with pc := c.pc + 1, data := c.data.set s0 0, time := c.time + 1 }
  have hp1 : p[c1.pc]? = some (.load s1 s0) := by
    have : c1.pc = 1 := by dsimp [c1]; omega
    rw [this]; exact hPre 1 (by decide)
  have e1 := pureExec_load_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp1
    (by simp [c1, RAMData.set, h0Tch]) (by dsimp [c1]; omega) hCard hMemOK
  set c2 := { c1 with
              pc := c1.pc + 1, data := c1.data.set s1 (c1.data.mem (c1.data.regs s0)),
              time := c1.time + 1 }
  have hp2 : p[c2.pc]? = some (.const s2 1) := by
    have : c2.pc = 2 := by dsimp [c2, c1]; omega
    rw [this]; exact hPre 2 (by decide)
  have e2 := pureExec_const_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp2 hFit1
    (by dsimp [c2, c1]; omega) hCard hMemOK
  set c3 := { c2 with pc := c2.pc + 1, data := c2.data.set s2 1, time := c2.time + 1 }
  have hp3 : p[c3.pc]? = some (.load s3 s2) := by
    have : c3.pc = 3 := by dsimp [c3, c2, c1]; omega
    rw [this]; exact hPre 3 (by decide)
  have e3 := pureExec_load_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp3
    (by simp [c3, c2, c1, RAMData.set, h1Tch]) (by dsimp [c3, c2, c1]; omega) hCard hMemOK
  set c4 := { c3 with
              pc := c3.pc + 1, data := c3.data.set s3 (c3.data.mem (c3.data.regs s2)),
              time := c3.time + 1 }
  have hs1_4 : c4.data.regs s1 = bs.length := by
    simp [c4, c3, c2, c1, RAMData.set, hMem0, bs]
  have hs2_4 : c4.data.regs s2 = 1 := by
    simp [c4, c3, RAMData.set]
  have hs3_4 : c4.data.regs s3 = (packBits w bs).getD 0 0 := by
    simp [c4, c3, c2, c1, RAMData.set, hMemW 0 hWfPos, bs]
  have hAndFit : Fits w (c4.data.regs s3 &&& c4.data.regs s2) := by
    rw [hs2_4]
    have hLe : (c4.data.regs s3 &&& 1) ≤ 1 := by
      rw [Nat.and_one_is_mod]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    exact lt_of_le_of_lt hLe hFit1
  have hp4 : p[c4.pc]? = some (.bin .and s4 s3 s2) := by
    have : c4.pc = 4 := by dsimp [c4, c3, c2, c1]; omega
    rw [this]; exact hPre 4 (by decide)
  have e4 := pureExec_and_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp4 hAndFit
    (by dsimp [c4, c3, c2, c1]; omega) hCard hMemOK
  set c5 := { c4 with
              pc := c4.pc + 1, data := c4.data.set s4 (c4.data.regs s3 &&& c4.data.regs s2),
              time := c4.time + 1 }
  have hp5 : p[c5.pc]? = some (.branch (.eq s4 s2) 14) := by
    have : c5.pc = 5 := by dsimp [c5, c4, c3, c2, c1]; omega
    rw [this]; exact hPre 5 (by decide)
  have e5 := pureExec_branchEq_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp5
    (by dsimp [c5, c4, c3, c2, c1]; omega) hCard hMemOK
  set c6 := { c5 with
              pc := if decide (c5.data.regs s4 = c5.data.regs s2) then 14 else c5.pc + 1,
              time := c5.time + 1 }
  have e06 : PureExec w T S_mem memOK p 6 c c6 :=
    ((((e0.trans e1).trans e2).trans e3).trans e4).trans e5
  have hemb6 : ∀ j : Fin r, c6.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
    simp [c6, c5, c4, c3, c2, c1, RAMData.set]
  have hBit0 : c5.data.regs s4 = if bs.headD false then 1 else 0 := by
    have h4eq : c5.data.regs s4 = (packBits w bs).getD 0 0 &&& 1 := by
      simp [c5, RAMData.set, hs3_4, hs2_4]
    rw [h4eq, Nat.and_one_is_mod]
    have htb := RamGadgets.testBit_packBits_getD hw0 bs 0
    simp only [Nat.zero_div, Nat.zero_mod] at htb
    have hHead : bs.getD 0 false = bs.headD false := by cases bs <;> rfl
    rw [hHead] at htb
    rw [Nat.testBit_zero] at htb
    rcases Nat.mod_two_eq_zero_or_one ((packBits w bs).getD 0 0) with h0 | h1
    · rw [h0] at htb ⊢
      have hf : bs.headD false = false := by simpa using htb.symm
      rw [hf]; rfl
    · rw [h1] at htb ⊢
      have ht : bs.headD false = true := by simpa using htb.symm
      rw [ht]; rfl
  have hs2_5 : c5.data.regs s2 = 1 := by simp [c5, RAMData.set, hs2_4]
  have hs1_6 : c6.data.regs s1 = bs.length := by simp [c6, c5, RAMData.set, hs1_4]
  have hs3_6 : c6.data.regs s3 = (packBits w bs).getD 0 0 := by simp [c6, c5, RAMData.set, hs3_4]
  rcases gq with gInl | ⟨i, sq⟩
  · -- Left summand: `bs = false :: ...`, bit 0 is `0`, lands at pc 6
    dsimp only [hndlHop1FsPrologueSteps] at hTime ⊢
    have hHeadF : bs.headD false = false := rfl
    have hpc6 : c6.pc = 6 := by
      dsimp [c6]; rw [hBit0, hHeadF, hs2_5]; dsimp [c5, c4, c3, c2, c1]; omega
    have hp6 : p[c6.pc]? = some (.const s4 12) := by rw [hpc6]; exact hPre 6 (by decide)
    have e6 := pureExec_const_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp6 hFit12
      (by dsimp [c6, c5, c4, c3, c2, c1] at hTime ⊢; omega) hCard hMemOK
    set c7 := { c6 with pc := c6.pc + 1, data := c6.data.set s4 12, time := c6.time + 1 }
    have hp7 : p[c7.pc]? = some (.branch (.eq s1 s4) 10) := by
      have : c7.pc = 7 := by dsimp [c7]; omega
      rw [this]; exact hPre 7 (by decide)
    have e7 := pureExec_branchEq_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp7
      (by dsimp [c7, c6, c5, c4, c3, c2, c1] at hTime ⊢; omega) hCard hMemOK
    set c8 := { c7 with
                pc := if decide (c7.data.regs s1 = c7.data.regs s4) then 10 else c7.pc + 1,
                time := c7.time + 1 }
    have e08 : PureExec w T S_mem memOK p 8 c c8 := (e06.trans e6).trans e7
    have hs1_7 : c7.data.regs s1 = bs.length := by simp [c7, RAMData.set, hs1_6]
    have hs4_7 : c7.data.regs s4 = 12 := by simp [c7, RAMData.set]
    have hRevIff : (bs.length = 12 ∧ (packBits w bs).getD 0 0 = 884) ↔
        gInl = .inl .revealDhSecrets := by
      have h1 := revDh_iff_len_word (S := S) (w := w) (by omega)
        (.inl gInl : (BhCliGA S ℓ).Domain)
      simpa [bs] using h1
    by_cases hLen12 : bs.length = 12
    · -- Branch taken to pc 10: check `s3 == 884`
      have hpc8 : c8.pc = 10 := by dsimp [c8]; rw [hs1_7, hs4_7, hLen12]; rfl
      have hp10 : p[c8.pc]? = some (.const s4 884) := by rw [hpc8]; exact hPre 10 (by decide)
      have e10 := pureExec_const_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp10 hFit884
        (by dsimp [c8, c7, c6, c5, c4, c3, c2, c1] at hTime ⊢; omega) hCard hMemOK
      set c11 := { c8 with pc := c8.pc + 1, data := c8.data.set s4 884, time := c8.time + 1 }
      have hp11 : p[c11.pc]? = some (.branch (.eq s3 s4) 78) := by
        have : c11.pc = 11 := by dsimp [c11]; omega
        rw [this]; exact hPre 11 (by decide)
      have e11 := pureExec_branchEq_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp11
        (by dsimp [c11, c8, c7, c6, c5, c4, c3, c2, c1] at hTime ⊢; omega) hCard hMemOK
      set c12 := { c11 with
                   pc := if decide (c11.data.regs s3 = c11.data.regs s4) then 78 else c11.pc + 1,
                   time := c11.time + 1 }
      have e012 : PureExec w T S_mem memOK p 10 c c12 := (e08.trans e10).trans e11
      have hs3_11 : c11.data.regs s3 = (packBits w bs).getD 0 0 := by
        simp [c11, c8, c7, RAMData.set, hs3_6]
      have hs4_11 : c11.data.regs s4 = 884 := by simp [c11, RAMData.set]
      by_cases hW884 : (packBits w bs).getD 0 0 = 884
      · have hRev : gInl = .inl .revealDhSecrets := hRevIff.mp ⟨hLen12, hW884⟩
        subst hRev
        refine ⟨10, c12, by omega, e012, rfl, hSub, fun _ _ => Iff.rfl,
          fun j => by simp [c12, c11, c8, c7, RAMData.set, hemb6 j],
          by dsimp [c12, c11, c8, c7, c6, c5, c4, c3, c2, c1], rfl, ?_⟩
        dsimp [c12]; rw [hs3_11, hs4_11, hW884]; rfl
      · have hNotRev : gInl ≠ .inl .revealDhSecrets := fun h => hW884 (hRevIff.mpr h).2
        have hpc12 : c12.pc = 12 := by
          dsimp [c12]; rw [hs3_11, hs4_11]
          simp only [hW884, decide_false, Bool.false_eq_true, ↓reduceIte]
          dsimp [c11]; omega
        have hp12 : p[c12.pc]? = some (.const s7 qStart) := by rw [hpc12]; exact hPre 12 (by decide)
        have e12 := pureExec_const_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp12 hFitQStart
          (by dsimp [c12, c11, c8, c7, c6, c5, c4, c3, c2, c1] at hTime ⊢; omega) hCard hMemOK
        set c13 := { c12 with pc := c12.pc + 1, data := c12.data.set s7 qStart, time := c12.time + 1 }
        have hp13 : p[c13.pc]? = some (.jump 112) := by
          have : c13.pc = 13 := by dsimp [c13]; omega
          rw [this]; exact hPre 13 (by decide)
        have e13 := pureExec_jump_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp13
          (by dsimp [c13, c12, c11, c8, c7, c6, c5, c4, c3, c2, c1] at hTime ⊢; omega) hCard hMemOK
        set cEnd := { c13 with pc := 112, time := c13.time + 1 }
        refine ⟨12, cEnd, by omega, (e012.trans e12).trans e13, rfl, hSub, fun _ _ => Iff.rfl,
          fun j => by simp [cEnd, c13, c12, c11, c8, c7, RAMData.set, hemb6 j],
          by dsimp [cEnd, c13, c12, c11, c8, c7, c6, c5, c4, c3, c2, c1], rfl, ?_⟩
        have hEnd : cEnd.pc = 112 ∧ qStart ≤ cEnd.data.regs s7 :=
          ⟨rfl, by simp [cEnd, c13, RAMData.set]⟩
        rcases gInl with kq | cq
        · cases kq with
          | revealDhSecrets => exact absurd rfl hNotRev
          | _ => exact hEnd
        · exact hEnd
    · -- Length ≠ 12: set `s7 := qStart` at pc 8 and jump to pc 112 at pc 9
      have hNotRev : gInl ≠ .inl .revealDhSecrets := fun h => hLen12 (hRevIff.mpr h).1
      have hpc8 : c8.pc = 8 := by
        dsimp [c8]; rw [hs1_7, hs4_7]
        simp only [hLen12, decide_false, Bool.false_eq_true, ↓reduceIte]
        dsimp [c7]; omega
      have hp8 : p[c8.pc]? = some (.const s7 qStart) := by rw [hpc8]; exact hPre 8 (by decide)
      have e8 := pureExec_const_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp8 hFitQStart
        (by dsimp [c8, c7, c6, c5, c4, c3, c2, c1] at hTime ⊢; omega) hCard hMemOK
      set c9 := { c8 with pc := c8.pc + 1, data := c8.data.set s7 qStart, time := c8.time + 1 }
      have hp9 : p[c9.pc]? = some (.jump 112) := by
        have : c9.pc = 9 := by dsimp [c9]; omega
        rw [this]; exact hPre 9 (by decide)
      have e9 := pureExec_jump_h (w := w) (T := T) (S := S_mem) (memOK := memOK) hp9
        (by dsimp [c9, c8, c7, c6, c5, c4, c3, c2, c1] at hTime ⊢; omega) hCard hMemOK
      set cEnd := { c9 with pc := 112, time := c9.time + 1 }
      refine ⟨10, cEnd, by omega, (e08.trans e8).trans e9, rfl, hSub, fun _ _ => Iff.rfl,
        fun j => by simp [cEnd, c9, c8, c7, RAMData.set, hemb6 j],
        by dsimp [cEnd, c9, c8, c7, c6, c5, c4, c3, c2, c1], rfl, ?_⟩
      have hEnd : cEnd.pc = 112 ∧ qStart ≤ cEnd.data.regs s7 :=
        ⟨rfl, by simp [cEnd, c9, RAMData.set]⟩
      rcases gInl with kq | cq
      · cases kq with
        | revealDhSecrets => exact absurd rfl hNotRev
        | _ => exact hEnd
      · exact hEnd
  · -- Right summand `.inr ⟨i, sq⟩`: bit 0 is `1`, jumps to pc 14 (`scanSmGuardCode w qStart corrBase 14 73 112`)
    dsimp only [hndlHop1FsPrologueSteps] at hTime ⊢
    have hHeadT : bs.headD false = true := rfl
    have hpc6 : c6.pc = 14 := by dsimp [c6]; rw [hBit0, hHeadT, hs2_5]; rfl
    have hTailPos : 0 < (BitCodec.encode sq).length := by
      rcases sq with _ | _ <;> (change 0 < (_ :: _).length; simp)
    have hBsEq : bs = true :: BitCodec.encode i ++ BitCodec.encode sq := rfl
    have hSliceScan : ∀ j < 59, p[14 + j]? = (scanSmGuardCode (r := r) w qStart corrBase 14 73 112)[j]? := by
      intro j hj
      rw [hPre (14 + j) (by omega)]
      unfold hndlHop1FsPrologue
      have hL0 : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
          .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 qStart, .jump 112,
          .const s4 884, .branch (.eq s3 s4) 78, .const s7 qStart, .jump 112] : RAMProgram (r + 8)).length = 14 := rfl
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), hL0,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hj])]
    have hc6t : c6.time = c.time + 6 := rfl
    have hc6mem : c6.data.mem = c.data.mem := rfl
    have hTimeBs : c.time + (4 * bs.length + 4506) ≤ T := hTime
    have hAdd6 : ∀ a b : ℕ, a + 6 + 4 * b + 4500 = a + (4 * b + 4506) := fun a b => by omega
    have hLe6 : ∀ a b : ℕ, a ≤ 4 * b + 4500 → 6 + a ≤ 4 * b + 4506 := fun a b h => by omega
    have hScanTime : c6.time + 4 * bs.length + 4500 ≤ T := by
      rw [hc6t, hAdd6]; exact hTimeBs
    obtain ⟨stepsS, cEnd, hStepsS, eScan, hmemEnd, htchSubEnd, htchLtEnd, hembEnd, htimeEnd, hqEnd, hDispEnd⟩ :=
      scanSmGuardCode_exec (T := T) (S := S_mem) (memOK := memOK) hMemMono p hSliceScan
        hw64 hw192 hQStartPow hFitCorrEnd i (BitCodec.encode sq) bs hBsEq hTailPos hFitLen hFitW
        c6 hpc6 touchedBase hBaseCard hBaseMem hSub hInTch (hCorrTch i) hMemW hScanTime
    refine ⟨6 + stepsS, cEnd, hLe6 stepsS bs.length hStepsS,
      e06.trans eScan,
      hmemEnd, htchSubEnd, htchLtEnd, fun j => (hembEnd j).trans (hemb6 j),
      by rw [htimeEnd, hc6t]; omega, hqEnd, ?_⟩
    rw [hc6mem] at hDispEnd
    rcases sq with sqL | sqR
    · have hH : (BitCodec.encode (Sum.inl sqL : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)).headD false = false := rfl
      simpa [hH] using hDispEnd
    · have hH : (BitCodec.encode (Sum.inr sqR : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)).headD false = true := rfl
      simpa [hH] using hDispEnd

end PrologueDispatch

/-! ## §4. Phase Halting, Canonical Queries & `hndlHop1_flatStage1_bundle` -/

section Stage1Bundle

/-- Bad queries forbidden on non-`.revealDhSecrets` inputs to `R₁.handleP`: only
`.inr (.inl (.inl .revealDhSecrets))` (real `SM.corr` queries are now permitted!). -/
private def isBadInnerHop1Q {S : Setup} {ℓ : ℕ} :
    (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → Bool
  | .inr (.inl (.inl .revealDhSecrets)) => true
  | _ => false

private theorem cast_inj_eq_h {α β : Type} (h : α = β) {u v : α} (huv : cast h u = cast h v) : u = v := by
  cases h; exact huv

private theorem toAtomicVal_ofAtomicVal_h (ℓ : ℕ)
    (t : _root_.ReductionDsl.Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))
    (y : (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy
      (S₁ := CryptoVerification.E2E.Costed.e2eSig ℓ)
      (S₂ := _root_.ReductionDsl.atomicSig ℓ X25519Pt)
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort t).denote) :
    Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt t
      (ofAtomicVal ℓ X25519Pt t y) = y :=
  cast_inj_eq_h (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy_ιSort_denote ℓ X25519Pt t)
    (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.cast_toVal_ιSort ℓ X25519Pt t
      (ofAtomicVal ℓ X25519Pt t y))

private theorem hndl_fLeftOp_h (ℓ : ℕ) :
    ∀ (o : (CryptoVerification.E2E.Costed.e2eAdapterOps ℓ x25519DecT x25519EncT).Op)
      (ho : IsPureLeftOp ℓ o),
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT).fOp o =
        Sum.inl (match o, ho with
          | .inl p, _ => Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιPureOp p
          | .inr _, ho => False.elim ho) := by
  intro o ho
  rcases o with p | _
  · cases p <;> first | exact False.elim ho | rfl
  · exact False.elim ho

private theorem hndl_modelAdapterTbl_post_isInl (S : Setup) (ℓ : ℕ) :
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.TblPostOps
      Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl (BhG S ℓ)
        (Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds.adapterBaseMP ℓ)) :=
  Computational.Proofs.WordRAM.Compile.LiftOpsOn.tblPostOps_of_opFree fun o e he => by
    rcases o with _ | o₂
    · simp [Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.adapterTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none'] at he
    · cases o₂ <;> cases he <;> rfl

/-- Local 5-stage `SimplePipeline` matching `CliHop1Analysis.cliHop1Pipeline` (read-only). -/
private noncomputable def hndlHop1Pipeline (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) : SimplePipeline where
  S₁ := CryptoVerification.E2E.Costed.e2eSig ℓ
  S₂ := _root_.ReductionDsl.atomicSig ℓ X25519Pt
  O₁ := CryptoVerification.E2E.Costed.e2eAdapterOps ℓ x25519DecT x25519EncT
  O₂ := _root_.ReductionDsl.atomicPureOps ℓ X25519Pt
  O₃ := _root_.ReductionDsl.atomicCurveCheckOps ℓ x25519DecT x25519EncT
  ι := _
  T := unifSpec + BhG S ℓ
  ι' := _
  To := unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)
  I₁ := CryptoVerification.E2E.Costed.e2eAdapterIface S ℓ CryptoVerification.E2E.BHDRCtlQuery.startDR
  I₂ := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt
  H := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT
  HI := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt
  PLeft := IsPureLeftOp ℓ
  fLeftOp := fun o ho => match o, ho with
    | .inl p, _ => Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιPureOp p
    | .inr _, ho => False.elim ho
  hLeftOp := hndl_fLeftOp_h ℓ
  ofDen := fun b y => cast (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy_ιSort_denote ℓ X25519Pt (.base b)) y
  ofDen_toDen := fun b x => Computational.Proofs.E2E.Dsl.AtomicLiftDefs.cast_toVal_ιSort ℓ X25519Pt (.base b) x
  toDen_ofDen := fun b y => toAtomicVal_ofAtomicVal_h ℓ (.base b) y
  fS := Computational.Proofs.WordRAM.Form1.ReSampModelLink.atomicSampFn ℓ X25519Pt w hw0
  Emb := Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ X25519Pt (BhG S ℓ)
  tbl := Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl (BhG S ℓ)
    (Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds.adapterBaseMP ℓ)
  stbl := Computational.Proofs.ReductionDsl.OpQuerySess.noStbl
    (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)
  Rt := Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterRest ℓ X25519Pt (BhG S ℓ)
  hTblNone := fun o ho => by rcases o with _ | _ <;> [rfl; exact nomatch ho]
  hPostInl := fun c => by
    refine (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_inlR _ _ _).2 ?_
    exact Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_liftC_of_untabled
      (hndl_modelAdapterTbl_post_isInl S ℓ)
      (fun o hNone => by
        rcases o with _ | o₂
        · trivial
        · cases o₂ <;> simp [Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.adapterTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] at hNone)
      _

private theorem pSat_init_eq_lift_h (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1PureSat S ℓ b qStart w hw0).init =
      (hndlHop1Pipeline S ℓ w hw0).liftComp
        (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
          x25519DecT x25519EncT).init := rfl

private theorem pSat_handle_eq_lift_h (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1PureSat S ℓ b qStart w hw0).handle =
      (hndlHop1Pipeline S ℓ w hw0).liftComp
        (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
          x25519DecT x25519EncT).handle := by
  have hAt : (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
        S ℓ b qStart x25519DecT x25519EncT).handle =
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT)
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt)
        (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
          S ℓ b qStart x25519DecT x25519EncT).handle := by
    dsimp only [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction]
    exact Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.castCompCtx_eq_self _ _ _
  change (hndlHop1Pipeline S ℓ w hw0).liftMidComp
      (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
        S ℓ b qStart x25519DecT x25519EncT).handle = _
  rw [hAt]; rfl

private theorem pSat_finish_eq_lift_h (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1PureSat S ℓ b qStart w hw0).finish =
      (hndlHop1Pipeline S ℓ w hw0).liftComp
        (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
          x25519DecT x25519EncT).finish := rfl

private theorem simpleComp_cliAdapterHop1Prog_h (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    let R := Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
      x25519DecT x25519EncT
    SimpleComp R.init ∧ SimpleComp R.handle ∧ SimpleComp R.finish := by
  refine ⟨trivial, ?_, trivial⟩
  simp only [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog,
    Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Handle,
    Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterKiOrCtlArmHop1,
    Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterSmDispatch,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterTrArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterChArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterDlArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterIjArm,
    Computational.Proofs.E2E.Dsl.TablesHonest.adapterCrArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliQuery, SimpleComp, and_self]

private theorem compOps_cliAdapterHop1Prog_h (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    let R := Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
      x25519DecT x25519EncT
    CompOps (IsPureLeftOp ℓ) R.init ∧ CompOps (IsPureLeftOp ℓ) R.handle ∧
      CompOps (IsPureLeftOp ℓ) R.finish :=
  Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart

private def clampSatGq_h {S : Setup} {ℓ : ℕ} (w : ℕ) : (BhCliGA S ℓ).Domain → (BhCliGA S ℓ).Domain
  | .inl q => .inl q
  | .inr ⟨i, sq⟩ => .inr ⟨min i (2 ^ (w - 2)), sq⟩

private theorem qenc_sat_eq_toAtomicVal_h (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq =
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
        (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).Q
        ((CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).qenc
          (clampSatGq_h w gq)) := by
  have hsat : (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq =
      (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (clampSatGq_h w gq) := by
    cases gq <;> rfl
  have h0 := (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt).qenc_eq
    (clampSatGq_h w gq)
  have hQ_rfl : (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt).Q_eq = rfl :=
    Subsingleton.elim _ _
  rw [hQ_rfl] at h0; exact hsat.trans h0

private theorem rdec_sat_toAtomicVal_h (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain)
    (r : (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).R.denote) :
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
        (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).R r) =
    (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).rdec gq r := by
  have h0 := (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt).rdec_eq gq r
  have hR_rfl : (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt).R_eq = rfl :=
    Subsingleton.elim _ _
  rw [hR_rfl] at h0; exact h0

private theorem rho_handle_state_eq_mapEnv_h (S : Setup) (ℓ w : ℕ)
    (s : (hop1SatStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain) :
    (Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) :
        Env [hop1SatStateTy S ℓ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]) =
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapEnv
        (S₁ := CryptoVerification.E2E.Costed.e2eSig ℓ)
        (S₂ := _root_.ReductionDsl.atomicSig ℓ X25519Pt)
        (Γ := [Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ,
          (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).Q])
        Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toDen ℓ X25519Pt)
        (.cons (ofAtomicVal ℓ X25519Pt (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ) s)
          (.cons ((CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).qenc
            (clampSatGq_h w gq)) .nil)) := by
  dsimp only [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapEnv]
  congr 1
  · exact (toAtomicVal_ofAtomicVal_h ℓ _ s).symm
  · congr 1
    exact qenc_sat_eq_toAtomicVal_h S ℓ w gq

private def atCodRank_h {ℓ : ℕ} : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ X25519Pt) → ℕ
  | .sum _ _ => 0
  | _ => 1

private theorem adapterIfaceHom_fTag_ki_iff (S : Setup) (ℓ : ℕ)
    (g : CryptoVerification.E2E.Costed.E2EAdapterTag) :
    (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag g = .ki ↔ g = .ki := by
  have hc := congrArg atCodRank_h
    ((Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).qCod_eq g)
  generalize (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag g = t at hc ⊢
  cases g <;> cases t <;> first
    | (constructor <;> intro h <;> cases h <;> rfl)
    | (dsimp only [atCodRank_h, CryptoVerification.E2E.Costed.e2eAdapterIface,
        CryptoVerification.E2E.e2eBhAdapterIface, _root_.ReductionDsl.e2eAdapterIface,
        CryptoVerification.E2E.Costed.keyIndRT, _root_.ReductionDsl.keyIndRT,
        Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hc; cases hc)

private theorem compQFit_of_queriesIn_simple {S₀ : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I)
    {P : I.Tag → Prop} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hPQ : ∀ g x, P g → Q g x) :
    ∀ {Γ : List (_root_.ReductionDsl.Ty S₀)} {t : _root_.ReductionDsl.Ty S₀}
      (cm : _root_.ReductionDsl.Comp O I Γ t),
      SimpleComp cm → Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn P cm →
      ∀ ρ : Env Γ, compQFit A Q cm ρ
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .query g e, _, hU, ρ => hPQ g (e.eval ρ) hU
  | _, _, .bind c k, hs, hU, ρ =>
      ⟨compQFit_of_queriesIn_simple A hPQ c hs.1 hU.1 ρ,
       fun x _ => compQFit_of_queriesIn_simple A hPQ k hs.2 hU.2 (.cons x ρ)⟩
  | _, _, .ite b c d, hs, hU, ρ => by
      dsimp only [compQFit]; split_ifs
      · exact compQFit_of_queriesIn_simple A hPQ c hs.1 hU.1 ρ
      · exact compQFit_of_queriesIn_simple A hPQ d hs.2 hU.2 ρ
  | _, _, .caseOpt e n s, hs, hU, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_of_queriesIn_simple A hPQ n hs.1 hU.1 ρ
      · exact compQFit_of_queriesIn_simple A hPQ s hs.2 hU.2 _
  | _, _, .caseSum e l r, hs, hU, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_of_queriesIn_simple A hPQ l hs.1 hU.1 _
      · exact compQFit_of_queriesIn_simple A hPQ r hs.2 hU.2 _
  | _, _, .sample _ _, hs, _, _ | _, _, .iter _ _ _, hs, _, _
  | _, _, .findM _ _ _, hs, _, _ | _, _, .anyM _ _ _, hs, _, _
  | _, _, .mapM _ _ _, hs, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _
  | _, _, .foldM _ _ _ _, hs, _, _ => nomatch hs

/-- On ANY `gq ≠ .inl (.inl .revealDhSecrets)` (including `SM.corr`!),
`(hndlHop1Pipeline ...).liftComp (cliAdapterHop1Prog ...).handle` never emits `.revealDhSecrets`. -/
private theorem pSat_handle_noBad_wireQDom_full (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (s : (hop1SatStateTy S ℓ).denote)
    (gq : (BhCliGA S ℓ).Domain)
    (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    WireQDom
      (adapterCompileIfaceR S ℓ w hw0) A
      (fun g x => isBadInnerHop1Q ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
      (wireEval
        ((hndlHop1Pipeline S ℓ w hw0).liftComp
          (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
            x25519DecT x25519EncT).handle)
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  let P := hndlHop1Pipeline S ℓ w hw0
  change WireQDom P.IComp A _ (wireEval _ (Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) :
    Env [hop1SatStateTy S ℓ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]))
  rw [rho_handle_state_eq_mapEnv_h S ℓ w s gq]
  refine P.wireQDom_liftComp_of_compQFit A
    (fun g x => isBadInnerHop1Q ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
    (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
      x25519DecT x25519EncT).handle
    (simpleComp_cliAdapterHop1Prog_h S ℓ b qStart).2.1
    (compOps_cliAdapterHop1Prog_h S ℓ b qStart).2.1 _ ?_
  let Q := P.pullQDom (fun g x => isBadInnerHop1Q ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
  let eA := P.pullAns A
  let safeTag : CryptoVerification.E2E.Costed.E2EAdapterTag → Prop
    | .ki => False
    | _ => True
  have hSafe : ∀ (g : CryptoVerification.E2E.Costed.E2EAdapterTag)
      (x : ((CryptoVerification.E2E.Costed.e2eAdapterIface S ℓ CryptoVerification.E2E.BHDRCtlQuery.startDR).dom g).denote),
      safeTag g → Q g x := by
    intro g x hg
    have hNeKi : (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag g ≠ .ki := by
      intro hEq
      have := (adapterIfaceHom_fTag_ki_iff S ℓ g).1 hEq
      subst this; exact hg
    dsimp only [Q, SimplePipeline.pullQDom]
    have hT : P.toCompTag g = .inl (.inr (.inr
        ((Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag g))) := rfl
    generalize P.toCompTag_dom_eq g = hd
    revert hd; rw [hT]
    cases hTag : (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag g
    · exact absurd hTag hNeKi
    all_goals (intro _; rfl)
  have hOfSafe : ∀ {Γ : List (_root_.ReductionDsl.Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
      {t : _root_.ReductionDsl.Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
      (cm : _root_.ReductionDsl.Comp
        (CryptoVerification.E2E.Costed.e2eAdapterOps ℓ x25519DecT x25519EncT)
        (CryptoVerification.E2E.Costed.e2eAdapterIface S ℓ CryptoVerification.E2E.BHDRCtlQuery.startDR) Γ t)
      (ρ : Env Γ),
      SimpleComp cm →
      Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn safeTag cm →
      compQFit eA Q cm ρ := fun cm ρ hs hU =>
    compQFit_of_queriesIn_simple eA hSafe cm hs hU ρ
  have hGet0 : ∀ {S₀ : _root_.ReductionDsl.Sig} {t : _root_.ReductionDsl.Ty S₀}
      {Γ : List (_root_.ReductionDsl.Ty S₀)} (v : t.denote) (ρ : Env Γ),
      (Env.cons v ρ).get .zero = v := fun _ _ => rfl
  have hGetS : ∀ {S₀ : _root_.ReductionDsl.Sig} {t u : _root_.ReductionDsl.Ty S₀}
      {Γ : List (_root_.ReductionDsl.Ty S₀)} (v : u.denote) (ρ : Env Γ)
      (x : _root_.ReductionDsl.Var Γ t), (Env.cons v ρ).get (.succ x) = ρ.get x := fun _ _ _ => rfl
  -- Case split on `gq`: `.ki` (non-`revealDhSecrets`), `.ctl`, and `.sm` (all 5 arms including `.cr`!)
  rcases gq with (kq | cq) | ⟨i, sq⟩
  · have hKiQ : Q .ki (CryptoVerification.E2E.Costed.keyIndQenc (S := S) (ℓ := ℓ) kq) := by
      have hTag : (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag .ki = .ki :=
        (adapterIfaceHom_fTag_ki_iff S ℓ .ki).2 rfl
      have hT : P.toCompTag .ki = .inl (.inr (.inr .ki)) :=
        congrArg (fun t => (Sum.inl (Sum.inr (Sum.inr t)) : (adapterCompileIfaceR S ℓ w hw0).Tag)) hTag
      dsimp only [Q, SimplePipeline.pullQDom]
      generalize P.toCompTag_dom_eq .ki = hd
      revert hd; rw [hT]; intro hd
      have hCast : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castDen hd
          (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toVal P.H.fSort P.H.toDen _
            (CryptoVerification.E2E.Costed.keyIndQenc (S := S) (ℓ := ℓ) kq)) =
          _root_.ReductionDsl.keyIndQenc (S := S) (ℓ := ℓ) (Pt := X25519Pt) kq := by
        cases hd
        have hToId : ∀ (t : _root_.ReductionDsl.Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))
            (h : (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy
                (S₁ := CryptoVerification.E2E.Costed.e2eSig ℓ)
                (S₂ := _root_.ReductionDsl.atomicSig ℓ X25519Pt)
                Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort t).denote = t.denote)
            (x : t.denote),
            cast h (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt t x) = x :=
          fun t _ x => Computational.Proofs.E2E.Dsl.AtomicLiftDefs.cast_toVal_ιSort ℓ X25519Pt t x
        have h1 := hToId (CryptoVerification.E2E.Costed.keyIndQT (ℓ := ℓ) S) rfl
          (CryptoVerification.E2E.Costed.keyIndQenc (S := S) (ℓ := ℓ) kq)
        have h1' : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
            (CryptoVerification.E2E.Costed.keyIndQT (ℓ := ℓ) S)
            (CryptoVerification.E2E.Costed.keyIndQenc (S := S) (ℓ := ℓ) kq) =
          CryptoVerification.E2E.Costed.keyIndQenc (S := S) (ℓ := ℓ) kq := h1
        change Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
            (CryptoVerification.E2E.Costed.keyIndQT (ℓ := ℓ) S)
            (CryptoVerification.E2E.Costed.keyIndQenc (S := S) (ℓ := ℓ) kq) =
          _root_.ReductionDsl.keyIndQenc (S := S) (ℓ := ℓ) (Pt := X25519Pt) kq
        refine h1'.trans ?_
        cases kq <;> rfl
      rw [hCast]
      cases kq with
      | revealDhSecrets => exact absurd rfl hneRev
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
      | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
      | roQuery _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ => rfl
    dsimp only [P, hndlHop1Pipeline,
      Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog,
      Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Handle,
      Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterKiOrCtlArmHop1,
      clampSatGq_h, CryptoVerification.E2E.Costed.e2eAdapterCodec,
      compQFit, _root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0,
      _root_.ReductionDsl.Expr.v1]
    simp only [hGet0, hGetS]
    split_ifs <;> exact ⟨hKiQ, fun _ _ => trivial⟩
  · cases cq with
    | startDR sid =>
        dsimp only [P, hndlHop1Pipeline,
          Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog,
          Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Handle,
          clampSatGq_h, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec,
          CryptoVerification.E2E.Costed.e2eAdapterCodec, compQFit, _root_.ReductionDsl.Expr.eval]
        simp only [hGet0, hGetS]
        dsimp only [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterKiOrCtlArmHop1,
          compQFit, _root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0]
        simp only [hGet0]
        refine ⟨hSafe .ctl _ trivial, fun x _ => ?_⟩
        cases x with
        | none => exact trivial
        | some _ => dsimp only [compQFit]; split <;> exact trivial
  · dsimp only [P, hndlHop1Pipeline,
      Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog,
      Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Handle,
      clampSatGq_h, CryptoVerification.E2E.Costed.e2eAdapterCodec,
      compQFit, _root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0,
      _root_.ReductionDsl.Expr.v1]
    simp only [hGet0, hGetS]
    split_ifs
    exact hOfSafe _ _
      (by simp [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterSmDispatch,
            Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterTrArm,
            Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterChArm,
            Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterDlArm,
            Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterIjArm,
            Computational.Proofs.E2E.Dsl.TablesHonest.adapterCrArm,
            Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliQuery, SimpleComp])
      (by dsimp only [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterSmDispatch,
            Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterTrArm,
            Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliAdapterTrArmTbl,
            Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterChArm,
            Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliAdapterChArmTbl,
            Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterDlArm,
            Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliAdapterDlArmTbl,
            Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterIjArm,
            Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliAdapterIjArmTbl,
            Computational.Proofs.E2E.Dsl.TablesHonest.adapterCrArm,
            Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliQuery,
            Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn, safeTag]
          repeat constructor)

/-- Helper: if `WireQDom J A pred (wireEval c ρ)` holds and `impl` answers in `A`, then
`simulateQ impl (wireEval c ρ)` satisfies `IsQueryBoundP` with bound `0` for `¬ pred`. -/
private theorem isQueryBoundP_zero_of_wireQDom {ιW ιT : Type} {W : OracleSpec ιW}
    {S : _root_.ReductionDsl.Sig} {T : OracleSpec ιT}
    {J : Iface S T} {A : AnsPred J}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    {eW : WireIso (wireSpec J) W}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hAns : ∀ g x a, P (eW.toQ ⟨g, x⟩) a → A g x (eW.ansBack ⟨g, x⟩ a))
    {bad : W.Domain → Prop} [DecidablePred bad] {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J) α)
    (hWD : WireQDom J A
      (fun g x => ¬ bad (eW.toQ ⟨g, x⟩)) oa) :
    OracleComp.IsQueryBoundP
      (simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) oa)
      (isBadSum (W := W) bad) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure]
      exact OracleComp.isQueryBoundP_pure _ _ 0
  | query_bind q mx ih =>
      rcases q with u | ⟨g, x⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, QueryImpl.compose, eW.impl_inl]
        change OracleComp.IsQueryBoundP
          (liftM (OracleSpec.query (spec := unifSpec + specHonest W P) (.inl u)) >>= fun r =>
            simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) (mx r))
          (isBadSum (W := W) bad) 0
        rw [OracleComp.isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl id, fun r => ih r (hWD r)⟩
      · obtain ⟨hNotBad, hCont⟩ := hWD
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, QueryImpl.compose, eW.impl_inr,
          map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
        change OracleComp.IsQueryBoundP
          (liftM (OracleSpec.query (spec := unifSpec + specHonest W P) (.inr (eW.toQ ⟨g, x⟩))) >>= fun r =>
            simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) (mx (eW.ansBack ⟨g, x⟩ r.1)))
          (isBadSum (W := W) bad) 0
        rw [OracleComp.isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl hNotBad, fun ⟨a, ha⟩ => by
          simp only [isBadSum, hNotBad, ↓reduceIte]
          exact ih _ (hCont _ (hAns g x a ha))⟩

/-- Helper: `IsQueryBoundP ... 0` transfers across `PhaseOKG` (`evalRAMPhase` vs `wireEval`). -/
private theorem isQueryBoundP_zero_evalRAMPhase_of_phaseOKG
    {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface S (unifSpec + W)}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W)
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {p : RAMProgram numRegs} {t : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (_root_.ReductionDsl.Ty S)} {τ : _root_.ReductionDsl.Ty S}
    {c : _root_.ReductionDsl.Comp O J Γ τ} {ρ : Env Γ} {β : Type} {m : τ.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOKG w RAMMacros.none enc A p t snap bs c ρ m Rel)
    {P : (q : W.Domain) → W.Range q → Prop}
    (hAns : ∀ g x a, P (eW.toQ ⟨g, x⟩) a → A g x (eW.ansBack ⟨g, x⟩ a))
    {bad : W.Domain → Prop} [DecidablePred bad]
    (hWD : WireQDom J A
      (fun g x => ¬ bad (eW.toQ ⟨g, x⟩)) (wireEval c ρ)) :
    OracleComp.IsQueryBoundP
      (simulateQ (restrictHonest (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs))
      (isBadSum (W := W) bad) 0 := by
  have hImplAns := answersIn_restrictHonest_comp eW P A hAns
  have hCoup := phaseOKG_coup w RAMMacros.none enc A p t snap bs c ρ m Rel hOK
    (restrictHonest (spec := W) P ∘ₛ eW.impl) hImplAns
  rw [Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    QueryImpl.simulateQ_compose, ← evalRAMPhase_transport eW w RAMMacros.none p t snap bs] at hCoup
  have hQ0 := isQueryBoundP_zero_of_wireQDom (eW := eW) (P := P) hAns (wireEval c ρ) hWD
  have hTrans :
      (fun _ => ()) <$> simulateQ (restrictHonest (spec := W) P)
          (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs) =
        (fun _ => ()) <$> simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) (wireEval c ρ) := by
    obtain ⟨joint, hFst, hSnd, _⟩ := hCoup
    have hF : (fun _ => ()) <$> (OptionT.lift (simulateQ (restrictHonest (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs))).run =
        (fun _ => ()) <$> joint.run := by
      rw [← hFst, OptionT.run_map, Functor.map_map]
    have hS : (fun _ => ()) <$> (OptionT.lift (simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl)
        (m <$> wireEval c ρ))).run =
        (fun _ => ()) <$> joint.run := by
      rw [← hSnd, OptionT.run_map, Functor.map_map]
    have hL : (fun _ => ()) <$> (OptionT.lift (simulateQ (restrictHonest (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs))).run =
        (fun _ => ()) <$> simulateQ (restrictHonest (spec := W) P)
          (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs) := by
      simp [OptionT.run_lift, map_eq_bind_pure_comp, bind_assoc]
    have hR : (fun _ => ()) <$> (OptionT.lift (simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl)
        (m <$> wireEval c ρ))).run =
        (fun _ => ()) <$> simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) (wireEval c ρ) := by
      simp [OptionT.run_lift, map_eq_bind_pure_comp, bind_assoc]
    rw [← hL, hF, ← hS, hR]
  have hM : OracleComp.IsQueryBoundP
      ((fun _ => ()) <$> simulateQ (restrictHonest (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs))
      (isBadSum (W := W) bad) 0 := by
    rw [hTrans]
    exact (OracleComp.isQueryBoundP_map_iff _ _ _).2 hQ0
  exact (OracleComp.isQueryBoundP_map_iff _ _ _).1 hM

/-- Helper: monotonicity of `ramRunHaltsAt` in the postcondition. -/
private theorem ramRunHaltsAt_mono_post_h {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, memOK snap.touched → post₁ out snap → post₂ out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansW memOK post₁ fuel c →
      ramRunHaltsAt W w p T Q S ansW memOK post₂ fuel c
  | 0, _, h => False.elim h
  | fuel + 1, _, ⟨h1, h2, h3, h4, h5, hNext⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hN := hNext st hst
        cases st with
        | fault => exact hN
        | halt out c' => exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hImp out _ hN.2.2.2.1 hN.2.2.2.2⟩
        | next c' => exact ramRunHaltsAt_mono_post_h hImp hN⟩

/-- Helper: `ramLoad` properties and `proj8` lifting (avoids repeated `unfold ramLoad; split_ifs`). -/
private theorem ramLoad_eq_some_props {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (hL : ramLoad w snap bs = some c) :
    Fits w bs.length ∧
    Fits w ((packBits w bs).length + 1) ∧
    c.pc = 0 ∧ c.time = 0 ∧ c.queries = 0 ∧
    c.data.regs = snap.data.regs ∧
    c.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) ∧
    c.touched = snap.touched ∪ Finset.range ((packBits w bs).length + 1) := by
  dsimp only [ramLoad] at hL
  split_ifs at hL with hF
  cases hL
  exact ⟨hF.1, hF.2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper: if `c` has zero memory on `[B, ∞)` and `ramRunHaltsAt` keeps all touched addresses
`< B`, then every halted output snapshot also has zero memory on `[B, ∞)`. -/
private theorem ramRunHaltsAt_preserves_mem_ge {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      (∀ a, B ≤ a → c.data.mem a = 0) →
      ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < B) post fuel c →
      ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < B)
        (fun out snap => post out snap ∧ ∀ a, B ≤ a → snap.data.mem a = 0) fuel c
  | 0, _, _, h => False.elim h
  | fuel + 1, c, hMem0, ⟨ht, hq, hs, hm, hPre, hNext⟩ => by
      have hNotFault : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := fun hf => hNext .fault hf
      have hStepMem : ∀ st ∈ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T p c),
          match st with
          | .fault => False
          | .halt _ c' => ∀ a, B ≤ a → c'.data.mem a = 0
          | .next c' => ∀ a, B ≤ a → c'.data.mem a = 0 := by
        intro st hst
        have hN := hNext st hst
        have hMemT : ∀ c', st = .next c' → ∀ x ∈ c'.touched, x < B := fun c' heq => by
          subst heq
          cases fuel with
          | zero => exact False.elim hN
          | succ _ => exact hN.2.2.2.1
        cases hp : p[c.pc]? with
        | none =>
            exfalso; apply hNotFault; simp [ramStepWithin, hp, supportAnsAt]
        | some ins =>
            have hPreT : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T := by
              by_contra hOver; apply hNotFault; simp [ramStepWithin, hp, hOver, supportAnsAt]
            have hStepB : ∀ s ∈ supportAnsAt (spec := W) ansW (ramStep w RAMMacros.none p c),
                match s with
                | .fault => True
                | .halt _ c' => ∀ a, B ≤ a → c'.data.mem a = 0
                | .next c' => (∀ x ∈ c'.touched, x < B) → ∀ a, B ≤ a → c'.data.mem a = 0 := by
              intro s hs
              cases ins with
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | jump _ | branch _ _ | halt _ _ =>
                  simp only [ramStep, hp] at hs
                  try split_ifs at hs
                  all_goals (simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs; subst hs; first | exact trivial | exact hMem0 | exact fun _ => hMem0)
              | store addr src =>
                  simp only [ramStep, hp, supportAnsAt, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hs
                  subst hs
                  intro hT a ha
                  have hAddrLt : c.data.regs addr < B := hT _ (Finset.mem_insert_self _ _)
                  simp only [Function.update_of_ne (show a ≠ c.data.regs addr by omega)]
                  exact hMem0 a ha
              | rand d hi =>
                  simp only [ramStep, hp, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hs
                  obtain ⟨v, _, hs⟩ := hs
                  split_ifs at hs
                  · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs
                    subst hs; exact fun _ => hMem0
                  · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs
                    subst hs; exact trivial
              | query ptr len out outLen =>
                  simp only [ramStep, hp] at hs
                  split_ifs at hs
                  · cases hDec : BitCodec.decode (α := W.Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                    | none =>
                        simp only [hDec, supportAnsAt, simulateQ_pure, support_pure,
                          Set.mem_singleton_iff] at hs
                        subst hs; exact trivial
                    | some qPair =>
                        rcases qPair with ⟨q0, rest⟩
                        simp only [hDec, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hs
                        obtain ⟨ans, _, hs⟩ := hs
                        split_ifs at hs
                        · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs
                          subst hs
                          intro hT a ha
                          have hOutLt : ∀ x ∈ Finset.Ico (c.data.regs out)
                              (c.data.regs out + (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length),
                              x < B := fun x hx => hT x (Finset.mem_union_right _ hx)
                          have hNotIn : ¬ (c.data.regs out ≤ a ∧
                              a < c.data.regs out + (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length) :=
                            fun ⟨h1, h2⟩ => absurd (hOutLt a (Finset.mem_Ico.mpr ⟨h1, h2⟩)) (by omega)
                          dsimp only [RAMData.set]
                          simp only [writeWords, hNotIn, ↓reduceIte]
                          exact hMem0 a ha
                        · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs
                          subst hs; exact trivial
                  · simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs
                    subst hs; exact trivial
              | «macro» _ _ _ _ _ =>
                  exfalso; apply hNotFault
                  simp [ramStepWithin, hp, ramStep, RAMMacros.none, supportAnsAt]
            unfold ramStepWithin at hst
            rw [hp] at hst
            dsimp only at hst
            simp only [hPreT, ↓reduceIte] at hst
            simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst
            obtain ⟨s, hs, hchk⟩ := hst
            have hSB := hStepB s hs
            cases s with
            | fault =>
                simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk
                subst hchk; exact False.elim hN
            | next c' =>
                dsimp only at hchk
                split_ifs at hchk
                · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk
                  subst hchk; exact hSB (hMemT c' rfl)
                · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk
                  subst hchk; exact False.elim hN
            | halt out c' =>
                dsimp only at hchk
                split_ifs at hchk
                · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk
                  subst hchk; exact hSB
                · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk
                  subst hchk; exact False.elim hN
      refine ⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩
      have hN := hNext st hst
      have hM := hStepMem st hst
      cases st with
      | fault => exact hN
      | halt out c' => exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2, hM⟩
      | next c' => exact ramRunHaltsAt_preserves_mem_ge hM hN

/-- Transfer `supportAnsAt` inclusion across `ans₂ → ans₁` whenever every canonical query reached
under `ans₂` satisfies `ans₁ q = ans₂ q`. -/
private theorem ramRunWithin_supportAnsAt_subset_of_canon {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hLaw : LawfulBitCodec W.Domain)
    {r w T Q S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hEq : ∀ rawLen bs, qBufOK rawLen bs → ∀ q : W.Domain,
      BitCodec.decode bs = some (q, []) → ans₁ q = ans₂ q)
    (hCanQ : ∀ rawLen bs, qBufOK rawLen bs → ∃ q : W.Domain, bs = BitCodec.encode q) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere W w qBufOK p T ans₂ fuel c →
      ramRunHaltsAt W w p T Q S ans₂ memOK post fuel c →
      ∀ o, o ∈ supportAnsAt (spec := W) ans₂ (ramRunWithin (spec := W) w RAMMacros.none p T fuel c) →
        o ∈ supportAnsAt (spec := W) ans₁ (ramRunWithin (spec := W) w RAMMacros.none p T fuel c)
  | 0, _, _, hH, _, _ => False.elim hH
  | fuel + 1, c, ⟨hCan, hCanN⟩, ⟨_, _, _, _, _, hNext⟩, o, ho => by
      have hStepSub : ∀ st, st ∈ supportAnsAt (spec := W) ans₂
            (ramStepWithin (spec := W) w RAMMacros.none T p c) →
          st ∈ supportAnsAt (spec := W) ans₁
            (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
        intro st hst
        unfold ramStepWithin at hst ⊢
        cases hpc : p[c.pc]? with
        | none => simpa [hpc, supportAnsAt] using hst
        | some ins =>
            simp only [hpc] at hst ⊢
            split_ifs at hst ⊢ with hLe
            · simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst ⊢
              obtain ⟨s, hs, hchk⟩ := hst
              refine ⟨s, ?_, ?_⟩
              · cases ins with
                | query ptr len out outLen =>
                    rw [hpc] at hCan
                    dsimp only [ramStep] at hs ⊢
                    rw [hpc] at hs ⊢
                    dsimp only at hs ⊢
                    split_ifs at hs ⊢ with hfA
                    · have hBud : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
                        dsimp only [ramInstrPreCost] at hLe; omega
                      have hQBuf := hCan hBud
                      obtain ⟨q0, hBs⟩ := hCanQ _ _ hQBuf
                      have hDec : BitCodec.decode (α := W.Domain)
                          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) =
                          some (q0, []) := by rw [hBs]; simpa using hLaw q0 []
                      rw [hDec] at hs ⊢
                      have hAEq : ans₁ q0 = ans₂ q0 := hEq _ _ hQBuf q0 hDec
                      simp only [simulateQ_bind, mem_support_bind_iff] at hs ⊢
                      obtain ⟨ans, hMem, hRest⟩ := hs
                      refine ⟨ans, ?_, ?_⟩
                      · have hQ : ∀ b, simulateQ (restrictAnsAt (spec := W) b)
                            (query (spec := unifSpec + W) (.inr q0)) =
                            restrictAnsAt (spec := W) b (.inr q0) := fun _ => by simp [OracleSpec.query]
                        rw [hQ] at hMem ⊢
                        simp only [restrictAnsAt, support_map, Set.mem_image] at hMem ⊢
                        obtain ⟨⟨a, ha⟩, _, rfl⟩ := hMem
                        exact ⟨⟨a, by unfold ShortAnsAt at ha ⊢; omega⟩, by simp, rfl⟩
                      · split_ifs at hRest ⊢ <;> simpa using hRest
                    · simpa using hs
                | rand d sr =>
                    simp only [ramStep, hpc, simulateQ_bind, mem_support_bind_iff] at hs ⊢
                    obtain ⟨v, _, hv⟩ := hs
                    refine ⟨v, ?_, by split_ifs at hv ⊢ <;> simpa using hv⟩
                    erw [simulateQ_query]; simp [restrictAnsAt]
                | «macro» _ _ _ _ _ =>
                    simp only [ramStep, hpc, RAMMacros.none] at hs ⊢
                    simpa using hs
                | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ =>
                    simp only [ramStep, hpc] at hs ⊢
                    try split_ifs at hs ⊢
                    all_goals simpa using hs
              · cases s with
                | fault => simpa using hchk
                | next c' => dsimp only at hchk ⊢; split_ifs at hchk ⊢ <;> simpa using hchk
                | halt _ c' => dsimp only at hchk ⊢; split_ifs at hchk ⊢ <;> simpa using hchk
            · simpa [supportAnsAt] using hst
      rw [_root_.MainSecurity.ramRunWithin.eq_def] at ho ⊢
      dsimp only at ho ⊢
      simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at ho ⊢
      obtain ⟨st, hst, hRest⟩ := ho
      refine ⟨st, hStepSub st hst, ?_⟩
      have hN := hNext st hst
      cases st with
      | fault => exact False.elim hN
      | halt _ _ => exact hRest
      | next c' =>
          exact ramRunWithin_supportAnsAt_subset_of_canon hLaw hEq hCanQ (hCanN _ hst) hN o hRest

/-- Any canonically encoded `SM.corr` response `out` has `0 < out.length` and
`out.getD 0 false = (ws.game.decR gq out).isSome`. -/
private theorem out_head_eq_isSome_of_encEq {S : Setup} {ℓ : ℕ} (i : ℕ)
    (P : _root_.CryptoGames.Party) (out : List Bool)
    (hEnc : BitCodec.encode (Sum.inr ⟨i, .inr P⟩ : (BhCliGA S ℓ).Domain) ++ out =
      BitCodec.encode (⟨.inr ⟨i, .inr P⟩,
        (adapterWire S ℓ).game.decR (.inr ⟨i, .inr P⟩) out⟩ : Σ q', (BhCliGA S ℓ).Range q')) :
    0 < out.length ∧ out.getD 0 false = ((adapterWire S ℓ).game.decR (.inr ⟨i, .inr P⟩) out).isSome := by
  let r : Option CryptoVerification.E2E.BinState :=
    (adapterWire S ℓ).game.decR (.inr ⟨i, .inr P⟩) out
  change (true :: (BitCodec.encode i ++ (true :: BitCodec.encode P))) ++ out =
    true :: (BitCodec.encode i ++ (true :: (BitCodec.encode P ++ BitCodec.encode r))) at hEnc
  rw [List.cons_append, List.append_assoc, List.cons_append] at hEnc
  have hOut : out = BitCodec.encode r :=
    List.append_cancel_left (List.cons.inj (List.append_cancel_left (List.cons.inj hEnc).2)).2
  change 0 < out.length ∧ out.getD 0 false = r.isSome
  rw [hOut]
  cases r with
  | none => exact ⟨by decide, rfl⟩
  | some v => exact ⟨by change 0 < (true :: _).length; simp, rfl⟩

/-- Refusing any non-`corr` SM query with `[false]` decodes to `bhSmDefaultWithSpqr (.inl sq)` and
produces a canonical `(query, response)` pair encoding. -/
private theorem sm_nonCorr_decR_false {S : Setup} {ℓ : ℕ} (i : ℕ)
    (sq : ((_root_.CryptoGames.Party × _root_.CryptoGames.CBC.Plain ℓ × Option (BitVec 512) ⊕
            _root_.CryptoGames.Party × _root_.CryptoGames.CBC.Plain ℓ × _root_.CryptoGames.CBC.Plain ℓ × Option (BitVec 512)) ⊕
          _root_.CryptoGames.Party × CryptoVerification.E2E.Bytes) ⊕
        _root_.CryptoGames.Party × CryptoVerification.E2E.Bytes) :
    (adapterWire S ℓ).game.decR (.inr ⟨i, .inl sq⟩) [false] = bhSmDefaultWithSpqr (.inl sq) ∧
    BitCodec.encode (Sum.inr ⟨i, .inl sq⟩ : (BhCliGA S ℓ).Domain) ++ [false] =
      BitCodec.encode (⟨.inr ⟨i, .inl sq⟩,
        (adapterWire S ℓ).game.decR (.inr ⟨i, .inl sq⟩) [false]⟩ : Σ q', (BhCliGA S ℓ).Range q') := by
  rcases sq with ((tr | ch) | dl) | ij
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (false :: (false :: (false :: BitCodec.encode tr)))))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (false :: (false :: (false :: (BitCodec.encode tr ++ [false]))))))
    simp only [List.cons_append, List.append_assoc]
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (false :: (false :: (true :: BitCodec.encode ch)))))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (false :: (false :: (true :: (BitCodec.encode ch ++ [false]))))))
    simp only [List.cons_append, List.append_assoc]
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (false :: (true :: BitCodec.encode dl))))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (false :: (true :: (BitCodec.encode dl ++ [false])))))
    simp only [List.cons_append, List.append_assoc]
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (true :: BitCodec.encode ij)))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (true :: (BitCodec.encode ij ++ [false]))))
    simp only [List.cons_append, List.append_assoc]

/-- Helper: `stepFuel` delta for `hndlHop1Transducer` over opaque fuel integers (zero `whnf`). -/
private theorem stepFuel_add_k_le {w : ℕ} {S : Setup} {ℓ : ℕ} (tS k0 k1 d0 d1 : ℕ)
    (hd : d1 ≤ d0) (gq : (BhCliGA S ℓ).Domain) :
    stepFuel w tS [k0, k1] (adapterWire S ℓ).game gq +
      (if bhQueryKind gq = 0 then d0 else d1) ≤
    stepFuel w (tS + d0) [k0 + d0, k1 + d1] (adapterWire S ℓ).game gq := by
  unfold stepFuel
  have hk : (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl
  rw [hk]
  generalize bhQueryKind gq = k
  fin_cases k
  · change min tS ([k0, k1].getD 0 tS + _) + (if (0 : Fin 2) = 0 then d0 else d1) ≤
      min (tS + d0) ([k0 + d0, k1 + d1].getD 0 (tS + d0) + _)
    rw [getD_two_zero, getD_two_zero]
    simp only [↓reduceIte]
    omega
  · change min tS ([k0, k1].getD 1 tS + _) + (if (1 : Fin 2) = 0 then d0 else d1) ≤
      min (tS + d0) ([k0 + d0, k1 + d1].getD 1 (tS + d0) + _)
    rw [getD_two_one, getD_two_one]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    omega

/-- Helper: `IsQueryBoundP ... 0` on `evalRAMPhase` descends to `ramRunWithin` at the loaded config. -/
private theorem isQueryBoundP_zero_ramRunWithin_of_evalRAMPhase {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀)
    {P : (q : W.Domain) → W.Range q → Prop}
    {bad : W.Domain → Prop} [DecidablePred bad]
    (hQ : OracleComp.IsQueryBoundP
      (simulateQ (restrictHonest (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs))
      (isBadSum (W := W) bad) 0) :
    OracleComp.IsQueryBoundP
      (simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p T T c₀))
      (isBadSum (W := W) bad) 0 := by
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase at hQ
  rw [hLoad, simulateQ_bind] at hQ
  have hLeft : ∀ {ι' : Type} {T' : OracleSpec ι'} {α β : Type}
      (M : OracleComp T' α) (N : α → OracleComp T' β) (q : ι' → Prop) [DecidablePred q] {b : ℕ},
      OracleComp.IsQueryBoundP (M >>= N) q b → OracleComp.IsQueryBoundP M q b := by
    intro ι' T' α β M N q _
    induction M using OracleComp.inductionOn with
    | pure _ => intro _ _; exact OracleComp.isQueryBoundP_pure _ _ _
    | query_bind i mx ih =>
        intro b h
        rw [bind_assoc, OracleComp.isQueryBoundP_query_bind_iff] at h
        rw [OracleComp.isQueryBoundP_query_bind_iff]
        exact ⟨h.1, fun u => ih u (h.2 u)⟩
  exact hLeft _ _ _ hQ

private theorem castCompCtx_eq_self_h {S₀ : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (_root_.ReductionDsl.Ty S₀)} {t : _root_.ReductionDsl.Ty S₀}
    (hΓ : Γ = Γ) (ht : t = t) (c : _root_.ReductionDsl.Comp O I Γ t) :
    Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castCompCtx hΓ ht c = c := by
  have e1 : hΓ = rfl := Subsingleton.elim _ _
  have e2 : ht = rfl := Subsingleton.elim _ _
  rw [e1, e2]; rfl

private theorem ramStepWithin_nonQuery_eq {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {ins : RAMInstr r}
    (hp : p[c.pc]? = some ins)
    (hPre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T)
    (hNotQ : ∀ a b d e, ins ≠ .query a b d e)
    (hNotR : ∀ d s, ins ≠ .rand d s)
    (hNotM : ∀ a b d e f, ins ≠ .macro a b d e f) :
    ∃ st, ramStepWithin (spec := W) w RAMMacros.none T p c = pure st ∧
      (∀ c', st = .next c' → c'.queries = c.queries) := by
  cases ins with
  | query _ _ _ _ => exact absurd rfl (hNotQ _ _ _ _)
  | rand _ _ => exact absurd rfl (hNotR _ _)
  | «macro» _ _ _ _ _ => exact absurd rfl (hNotM _ _ _ _ _)
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ =>
      simp only [ramStepWithin, hp, hPre, ↓reduceIte, _root_.MainSecurity.ramStep, pure_bind]
      try split_ifs
      all_goals (try simp only [pure_bind])
      all_goals (try split_ifs)
      all_goals (refine ⟨_, rfl, ?_⟩; intro c' h; cases h; try rfl)

private theorem simulateQ_spec_q {ι ι' : Type} {W : OracleSpec ι} {W' : OracleSpec ι'}
    (impl : QueryImpl W (OracleComp W')) (q : W.Domain) :
    simulateQ impl (query (spec := W) q) = impl q := by
  simp [simulateQ_query]

private theorem simulateQ_stateT_query {ι : Type} {W : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl W m) (q : W.Domain) :
    simulateQ impl (query (spec := W) q) = impl q := by
  simp [simulateQ_query]

/-- Zero-remaining-query `ramRunHaltsAt` never invokes `.inr` oracle queries, so any two
implementations agreeing on `.inl` coins produce identical `simulateQ` trees. -/
private theorem ramRunWithin_zeroRemQueries_impl_eq {ι ι' : Type} {W : OracleSpec ι}
    {Tgt : OracleSpec ι'} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {impl₁ impl₂ : QueryImpl (unifSpec + W) (OracleComp Tgt)}
    (hInl : ∀ u, impl₁ (.inl u) = impl₂ (.inl u))
    {r' w T' Q' S' : ℕ} {p' : RAMProgram r'} {ansW : W.Domain → ℕ}
    {memOK' : Finset ℕ → Prop} {post' : List Bool → RAMSnapshot r' → Prop} :
    ∀ (fuel : ℕ) (c' : RAMCfg r'),
      c'.queries = Q' →
      ramRunHaltsAt W w p' T' Q' S' ansW memOK' post' fuel c' →
      simulateQ impl₁ (ramRunWithin (spec := W) w RAMMacros.none p' T' fuel c') =
        simulateQ impl₂ (ramRunWithin (spec := W) w RAMMacros.none p' T' fuel c')
  | 0, _, _, h => False.elim h
  | fuel + 1, c', hqEq, ⟨_, _, _, _, hPre, hNext⟩ => by
      have hNotQ : ∀ ptr len o ol, p'[c'.pc]? ≠ some (.query ptr len o ol) := by
        intro ptr len o ol hp
        unfold _root_.MainSecurity.ramQueryPreOK at hPre
        rw [hp] at hPre; omega
      have hNF : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T' p' c') := fun hf => hNext .fault hf
      cases hp : p'[c'.pc]? with
      | none =>
          exfalso; apply hNF; simp [ramStepWithin, hp, supportAnsAt]
      | some ins =>
          have hPreT : c'.time + ramInstrPreCost w RAMMacros.none ins c'.data.regs ≤ T' := by
            by_contra hOver; apply hNF
            simp [ramStepWithin, hp, hOver, supportAnsAt]
          cases ins with
          | query ptr len o ol => exact absurd hp (hNotQ ptr len o ol)
          | «macro» _ _ _ _ _ =>
              exfalso; apply hNF
              simp [ramStepWithin, hp, _root_.MainSecurity.ramStep,
                RAMMacros.none, supportAnsAt]
          | rand dst hi =>
              simp only [ramRunWithin, ramStepWithin, hp, hPreT, ↓reduceIte,
                _root_.MainSecurity.ramStep, bind_assoc, pure_bind, simulateQ_bind,
                simulateQ_spec_q, hInl]
              refine bind_congr fun v => ?_
              split_ifs with hF
              · dsimp only
                split_ifs with hT'
                · refine ramRunWithin_zeroRemQueries_impl_eq hInl fuel _ hqEq (hNext (.next _) ?_)
                  simp only [_root_.MainSecurity.supportAnsAt, ramStepWithin, hp, hPreT, ↓reduceIte,
                    _root_.MainSecurity.ramStep, bind_assoc, pure_bind, simulateQ_bind,
                    simulateQ_spec_q, restrictAnsAt, mem_support_bind_iff]
                  exact ⟨v, by simp, by simp [hF, hT']⟩
                · simp
              · simp
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
          | halt _ _ =>
              obtain ⟨st, hSt, hQSt⟩ := ramStepWithin_nonQuery_eq (W := W) hp hPreT
                (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h)
                (by intro _ _ _ _ _ h; cases h)
              rw [ramRunWithin, hSt, pure_bind]
              have hMem : st ∈ supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T' p' c') := by
                rw [hSt]; simp [_root_.MainSecurity.supportAnsAt]
              cases st with
              | fault => exact False.elim (hNext .fault hMem)
              | halt _ _ => simp
              | next c'' =>
                  exact ramRunWithin_zeroRemQueries_impl_eq hInl fuel c''
                    ((hQSt c'' rfl).trans hqEq) (hNext _ hMem)

private theorem optionT_map_lift {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (f : α → β) (x : m α) :
    f <$> (OptionT.lift x : OptionT m α) = OptionT.lift (f <$> x) := by
  apply OptionT.ext
  simp only [map_eq_bind_pure_comp, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
    Option.elimM, Option.elim, Function.comp, bind_assoc, pure_bind]

private theorem coup_with_both_supp {ι : Type} {T : OracleSpec ι} {α β : Type}
    {R : α → β → Prop} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {X : OracleComp T α} {Y : OracleComp T β}
    (hC : Coup R (OptionT.lift X) (OptionT.lift Y))
    (hQ₁ : ∀ a ∈ support X, Q₁ a)
    (hQ₂ : ∀ b ∈ support Y, Q₂ b) :
    Coup (fun a b => R a b ∧ Q₁ a ∧ Q₂ b) (OptionT.lift X) (OptionT.lift Y) := by
  obtain ⟨J', h1, h2, hR⟩ := hC
  refine ⟨J', h1, h2, fun p hp => ⟨hR p hp, ?_, ?_⟩⟩
  · have hmem : some p.1 ∈ support (OptionT.lift X).run := by
      rw [← h1, OptionT.run_map, support_map, Set.mem_image]
      exact ⟨some p, hp, rfl⟩
    simp only [OptionT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at hmem
    obtain ⟨a, ha, hEq⟩ := hmem
    rw [hEq]
    exact hQ₁ a ha
  · have hmem : some p.2 ∈ support (OptionT.lift Y).run := by
      rw [← h2, OptionT.run_map, support_map, Set.mem_image]
      exact ⟨some p, hp, rfl⟩
    simp only [OptionT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at hmem
    obtain ⟨b, hb, hEq⟩ := hmem
    rw [hEq]
    exact hQ₂ b hb

private theorem ramPhaseHaltsStepAt_support_restrictHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestH : (q : W.Domain) → W.Range q → Prop}
    (hHonSub : ∀ q a, honestH q a → ShortAnsAt W ansW q a)
    {r' w T' Q' S' : ℕ} {p' : RAMProgram r'}
    {memOK' : Finset ℕ → Prop} {post' : List Bool → RAMSnapshot r' → Prop}
    {snap' : RAMSnapshot r'} {bs' : List Bool}
    (hPhase : RAMPhaseHaltsStepAt W w p' T' Q' S' ansW memOK' post' snap' bs') :
    ∀ z ∈ support (simulateQ (restrictHonest honestH)
      (evalRAMPhase (spec := W) w RAMMacros.none p' T' snap' bs')),
      memOK' z.2.touched ∧ post' z.1 z.2 := by
  obtain ⟨c0, hLoad0, hRun0⟩ := hPhase
  have hSub : ∀ {α : Type} (oa : OracleComp (unifSpec + W) α) (x : α),
      x ∈ support (simulateQ (restrictHonest honestH) oa) →
      x ∈ supportAnsAt (spec := W) ansW oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro x hx; simpa [_root_.MainSecurity.supportAnsAt] using hx
    | query_bind q mx ih =>
        intro x hx
        rcases q with u | q'
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, restrictHonest, mem_support_bind_iff] at hx
          obtain ⟨a, _, hx⟩ := hx
          simp only [_root_.MainSecurity.supportAnsAt, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt,
            mem_support_bind_iff]
          exact ⟨a, by simp, ih a x hx⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, restrictHonest, map_eq_bind_pure_comp, Function.comp,
            bind_assoc, pure_bind, mem_support_bind_iff] at hx
          obtain ⟨⟨a, ha⟩, _, hx⟩ := hx
          simp only [_root_.MainSecurity.supportAnsAt, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind,
            mem_support_bind_iff]
          exact ⟨⟨a, hHonSub q' a ha⟩, by simp, ih a x hx⟩
  have hAux : ∀ (fuel : ℕ) {c' : RAMCfg r'},
      ramRunHaltsAt W w p' T' Q' S' ansW memOK' post' fuel c' →
      ∀ o ∈ support (simulateQ (restrictHonest honestH)
        (ramRunWithin (spec := W) w RAMMacros.none p' T' fuel c')),
        ∃ out cEnd, o = some (out, cEnd) ∧ memOK' cEnd.touched ∧
          post' out ⟨cEnd.data, cEnd.touched⟩ := by
    intro fuel
    induction fuel with
    | zero => intro _ h; exact False.elim h
    | succ fuel ih =>
        intro c' hH o ho
        have hNext := hH.2.2.2.2.2
        rw [ramRunWithin, simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hst, ho⟩ := ho
        have hIn := hSub _ st hst
        cases st with
        | fault => exact False.elim (hNext .fault hIn)
        | halt out cEnd =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
            subst ho
            obtain ⟨_, _, _, hm, hp⟩ := hNext (.halt out cEnd) hIn
            exact ⟨out, cEnd, rfl, hm, hp⟩
        | next c'' => exact ih (hNext (.next c'') hIn) o ho
  intro z hz
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase at hz
  rw [hLoad0, simulateQ_bind, mem_support_bind_iff] at hz
  obtain ⟨o, ho, hz⟩ := hz
  obtain ⟨out, cEnd, rfl, hm, hp⟩ := hAux T' hRun0 o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨hm, hp⟩

private def guardPostCorrBhStep (S : Setup) (ℓ : ℕ) :
    QueryImpl (unifSpec + BhCliG S ℓ)
      (StateT (ℕ → Bool) (OracleComp (unifSpec + BhCliG S ℓ))) := fun q =>
  match q with
  | .inr (.inr ⟨i, .inr P⟩) => do
      let r ← StateT.lift (query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr ⟨i, .inr P⟩)))
      if r.isSome then modify (fun c => Function.update c i true)
      return r
  | .inr (.inr ⟨i, .inl sq⟩) => do
      let c ← get
      if c i then return bhSmDefaultWithSpqr (.inl sq)
      else StateT.lift (query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr ⟨i, .inl sq⟩)))
  | q => StateT.lift (query (spec := unifSpec + BhCliG S ℓ) q)

private def guardPostCorrBh (S : Setup) (ℓ : ℕ)
    (oa : OracleComp (unifSpec + BhCliG S ℓ) Bool) :
    OracleComp (unifSpec + BhCliG S ℓ) Bool :=
  (simulateQ (guardPostCorrBhStep S ℓ) oa).run' (fun _ => false)

private theorem cliGameAdversaryReassoc_guardPostCorrCli (S : Setup) (ℓ : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    cliGameAdversaryReassoc (guardPostCorrCli A) =
      guardPostCorrBh S ℓ (cliGameAdversaryReassoc A) := by
  let reassocImpl : QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + BhCliG S ℓ)) := fun q =>
    match q with
    | .inl (.inl (.inl u)) => query (spec := unifSpec + BhCliG S ℓ) (.inl u)
    | .inl (.inl (.inr kq)) => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl kq)))
    | .inl (.inr cq) => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inr cq)))
    | .inr smq => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr smq))
  have hAux : ∀ {α : Type} (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α)
      (corr : ℕ → Bool),
      simulateQ reassocImpl ((simulateQ guardPostCorrCliStep oa).run corr) =
        (simulateQ (guardPostCorrBhStep S ℓ) (simulateQ reassocImpl oa)).run corr := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro corr; simp
    | query_bind q mx ih =>
        intro corr
        rcases q with ((u | kq) | cq) | ⟨i, sq⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrCliStep,
            reassocImpl, StateT.run_lift, bind_assoc, pure_bind, simulateQ_stateT_query,
            guardPostCorrBhStep]
          exact bind_congr fun a => ih a corr
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrCliStep,
            reassocImpl, StateT.run_lift, bind_assoc, pure_bind, simulateQ_stateT_query,
            guardPostCorrBhStep]
          exact bind_congr fun a => ih a corr
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrCliStep,
            reassocImpl, StateT.run_lift, bind_assoc, pure_bind, simulateQ_stateT_query,
            guardPostCorrBhStep]
          exact bind_congr fun a => ih a corr
        · rcases sq with sqL | P
          · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrCliStep,
              reassocImpl, StateT.run_get, bind_assoc, pure_bind, simulateQ_stateT_query,
              guardPostCorrBhStep]
            split_ifs
            · simp only [StateT.run_pure, simulateQ_pure, pure_bind]
              exact ih (bhSmDefaultWithSpqr (.inl sqL)) corr
            · simp only [StateT.run_lift, simulateQ_bind, simulateQ_spec_q, simulateQ_pure,
                bind_assoc, pure_bind]
              exact bind_congr fun a => ih a corr
          · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrCliStep,
              reassocImpl, StateT.run_lift, bind_assoc, pure_bind, simulateQ_stateT_query,
              guardPostCorrBhStep]
            refine bind_congr fun r => ?_
            split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure,
              simulateQ_pure, pure_bind]
            · exact ih r (Function.update corr i true)
            · exact ih r corr
  have h1 := congrArg (Prod.fst <$> ·) (hAux A.run (fun _ => false))
  have hSimCongr : ∀ {α : Type}
      (f g : QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (OracleComp (unifSpec + BhCliG S ℓ)))
      (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α),
      (∀ q, f q = g q) → simulateQ f oa = simulateQ g oa :=
    fun f g oa hfg => congrArg (fun x => simulateQ x oa) (funext hfg)
  dsimp only [cliGameAdversaryReassoc, guardPostCorrCli, guardPostCorrBh, StateT.run']
  rw [simulateQ_map]
  refine Eq.trans ?_ (h1.trans ?_)
  · exact congrArg (Prod.fst <$> ·) (hSimCongr _ reassocImpl _ fun q => by
      rcases q with (((_ | _) | _) | _) <;> rfl)
  · exact congrArg (Prod.fst <$> ·) (congrArg (fun x => StateT.run x _)
      (congrArg (simulateQ _) (hSimCongr reassocImpl _ A.run fun q => by
        rcases q with (((_ | _) | _) | _) <;> rfl)))

private def wImplFsGuardOf {S : Setup} {ℓ : ℕ}
    {S_dsl : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S_dsl}
    {ιW : Type} {W : OracleSpec ιW}
    {J : Iface S_dsl (unifSpec + W)}
    {C : _root_.ReductionDsl.GameCodec S_dsl (BhCliG S ℓ)}
    {σ : _root_.ReductionDsl.Ty S_dsl}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W)
    (hComp : _root_.ReductionDsl.Comp O J [σ, C.Q] (.prod C.R σ)) :
    QueryImpl (unifSpec + BhCliG S ℓ) (StateT (σ.denote × (ℕ → Bool)) (OracleComp (unifSpec + W))) := fun q =>
  match q with
  | .inl u => StateT.lift (query (spec := unifSpec + W) (.inl u))
  | .inr (.inr ⟨i, .inr P⟩) => StateT.mk fun (s, corr) => do
      let (r, s') ← simulateQ eW.impl
        ((Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl (C := C) hComp
          (.inr (.inr ⟨i, .inr P⟩))).run s)
      pure (r, (s', if r.isSome then Function.update corr i true else corr))
  | .inr (.inr ⟨i, .inl sq⟩) => StateT.mk fun (s, corr) =>
      if corr i then pure (bhSmDefaultWithSpqr (.inl sq), (s, corr))
      else do
        let (r, s') ← simulateQ eW.impl
          ((Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl (C := C) hComp
            (.inr (.inr ⟨i, .inl sq⟩))).run s)
        pure (r, (s', corr))
  | .inr (.inl t) => StateT.mk fun (s, corr) => do
      let (r, s') ← simulateQ eW.impl
        ((Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl (C := C) hComp
          (.inr (.inl t))).run s)
      pure (r, (s', corr))

/-- Parameterized over opaque `hComp` so `P_sat.handle` is never unfolded by `simp`. -/
private theorem simulateQ_wireHandler_guardPostCorrBh_eq {S : Setup} {ℓ : ℕ}
    {S_dsl : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S_dsl}
    {ιW : Type} {W : OracleSpec ιW}
    {J : Iface S_dsl (unifSpec + W)}
    {C : _root_.ReductionDsl.GameCodec S_dsl (BhCliG S ℓ)}
    {σ : _root_.ReductionDsl.Ty S_dsl}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W)
    (hComp : _root_.ReductionDsl.Comp O J [σ, C.Q] (.prod C.R σ))
    (oa : OracleComp (unifSpec + BhCliG S ℓ) Bool) (s : σ.denote) (corr : ℕ → Bool) :
    simulateQ eW.impl
      ((simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl (C := C) hComp)
          ((simulateQ (guardPostCorrBhStep S ℓ) oa).run' corr)).run s) =
      (fun p => (p.1, p.2.1)) <$>
        (simulateQ (wImplFsGuardOf (S := S) (ℓ := ℓ) eW hComp) oa).run (s, corr) := by
  have hAux : ∀ {α : Type} (ob : OracleComp (unifSpec + BhCliG S ℓ) α) (s : σ.denote) (corr : ℕ → Bool),
      simulateQ eW.impl
        ((simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl (C := C) hComp)
            ((simulateQ (guardPostCorrBhStep S ℓ) ob).run corr)).run s) =
        (fun p => ((p.1, p.2.2), p.2.1)) <$>
          (simulateQ (wImplFsGuardOf (S := S) (ℓ := ℓ) eW hComp) ob).run (s, corr) := by
    intro α ob
    induction ob using OracleComp.inductionOn with
    | pure a => intro s corr; simp
    | query_bind q mx ih =>
        intro s corr
        rcases q with u | t
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrBhStep, StateT.run_lift,
            bind_assoc, pure_bind]
          change simulateQ eW.impl
              ((Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl (C := C) hComp (.inl u)).run s >>=
                fun p => (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl (C := C) hComp)
                  ((simulateQ (guardPostCorrBhStep S ℓ) (mx p.1)).run corr)).run p.2) =
            (fun z => ((z.1, z.2.2), z.2.1)) <$>
              ((wImplFsGuardOf (S := S) (ℓ := ℓ) eW hComp (.inl u)).run (s, corr) >>=
                fun p => (simulateQ (wImplFsGuardOf (S := S) (ℓ := ℓ) eW hComp) (mx p.1)).run p.2)
          simp only [Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl, wImplFsGuardOf,
            StateT.run_lift, map_bind, bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_q, eW.impl_inl]
          exact bind_congr fun a => ih a s corr
        · rcases t with tL | ⟨i, sq⟩
          · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrBhStep, StateT.run_lift,
              simulateQ_stateT_query, wImplFsGuardOf, StateT.run_mk, map_bind, bind_assoc, pure_bind]
            exact bind_congr fun p => ih p.1 p.2 corr
          · rcases sq with sqL | P
            · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
                OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrBhStep, StateT.run_get,
                wImplFsGuardOf, StateT.run_mk, map_bind, bind_assoc, pure_bind]
              split_ifs
              · simp only [StateT.run_pure, simulateQ_pure, pure_bind]
                exact ih (bhSmDefaultWithSpqr (.inl sqL)) s corr
              · simp only [StateT.run_lift, simulateQ_bind, simulateQ_stateT_query, StateT.run_bind,
                  bind_assoc, pure_bind]
                exact bind_congr fun p => ih p.1 p.2 corr
            · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
                OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrBhStep, StateT.run_lift,
                simulateQ_stateT_query, wImplFsGuardOf, StateT.run_mk, map_bind, bind_assoc, pure_bind]
              refine bind_congr fun p => ?_
              split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure,
                simulateQ_pure, pure_bind]
              · exact ih p.1 p.2 (Function.update corr i true)
              · exact ih p.1 p.2 corr
  have h1 := congrArg ((fun p : (Bool × (ℕ → Bool)) × σ.denote => (p.1.1, p.2)) <$> ·) (hAux oa s corr)
  have hL : (fun p : (Bool × (ℕ → Bool)) × σ.denote => (p.1.1, p.2)) <$>
        simulateQ eW.impl
          ((simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl (C := C) hComp)
              ((simulateQ (guardPostCorrBhStep S ℓ) oa).run corr)).run s) =
      simulateQ eW.impl
        ((simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl (C := C) hComp)
            ((simulateQ (guardPostCorrBhStep S ℓ) oa).run' corr)).run s) := by
    rw [StateT.run', simulateQ_map, StateT.run_map, simulateQ_map]
    rfl
  rw [hL, Functor.map_map] at h1
  exact h1

private theorem adapterWireIsoR_impl_eq_wireBridge (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    (adapterWireIsoR S ℓ w hw0).impl = wireBridge (adapterCompileIfaceR S ℓ w hw0) := by
  funext q
  have h1 := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.adapterBridgeCompatJR S ℓ w hw0 q
  have hSimId : ∀ {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α),
      simulateQ (adapterWire S ℓ).bridge.toQueryImpl oa = oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q' mx ih =>
        rcases q' with u | wq <;>
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, adapterWire,
            _root_.MainSecurity.TargetWireBridge.toQueryImpl, unifBridge] <;>
          exact bind_congr ih
  rw [hSimId] at h1
  exact h1

set_option maxHeartbeats 800000 in
private theorem pSat_handle_revDh_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (s : (cliAdapterHop1PureSat S ℓ b qStart w hw0).σ.denote) :
    simulateQ (adapterWireIsoR S ℓ w hw0).impl
      ((Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl
          (cliAdapterHop1PureSat S ℓ b qStart w hw0).handle
          (.inr (.inl (.inl .revealDhSecrets)))).run s) =
      (fun kr => (kr, s)) <$>
        query (spec := unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
          (.inr (.inr (.inl (.inl .revealDhSecrets)))) := by
  let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  obtain ⟨_, nsH, _⟩ :=
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.noSamples_cliAdapterHop1Atomic S ℓ b qStart
  obtain ⟨_, opH, _⟩ :=
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart
  have hAtH : (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
        S ℓ b qStart x25519DecT x25519EncT).handle =
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT)
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt)
        (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
          S ℓ b qStart x25519DecT x25519EncT).handle := by
    dsimp only [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction]
    exact castCompCtx_eq_self_h _ _ _
  let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc
    (.inl (.inl .revealDhSecrets))) .nil)
  have hEval1 : simulateQ eW.impl (wireEval P_sat.handle ρ) = P_sat.handle.eval ρ := by
    rw [adapterWireIsoR_impl_eq_wireBridge,
      Computational.Proofs.WordRAM.Compile.WireBridge.wireBridge_sound]
  have hEval2 : P_sat.handle.eval ρ =
      simulateQ (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ X25519Pt (BhG S ℓ)).impl
        ((Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
          S ℓ b qStart x25519DecT x25519EncT).handle.eval ρ) :=
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.pureAdapterRedOf_handle_eval_eq
      S ℓ (Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds.adapterBaseMP ℓ) w hw0
      (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
        S ℓ b qStart x25519DecT x25519EncT) nsH opH ρ
  let sAt : (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
        S ℓ b qStart x25519DecT x25519EncT).σ.denote := s
  let sE2e : (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ).denote :=
    ofAtomicVal ℓ X25519Pt (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ) s
  have hEval3 : (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
        S ℓ b qStart x25519DecT x25519EncT).handle.eval ρ =
      (fun kr : KeyIndResponse => ((Sum.inl (Sum.inl (_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := X25519Pt) kr)), sAt) :
        ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).R.prod
          (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
            S ℓ b qStart x25519DecT x25519EncT).σ).denote)) <$>
        (query (spec := unifSpec + BhG S ℓ) (.inr (.inl (.inl .revealDhSecrets))) :
          OracleComp (unifSpec + BhG S ℓ) KeyIndResponse) := by
    rw [hAtH]
    have hToId : ∀ (t : _root_.ReductionDsl.Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))
        (h : (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy
            (S₁ := CryptoVerification.E2E.Costed.e2eSig ℓ)
            (S₂ := _root_.ReductionDsl.atomicSig ℓ X25519Pt)
            Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort t).denote = t.denote)
        (x : t.denote),
        cast h (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt t x) = x :=
      fun t _ x => Computational.Proofs.E2E.Dsl.AtomicLiftDefs.cast_toVal_ιSort ℓ X25519Pt t x
    have hS_to : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
        (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ) sE2e = s :=
      toAtomicVal_ofAtomicVal_h ℓ (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ) s
    let qRev : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote :=
      (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).qenc (.inl (.inl .revealDhSecrets))
    have hQ_to : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q qRev =
        (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc (.inl (.inl .revealDhSecrets)) := rfl
    have hEnv : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapEnv
        (S₁ := CryptoVerification.E2E.Costed.e2eSig ℓ)
        (S₂ := _root_.ReductionDsl.atomicSig ℓ X25519Pt)
        (Γ := [(Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
          S ℓ b qStart x25519DecT x25519EncT).σ,
          (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT).fSort
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT).toDen
        (Env.cons sE2e (Env.cons qRev Env.nil)) = ρ := by
      dsimp only [ρ, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapEnv,
        Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom]
      change Env.cons (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
          (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ) sE2e)
        (Env.cons (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
          (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q qRev) Env.nil) = _
      rw [hS_to, hQ_to]; rfl
    have hMapEv := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp_eval
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt)
      (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
        S ℓ b qStart x25519DecT x25519EncT).handle
      (Env.cons sE2e (Env.cons qRev Env.nil))
    rw [hEnv] at hMapEv
    refine hMapEv.trans ?_
    have hProg : (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
          S ℓ b qStart x25519DecT x25519EncT).handle.eval (Env.cons sE2e (Env.cons qRev Env.nil)) =
        (fun kr : KeyIndResponse => ((Sum.inl (Sum.inl (CryptoVerification.E2E.Costed.keyIndRenc (ℓ := ℓ) kr)), sE2e) :
          ((Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R.prod
            (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
              S ℓ b qStart x25519DecT x25519EncT).σ).denote)) <$>
          (query (spec := unifSpec + CryptoVerification.E2E.Costed.e2eComposedGameSpec S
            (CryptoVerification.E2E.BHDRCtlQuery S)
            (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) ℓ)
            (.inr (.inl (.inl .revealDhSecrets)))) := by
      have hGet0 : ∀ {S₀ : _root_.ReductionDsl.Sig} {t : _root_.ReductionDsl.Ty S₀}
          {Γ : List (_root_.ReductionDsl.Ty S₀)} (v : t.denote) (ρ : Env Γ),
          (Env.cons v ρ).get .zero = v := fun _ _ => rfl
      have hGetS : ∀ {S₀ : _root_.ReductionDsl.Sig} {t u : _root_.ReductionDsl.Ty S₀}
          {Γ : List (_root_.ReductionDsl.Ty S₀)} (v : u.denote) (ρ : Env Γ)
          (x : _root_.ReductionDsl.Var Γ t), (Env.cons v ρ).get (.succ x) = ρ.get x := fun _ _ _ => rfl
      let Γ_rev : List (_root_.ReductionDsl.Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
        [CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ),
         CryptoVerification.E2E.Costed.keyIndQT S,
         _root_.ReductionDsl.Ty.sum (CryptoVerification.E2E.Costed.keyIndQT S)
           (CryptoVerification.E2E.Costed.sidT S),
         Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ,
         (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]
      have hStepRev : ∀ (kr : (CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)).denote),
          (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.stepBaseMirrorHop1Expr S b
            (decT := x25519DecT) (encT := x25519EncT) (Γ := Γ_rev) (.snd (.snd .v3)) .v1 .v0).eval
            (Env.cons kr (Env.cons (CryptoVerification.E2E.Costed.keyIndQenc (S := S) .revealDhSecrets)
              (Env.cons (Sum.inl (CryptoVerification.E2E.Costed.keyIndQenc (S := S) .revealDhSecrets))
                (Env.cons sE2e (Env.cons qRev Env.nil))))) = sE2e.2.2 := fun kr => by
        unfold Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.stepBaseMirrorHop1Expr
          CryptoVerification.E2E.Costed.keyIndQenc
        simp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0,
          _root_.ReductionDsl.Expr.v1, _root_.ReductionDsl.Expr.v3, _root_.ReductionDsl.Expr.v6,
          hGet0, hGetS]
      dsimp only [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog,
        Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Handle]
      rw [_root_.ReductionDsl.Comp.eval.eq_def]
      simp only [_root_.ReductionDsl.Expr.eval, hGet0, hGetS, qRev]
      dsimp only [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterKiOrCtlArmHop1]
      rw [_root_.ReductionDsl.Comp.eval.eq_def]
      simp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0, hGet0]
      rw [_root_.ReductionDsl.Comp.eval.eq_def]
      dsimp only
      have hIsRo : (Computational.Proofs.E2E.Dsl.CliAdapterTblByKind.isRoQueryExpr
          (O := CryptoVerification.E2E.Costed.e2eAdapterOps ℓ x25519DecT x25519EncT)
          (Γ := [CryptoVerification.E2E.Costed.keyIndQT S,
                 _root_.ReductionDsl.Ty.sum (CryptoVerification.E2E.Costed.keyIndQT S)
                   (CryptoVerification.E2E.Costed.sidT S),
                 Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ,
                 (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
          (.var .zero)).eval
          (Env.cons (CryptoVerification.E2E.Costed.keyIndQenc (S := S) .revealDhSecrets)
            (Env.cons (Sum.inl (CryptoVerification.E2E.Costed.keyIndQenc (S := S) .revealDhSecrets))
              (Env.cons sE2e (Env.cons qRev Env.nil)))) = false := by
        unfold Computational.Proofs.E2E.Dsl.CliAdapterTblByKind.isRoQueryExpr
          CryptoVerification.E2E.Costed.keyIndQenc
        simp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0, hGet0]
      dsimp only [qRev] at hIsRo hStepRev
      rw [hIsRo]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [_root_.ReductionDsl.Comp.eval.eq_def]
      dsimp only [Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliQuery]
      rw [_root_.ReductionDsl.Comp.eval.eq_def]
      dsimp only
      have hCallRev :
          ((Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ).dec
              CryptoVerification.E2E.Costed.E2EAdapterTag.ki
              (CryptoVerification.E2E.Costed.keyIndQenc (S := S) .revealDhSecrets) <$>
            (liftM (OracleSpec.query ((Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ).enc
              CryptoVerification.E2E.Costed.E2EAdapterTag.ki
              (CryptoVerification.E2E.Costed.keyIndQenc (S := S) .revealDhSecrets))) :
              OracleComp (unifSpec + CryptoVerification.E2E.Costed.e2eComposedGameSpec S
                (CryptoVerification.E2E.BHDRCtlQuery S)
                (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) ℓ) _)) =
          CryptoVerification.E2E.Costed.keyIndRenc (ℓ := ℓ) <$>
            (query (spec := unifSpec + CryptoVerification.E2E.Costed.e2eComposedGameSpec S
              (CryptoVerification.E2E.BHDRCtlQuery S)
              (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) ℓ)
              (.inr (.inl (.inl .revealDhSecrets)))) := rfl
      simp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v3,
        hGet0, hGetS, _root_.ReductionDsl.Comp.eval]
      simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
      refine bind_congr fun kr => ?_
      have hS := hStepRev (CryptoVerification.E2E.Costed.keyIndRenc (ℓ := ℓ) kr)
      dsimp only [_root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v3] at hS
      rw [hS]
      rfl
    rw [hProg, Functor.map_map]
    refine congrArg (· <$> _) (funext fun kr => ?_)
    have hKrEq : (CryptoVerification.E2E.Costed.keyIndRenc (ℓ := ℓ) kr :
        (CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)).denote) =
        _root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := X25519Pt) kr := by
      cases kr <;> rfl
    have hR : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
        (Sum.inl (Sum.inl (CryptoVerification.E2E.Costed.keyIndRenc (ℓ := ℓ) kr))) =
        Sum.inl (Sum.inl (_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := X25519Pt) kr)) := by
      have h1 := hToId (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R rfl
        (Sum.inl (Sum.inl (CryptoVerification.E2E.Costed.keyIndRenc (ℓ := ℓ) kr)))
      dsimp only [cast_eq] at h1
      exact h1.trans (by rw [hKrEq]; rfl)
    exact Prod.ext hR hS_to
  have hEval123 : simulateQ eW.impl (wireEval P_sat.handle ρ) =
      (fun kr : KeyIndResponse => ((Sum.inl (Sum.inl (_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := X25519Pt) kr)), s) :
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).R.prod P_sat.σ).denote)) <$>
        (query (spec := unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ))
          (.inr (.inr (.inl (.inl .revealDhSecrets)))) :
          OracleComp (unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)) KeyIndResponse) := by
    rw [hEval1, hEval2, hEval3, simulateQ_map]
    simp only [Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE,
      Computational.Proofs.ReductionDsl.OpQuery.TEmbed.impl,
      Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid,
      simulateQ_spec_q, id_map]
    rfl
  dsimp only [Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl, StateT.run_mk]
  rw [simulateQ_map, hEval123, Functor.map_map]
  refine congrArg (· <$> _) (funext fun kr => ?_)
  have hDec : _root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := X25519Pt)
      (_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := X25519Pt) kr) = kr := by
    cases kr <;> simp [_root_.ReductionDsl.keyIndRdec, _root_.ReductionDsl.keyIndRenc,
      _root_.ReductionDsl.bundleOfV, _root_.ReductionDsl.bundleV,
      _root_.ReductionDsl.hdrOfV, _root_.ReductionDsl.hdrV,
      _root_.ReductionDsl.drKeyOfV, _root_.ReductionDsl.drKeyV]
  exact Prod.ext hDec rfl

/-- On any SM query with `qStart ≤ i` (and `qStart ≤ 2 ^ (w - 2)`), `cliAdapterHop1PureSat.handle`
takes the out-of-range branch and returns `(bhSmDefaultWithSpqr sq, s)` purely (so on `SM.corr`,
it returns `none` and `corr` stays unchanged!). -/
private theorem pSat_handle_smGe_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (hqSub2 : qStart ≤ 2 ^ (w - 2))
    (s : (cliAdapterHop1PureSat S ℓ b qStart w hw0).σ.denote)
    (i : ℕ) (hiGe : qStart ≤ i)
    (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain) :
    simulateQ (adapterWireIsoR S ℓ w hw0).impl
      ((Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl
          (cliAdapterHop1PureSat S ℓ b qStart w hw0).handle
          (.inr (.inr ⟨i, sq⟩))).run s) =
      pure (bhSmDefaultWithSpqr sq, s) := by
  let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  obtain ⟨_, nsH, _⟩ :=
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.noSamples_cliAdapterHop1Atomic S ℓ b qStart
  obtain ⟨_, opH, _⟩ :=
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart
  have hAtH : (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
        S ℓ b qStart x25519DecT x25519EncT).handle =
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT)
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt)
        (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
          S ℓ b qStart x25519DecT x25519EncT).handle := by
    dsimp only [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction]
    exact castCompCtx_eq_self_h _ _ _
  let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc (.inr ⟨i, sq⟩)) .nil)
  have hEval1 : simulateQ eW.impl (wireEval P_sat.handle ρ) = P_sat.handle.eval ρ := by
    rw [adapterWireIsoR_impl_eq_wireBridge,
      Computational.Proofs.WordRAM.Compile.WireBridge.wireBridge_sound]
  have hEval2 : P_sat.handle.eval ρ =
      simulateQ (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ X25519Pt (BhG S ℓ)).impl
        ((Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
          S ℓ b qStart x25519DecT x25519EncT).handle.eval ρ) :=
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.pureAdapterRedOf_handle_eval_eq
      S ℓ (Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds.adapterBaseMP ℓ) w hw0
      (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
        S ℓ b qStart x25519DecT x25519EncT) nsH opH ρ
  let sE2e : (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ).denote :=
    ofAtomicVal ℓ X25519Pt (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ) s
  let qSm : (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).Q.denote :=
    (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).qenc
      (clampSatGq_h w (.inr ⟨i, sq⟩))
  have hEnv : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapEnv
      (S₁ := CryptoVerification.E2E.Costed.e2eSig ℓ)
      (S₂ := _root_.ReductionDsl.atomicSig ℓ X25519Pt)
      (Γ := [(Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
        S ℓ b qStart x25519DecT x25519EncT).σ,
        (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).Q])
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT).fSort
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT).toDen
      (Env.cons sE2e (Env.cons qSm Env.nil)) = ρ :=
    (rho_handle_state_eq_mapEnv_h S ℓ w s (.inr ⟨i, sq⟩)).symm
  have hMapEv := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp_eval
    (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT)
    (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt)
    (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
      S ℓ b qStart x25519DecT x25519EncT).handle
    (Env.cons sE2e (Env.cons qSm Env.nil))
  rw [hEnv] at hMapEv
  have hNotLt : ¬ (min i (2 ^ (w - 2)) < qStart) := by omega
  let rNone : (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).R.denote :=
    (Computational.Proofs.E2E.Dsl.TablesHonest.adapterNoneSmRespExpr
      (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT) (Γ := [])).eval .nil
  have hProg : (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog
        S ℓ b qStart x25519DecT x25519EncT).handle.eval (Env.cons sE2e (Env.cons qSm Env.nil)) =
      pure (rNone, sE2e) := by
    dsimp only [Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog,
      Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Handle,
      qSm, clampSatGq_h, CryptoVerification.E2E.Costed.e2eAdapterCodec]
    rw [_root_.ReductionDsl.Comp.eval.eq_def]
    simp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Env.get]
    rw [_root_.ReductionDsl.Comp.eval.eq_def]
    simp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Env.get,
      _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v1,
      show decide (min i (2 ^ (w - 2)) < qStart) = false from decide_eq_false hNotLt,
      Bool.false_eq_true, ↓reduceIte, _root_.ReductionDsl.Comp.eval]
    rfl
  have hEval3 : (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
        S ℓ b qStart x25519DecT x25519EncT).handle.eval ρ =
      (pure (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal ℓ X25519Pt
        (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ CryptoVerification.E2E.bhCtlUnStart).R rNone, s) :
        OracleComp (unifSpec + BhG S ℓ)
          ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).R.prod
            (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Atomic
              S ℓ b qStart x25519DecT x25519EncT).σ).denote) := by
    rw [hAtH]
    refine hMapEv.trans ?_
    rw [hProg]
    exact (map_pure _ (rNone, sE2e)).trans (congrArg pure (Prod.ext rfl (toAtomicVal_ofAtomicVal_h ℓ _ s)))
  dsimp only [Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl, StateT.run_mk]
  rw [simulateQ_map, hEval1, hEval2, hEval3, simulateQ_pure]
  refine (map_pure _ _).trans (congrArg pure (Prod.ext ?_ rfl))
  rw [rdec_sat_toAtomicVal_h]
  rcases sq with (((_ | _) | _) | _) | _ <;> rfl

private theorem mk_ramPhaseHaltsStepAt_of_pureExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S steps fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀)
    (e : PureExec w T S memOK p steps c₀ c₁)
    (hq : c₀.queries ≤ Q)
    (hRest : ramRunHaltsAt W w p T Q S ansW memOK post fuel c₁)
    (hf : steps + fuel = T) :
    RAMPhaseHaltsStepAt W w p T Q S ansW memOK post snap bs :=
  ⟨c₀, hLoad, hf ▸ e.ramRunHaltsAt hq hRest⟩

private theorem evalRAMPhase_eq_of_ramLoad_pureExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S steps fuel : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀)
    (e : PureExec w T S memOK p steps c₀ c₁)
    (hf : steps + fuel = T) :
    evalRAMPhase (spec := W) w RAMMacros.none p T snap bs =
      (fun o => match o with | some p => p | none => ([], RAMSnapshot.empty r)) <$>
        ((fun o => o.map fun (out, c) => (out, (⟨c.data, c.touched⟩ : RAMSnapshot r))) <$>
          ramRunWithin (spec := W) w RAMMacros.none p T fuel c₁) := by
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase
  rw [hLoad]; dsimp only
  have hRun := e.ramRunWithin (W := W) (fuel := fuel)
  rw [hf] at hRun
  rw [hRun]
  simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
  refine bind_congr fun o => by cases o <;> rfl

private theorem mk_ramPhaseCanonQueriesWhere_of_pureExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S steps fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀)
    (e : PureExec w T S memOK p steps c₀ c₁)
    (hRest : ramCanonQueriesWhere W w qBufOK p T ansW fuel c₁)
    (hf : steps + fuel = T) :
    RAMPhaseCanonQueriesWhere W w qBufOK p T ansW snap bs := by
  intro c' hL'
  cases Option.some.inj (hLoad.symm.trans hL')
  exact hf ▸ e.ramCanonQueriesWhere hRest

private theorem ramCanonQueriesWhere_mono_h {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {qBuf₁ qBuf₂ : ℕ → List Bool → Prop}
    (hImp : ∀ rawLen bs, qBuf₁ rawLen bs → qBuf₂ rawLen bs) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere W w qBuf₁ p T ansW fuel c →
      ramCanonQueriesWhere W w qBuf₂ p T ansW fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, h => by
      refine ⟨?_, fun st hst => ?_⟩
      · cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len o ol =>
                intro hT
                have h1 := h.1
                rw [hp] at h1
                exact hImp _ _ (h1 hT)
            | _ => trivial
      · cases st with
        | next c' => exact ramCanonQueriesWhere_mono_h hImp (h.2 (.next c') hst)
        | fault | halt _ _ => trivial

private theorem simulateQ_wireComp_eq_of_wireQDom
    {S : _root_.ReductionDsl.Sig} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface S (unifSpec + W)} {A : AnsPred J}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W)
    {honestH : (q : W.Domain) → W.Range q → Prop}
    {impl₁ : QueryImpl (unifSpec + W) (OracleComp (unifSpec + specHonest W honestH))}
    (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u))
    (Q : W.Domain → Prop)
    (hInr : ∀ q, Q q → impl₁ (.inr q) = restrictHonest honestH (.inr q))
    (hHonA : ∀ g x a, Q (eW.toQ ⟨g, x⟩) → honestH (eW.toQ ⟨g, x⟩) a →
      A g x (eW.ansBack ⟨g, x⟩ a))
    {α : Type} (oa : OracleComp (unifSpec + wireSpec J) α)
    (hWD : WireQDom J A (fun g x => Q (eW.toQ ⟨g, x⟩)) oa) :
    simulateQ (impl₁ ∘ₛ eW.impl) oa = simulateQ (restrictHonest honestH ∘ₛ eW.impl) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | ⟨g, x⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, QueryImpl.compose, eW.impl_inl, simulateQ_spec_q]
        rw [hInl]
        exact bind_congr fun v => ih v (hWD v)
      · obtain ⟨hQ, hCont⟩ := hWD
        have hEqQ : (impl₁ ∘ₛ eW.impl) (Sum.inr ⟨g, x⟩) =
            (restrictHonest honestH ∘ₛ eW.impl) (Sum.inr ⟨g, x⟩) := by
          simp only [QueryImpl.compose, eW.impl_inr, simulateQ_map, simulateQ_spec_q, hInr _ hQ]
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map]
        rw [hEqQ]
        simp only [QueryImpl.compose, eW.impl_inr, simulateQ_map, simulateQ_spec_q, restrictHonest]
        simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
        exact bind_congr fun ⟨a, ha⟩ => ih _ (hCont _ (hHonA g x a hQ ha))

private theorem pSat_handle_noBad_evalRAMPhase (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w hw0)}
    {p : RAMProgram numRegs} {t : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {σ : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ X25519Pt)}
    (hσ : σ = hop1SatStateTy S ℓ)
    {c : _root_.ReductionDsl.Comp (_root_.ReductionDsl.atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w hw0) [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      ((e2eBhAdapterCodecSat S ℓ X25519Pt w).R.prod σ)}
    (hc : HEq c ((hndlHop1Pipeline S ℓ w hw0).liftComp
      (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
        x25519DecT x25519EncT).handle))
    {s : σ.denote} {gq : (BhCliGA S ℓ).Domain}
    {β : Type} {m : ((e2eBhAdapterCodecSat S ℓ X25519Pt w).R.prod σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt) A p t snap bs c
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) m Rel)
    {P : (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop}
    (hAns : ∀ g x a, P ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a →
      A g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a))
    (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    OracleComp.IsQueryBoundP
      (simulateQ (restrictHonest (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) P)
        (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none p t snap bs))
      (isBadSum (W := MPrimGA ℓ X25519Pt + BhGA S ℓ) (fun q => isBadInnerHop1Q q = true)) 0 := by
  cases hσ
  cases hc
  have h0 := pSat_handle_noBad_wireQDom_full S ℓ b qStart w hw0 A s gq hneRev
  have hWD : WireQDom (adapterCompileIfaceR S ℓ w hw0) A
      (fun g x => ¬ (isBadInnerHop1Q ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = true))
      (wireEval ((hndlHop1Pipeline S ℓ w hw0).liftComp
        (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
          x25519DecT x25519EncT).handle)
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
    generalize wireEval ((hndlHop1Pipeline S ℓ w hw0).liftComp
      (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
        x25519DecT x25519EncT).handle)
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) = oa at h0 ⊢
    exact wireQDom_mono (adapterCompileIfaceR S ℓ w hw0)
      (fun _ _ hF hT => by rw [hF] at hT; cases hT) h0
  exact isQueryBoundP_zero_evalRAMPhase_of_phaseOKG (adapterWireIsoR S ℓ w hw0) hOK hAns
    (bad := fun q => isBadInnerHop1Q q = true) hWD

private theorem pSat_handle_castImpl_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {honestH : (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop}
    {impl₁ : QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestH))}
    (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u))
    (hInr : ∀ q, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      impl₁ (.inr q) = restrictHonest honestH (.inr q))
    (hHonA : ∀ g x a,
      (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      honestH ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a →
      A g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a))
    {σ : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ X25519Pt)}
    (hσ : σ = hop1SatStateTy S ℓ)
    {c : _root_.ReductionDsl.Comp (_root_.ReductionDsl.atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w hw0) [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      ((e2eBhAdapterCodecSat S ℓ X25519Pt w).R.prod σ)}
    (hc : HEq c ((hndlHop1Pipeline S ℓ w hw0).liftComp
      (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
        x25519DecT x25519EncT).handle))
    (s : σ.denote) (gq : (BhCliGA S ℓ).Domain)
    (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    simulateQ (impl₁ ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval c (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) =
      simulateQ (restrictHonest honestH ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval c (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  cases hσ
  cases hc
  have h0 := pSat_handle_noBad_wireQDom_full S ℓ b qStart w hw0 A s gq hneRev
  have hWD := wireQDom_mono (adapterCompileIfaceR S ℓ w hw0)
    (Q₁ := fun g x => isBadInnerHop1Q ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
    (Q₂ := fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
      (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
    (fun _ _ hF hEq => by rw [hEq] at hF; simp [isBadInnerHop1Q] at hF) h0
  exact simulateQ_wireComp_eq_of_wireQDom (adapterWireIsoR S ℓ w hw0) hInl _ hInr hHonA _ hWD

private theorem pSat_init_castImpl_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {honestH : (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop}
    {impl₁ : QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestH))}
    (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u))
    (hInr : ∀ q, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      impl₁ (.inr q) = restrictHonest honestH (.inr q))
    (hHonA : ∀ g x a,
      (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      honestH ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a →
      A g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a))
    {σ : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ X25519Pt)}
    (hσ : σ = hop1SatStateTy S ℓ)
    {c : _root_.ReductionDsl.Comp (_root_.ReductionDsl.atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w hw0) [.unit] (.prod .unit σ)}
    (hc : HEq c ((hndlHop1Pipeline S ℓ w hw0).liftComp
      (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
        x25519DecT x25519EncT).init)) :
    simulateQ (impl₁ ∘ₛ (adapterWireIsoR S ℓ w hw0).impl) (wireEval c (.cons () .nil)) =
      simulateQ (restrictHonest honestH ∘ₛ (adapterWireIsoR S ℓ w hw0).impl) (wireEval c (.cons () .nil)) := by
  cases hσ
  cases hc
  have hWD := (hndlHop1Pipeline S ℓ w hw0).wireQDom_liftComp_of_compQFit A
    (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
      (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
    (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
      x25519DecT x25519EncT).init
    (simpleComp_cliAdapterHop1Prog_h S ℓ b qStart).1
    (compOps_cliAdapterHop1Prog_h S ℓ b qStart).1
    (.cons () .nil) trivial
  exact simulateQ_wireComp_eq_of_wireQDom (adapterWireIsoR S ℓ w hw0) hInl _ hInr hHonA _ hWD

private theorem pSat_finish_castImpl_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {honestH : (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop}
    {impl₁ : QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestH))}
    (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u))
    (hInr : ∀ q, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      impl₁ (.inr q) = restrictHonest honestH (.inr q))
    (hHonA : ∀ g x a,
      (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      honestH ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a →
      A g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a))
    {σ : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ X25519Pt)}
    (hσ : σ = hop1SatStateTy S ℓ)
    {c : _root_.ReductionDsl.Comp (_root_.ReductionDsl.atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w hw0) [σ, .bool] .bool}
    (hc : HEq c ((hndlHop1Pipeline S ℓ w hw0).liftComp
      (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
        x25519DecT x25519EncT).finish))
    (s : σ.denote) (bOut : Bool) :
    simulateQ (impl₁ ∘ₛ (adapterWireIsoR S ℓ w hw0).impl) (wireEval c (.cons s (.cons bOut .nil))) =
      simulateQ (restrictHonest honestH ∘ₛ (adapterWireIsoR S ℓ w hw0).impl) (wireEval c (.cons s (.cons bOut .nil))) := by
  cases hσ
  cases hc
  have h1 := (hndlHop1Pipeline S ℓ w hw0).wireQDom_liftComp_of_compQFit A
    (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
      (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
    (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
      x25519DecT x25519EncT).finish
    (simpleComp_cliAdapterHop1Prog_h S ℓ b qStart).2.2
    (compOps_cliAdapterHop1Prog_h S ℓ b qStart).2.2
    (.cons (ofAtomicVal ℓ X25519Pt (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ) s)
      (.cons bOut .nil)) trivial
  have hEnv :
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapEnv
        (hndlHop1Pipeline S ℓ w hw0).H.fSort
        (hndlHop1Pipeline S ℓ w hw0).H.toDen
        (Γ := [Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ, .bool])
        (.cons (ofAtomicVal ℓ X25519Pt (Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterStateTy S ℓ) s)
          (.cons bOut .nil)) =
      .cons s (.cons bOut .nil) := by
    dsimp only [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapEnv]
    congr 1
    exact toAtomicVal_ofAtomicVal_h ℓ _ s
  have h1' : WireQDom (adapterCompileIfaceR S ℓ w hw0) A
      (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
      (wireEval ((hndlHop1Pipeline S ℓ w hw0).liftComp
        (Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList.cliAdapterHop1Prog S ℓ b qStart
          x25519DecT x25519EncT).finish) (.cons s (.cons bOut .nil))) := hEnv ▸ h1
  exact simulateQ_wireComp_eq_of_wireQDom (adapterWireIsoR S ℓ w hw0) hInl _ hInr hHonA _ h1'

/-- Reverse direction of `ramLoad_proj8Lt`: lift a `ramLoad` on `proj8Lt B snap` to `snap`. -/
private theorem ramLoad_of_proj8Lt {r w B : ℕ} (snap : RAMSnapshot (r + 8)) (bs : List Bool)
    (hInB : 1 + wordsFor w bs.length ≤ B) (hw0 : 0 < w)
    {c₀ : RAMCfg r} (hLoad₀ : _root_.MainSecurity.ramLoad w (proj8Lt B snap) bs = some c₀) :
    ∃ c : RAMCfg (r + 8),
      _root_.MainSecurity.ramLoad w snap bs = some c ∧
      CfgLiftLtRel B 0 0 snap.data.regs snap.data.mem (snap.touched.filter (B ≤ ·)) c c₀ := by
  obtain ⟨hFit1, hFit2, _⟩ := ramLoad_eq_some_props hLoad₀
  obtain ⟨c, hc⟩ : ∃ c, _root_.MainSecurity.ramLoad w snap bs = some c := by
    unfold _root_.MainSecurity.ramLoad; simp only [hFit1, hFit2, and_self, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨c₀', hLoad₀', hRel⟩ := ramLoad_proj8Lt snap bs hInB hw0 hc
  cases Option.some.inj (hLoad₀'.symm.trans hLoad₀)
  have hF : snap.touched.filter (fun a => ¬ a < B) = snap.touched.filter (B ≤ ·) := by
    ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
  exact ⟨c, hc, hF ▸ hRel⟩

private theorem shortAnsNonemptyAt_mprim_h (ℓ : ℕ) :
    ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) := fun q =>
  let ⟨a, ha⟩ := Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch.shortAnsNonemptyAt_mprimAllCapBudget
    (ℓ := ℓ) (Pt := X25519Pt)
    Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge.x25519Pt_encode_le_512 q
  ⟨a, le_trans ha (Nat.add_le_add_left
    (Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch.mprimAllCapBudget_le_mprimAnsBudget ℓ q) _)⟩

/-- Shared snapshot invariant for `hndlHop1Transducer`: tracks inner invariant on `< corrBase`
while keeping all touched addresses inside `[0, ramTime c1_exec qTot nIO)`. -/
private def hndlHop1InvL (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (m : ℕ) (rem : Fin 2 → ℕ)
    (snap : RAMSnapshot (hndlHop1Transducer S ℓ qep b qStart qs w
      (hndlCliWireBound S b qStart n) hwWin hS hℓ hW).r) : Prop :=
  let n_h := hndlCliWireBound S b qStart n
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n_h
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let counts := bhKindCounts b qStart qDR
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n_h
  let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧
  (∀ a ∈ snap.touched, a < ramTime c1_exec qTot nIO) ∧
  ∃ s, H.w0.InvN m rem (proj8Lt corrBase snap) s ∧ H.w0.Reach m s

private theorem nat_fsProl_sub_le (ct L N : ℕ) (h1 : ct = 0) (h2 : L ≤ N) (h3 : 2 ^ 28 ≤ N) :
    ct + (4 * L + 4506) ≤ 5 * (N + 1) := by
  have h4506 : 4506 ≤ 2 ^ 28 :=
    le_trans (by decide : 4506 ≤ 2 ^ 13) (Nat.pow_le_pow_right (by decide) (by decide))
  have hN : 4506 ≤ N := le_trans h4506 h3
  calc ct + (4 * L + 4506) = 4 * L + 4506 := by rw [h1, Nat.zero_add]
    _ ≤ 4 * N + N := Nat.add_le_add (Nat.mul_le_mul_left 4 h2) hN
    _ = 5 * N := by rw [← Nat.succ_mul]
    _ ≤ 5 * (N + 1) := Nat.mul_le_mul_left 5 (Nat.le_succ N)

set_option maxHeartbeats 800000 in
/-- Phase halting & canonical-query obligations for `hndlHop1Transducer` under `hndlHop1InvL`. -/
private theorem hndlHop1_phases_closed (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n_h
    let nIO := sessionIOBound ℓ qep n_h
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
    let ws := adapterWire S ℓ
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
    let InvL := hndlHop1InvL S ℓ qep b qStart qs w n hwWin hS hℓ hW
    (RAMPhaseHaltsStepAt W w R_h.initP R_h.tInit 0 H.w0.S_mem ansW memOK
      (fun _ snap₀ => InvL qTot counts snap₀)
      (RAMSnapshot.empty R_h.r) (BitCodec.encode ()) ∧
     RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.initP R_h.tInit ansW
      (RAMSnapshot.empty R_h.r) (BitCodec.encode ())) ∧
    (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (gq : (BhCliGA S ℓ).Domain),
      InvL (m + 1) rem snap →
      0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ n_h →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tH := stepFuel w R_h.tStep R_h.tStepK ws.game gq
      RAMPhaseHaltsStepAt W w R_h.handleP tH 1 H.w0.S_mem ansW memOK
        (fun out snap' =>
          out.length ≤ nAns ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          InvL m rem' snap')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
        R_h.handleP tH ansW snap (BitCodec.encode gq)) ∧
    (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (bOut : Bool),
      InvL m rem snap →
      RAMPhaseHaltsStepAt W w R_h.finishP R_h.tFin 0 H.w0.S_mem ansW memOK
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
        snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.finishP R_h.tFin ansW
        snap (BitCodec.encode bOut)) := by
  intro n_h qDR qTot nAns nIO c1_exec counts H R_h W ansW ws memOK InvL
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n_h
  let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n_h hwWin
    (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  let E := hop1EMF ℓ w
  let sc := adapterSampCodeR S ℓ w hw0
  let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
  let ansW_tight := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  have hInitLt := hndlHop1Base_init_halts_canon_lt S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hFinLt := hndlHop1Base_finish_halts_canon_lt S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hHandleLt := hndlHop1Base_handle_halts_canon_flat_lt S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hLastH := hndlHop1Base_handle_last_eq S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hCorrBaseGtHB := hndlHop1Base_corrBase_gt_HB S ℓ qep b qStart qs n_h
  obtain ⟨_, _, _, _, hReqS, _, _, _, _, _, _, hXbS, _, _,
      _, hFitsS, _, hFsLe, _, hDsS, _, _, _, _⟩ := H.ok
  have hW_lt : (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwWin.1
  have hnIO_ge_28 : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hRamGe : 1024 * (nIO + 1) ≤ ramTime c1_exec qTot nIO := by
    unfold ramTime ramTimeK ramQueryIOK ramTime0
    have : 1 * (nIO + 1) ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
    omega
  have hCorrAdd : corrBase + qStart = ramTime c1_exec qTot nIO := by
    dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, qDR, nIO] at hCorrBaseGtHB ⊢; omega
  have hCorrBaseGeHB : compNatHB nIO ≤ corrBase := by
    dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, qDR, nIO] at hCorrBaseGtHB ⊢; omega
  have hMulW : 16 * ramTime c1_exec qTot nIO + nIO + 1 ≤
      (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hFitCorrEnd : Fits w (corrBase + qStart) := by
    rw [hCorrAdd]; exact lt_of_le_of_lt (by omega) hW_lt
  have hqSub2 : qStart ≤ 2 ^ (w - 2) := by
    have hPowEq : 4 * 2 ^ (w - 2) = 2 ^ w := by
      have hw2 : 2 ≤ w := le_trans (by decide) hwWin.1
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.add_sub_of_le hw2]
    omega
  have hq192 : qStart < 2 ^ 192 := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hwWin.2
    have : 2 ^ (w - 2) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by have := hwWin.1; omega)
    omega
  obtain ⟨hOps, _, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  have hU := cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0
  have hwB : 23 * w + 30 ≤ 128 * 35 :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 23 hwWin.2) 30) (by norm_num)
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35'
    (O := _root_.ReductionDsl.atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have genStep := concreteCompileComp_okAtOn_on E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0)
    hExtOn hSampOK qcSpec.qc_ok (le_refl 35) hwB hXbS hOps.2.1 hU.handle
  have hStepOK_canon : ∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (BitCodec.encode gq).length ≤ n_h →
      H.w0.InvN (m + 1) rem snap s → H.w0.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt)
        qcSpec.A R₁.handleP (H.w0.fS gq) snap (ws.game.encQ gq) P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
        (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
          (H.w0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)))) := by
    intro m rem gq snap s hm hpos hrem hgq hI hR
    obtain ⟨hfle, hds⟩ := hDsS m rem gq snap s hm hpos hrem hgq hI hR
    exact phaseOKG_mono w RAMMacros.none (aEnc ℓ X25519Pt)
      qcSpec.A _ hfle _ _ _ _ _ _
      (phaseOKG_of_genOKCF genStep H.w0.rc.step (le_trans (Nat.le_add_left _ _) hReqS.1)
        snap (ws.game.encQ gq) _ _ le_rfl id _ hds (hFitsS m rem gq snap s hm hpos hrem hgq hI hR))
  have hRemUpd : ∀ (rem : Fin 2 → ℕ) (gq : (BhCliGA S ℓ).Domain),
      (∀ k, rem k ≤ counts k) →
      ∀ k, Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k ≤ counts k := by
    intro rem gq hrem k
    by_cases heq : bhQueryKind gq = k
    · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hrem _)
    · rw [Function.update_of_ne (Ne.symm heq)]; exact hrem k
  have hLawW : LawfulBitCodec W.Domain :=
    lawfulBitCodec_sum (lawful_mPrimG_domain ℓ X25519Pt lawful_x25519Pt) (lawful_bhGADomain S ℓ)
  have hSMemEq : H.w0.S_mem = ramTime c1_exec qTot nIO :=
    hndlHop1Base_sMem_eq S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hNE : ShortAnsNonemptyAt W ansW :=
    Computational.Proofs.WordRAM.Link.BankedChainLinkers.shortAnsNonemptyAt_sum
      (shortAnsNonemptyAt_mprim_h ℓ)
      (shortAnsNonemptyAt_hndlBh S ℓ b qStart)
  have hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁ :=
    fun _ _ hSub hm a ha => hm a (hSub ha)
  have hBaseCard : (Finset.range (ramTime c1_exec qTot nIO)).card ≤ H.w0.S_mem := by
    rw [hSMemEq]; simp
  have hBaseMem : memOK (Finset.range (ramTime c1_exec qTot nIO)) :=
    fun a ha => Finset.mem_range.mp ha
  have hCorrTch : ∀ k < qStart, corrBase + k ∈ Finset.range (ramTime c1_exec qTot nIO) :=
    fun k hk => Finset.mem_range.mpr (by omega)
  let pI : RAMProgram (numRegs + 8) := R_h.initP
  let pH : RAMProgram (numRegs + 8) := R_h.handleP
  let pF : RAMProgram (numRegs + 8) := R_h.finishP
  let pI₁ : RAMProgram numRegs := R₁.initP
  let pH₁ : RAMProgram numRegs := R₁.handleP
  let pF₁ : RAMProgram numRegs := R₁.finishP
  have hSliceI : ∀ k, pI[k + 0]? = (pI₁[k]?).map (shiftLiftInstr8 0) := by
    intro k; change (liftRegs8 (r := numRegs) pI₁)[k + 0]? = _; simp [liftRegs8, shiftLift8]
  have hSliceF : ∀ k, pF[k + 0]? = (pF₁[k]?).map (shiftLiftInstr8 0) := by
    intro k; change (liftRegs8 (r := numRegs) pF₁)[k + 0]? = _; simp [liftRegs8, shiftLift8]
  have hSliceH_pre : ∀ j < 112, pH[j]? = (hndlHop1FsPrologue (r := numRegs) w qStart corrBase)[j]? := by
    intro j hj
    change (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
      shiftLift8 (r := numRegs) 112 pH₁.dropLast ++
      corrEpilogueCode (r := numRegs) qStart corrBase (112 + (pH₁.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]? = _
    rw [List.getElem?_append_left (by simp [hndlHop1FsPrologue_length]; omega),
      List.getElem?_append_left (by rw [hndlHop1FsPrologue_length]; exact hj)]
  have hSliceH_body : ∀ k < pH₁.length - 1, pH[k + 112]? = (pH₁[k]?).map (shiftLiftInstr8 112) := by
    intro k hk
    change (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
      shiftLift8 (r := numRegs) 112 pH₁.dropLast ++
      corrEpilogueCode (r := numRegs) qStart corrBase (112 + (pH₁.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[k + 112]? = _
    have hL1 : (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
        shiftLift8 (r := numRegs) 112 pH₁.dropLast).length = 112 + (pH₁.length - 1) := by
      simp [hndlHop1FsPrologue_length, RamGadgets.shiftLift8_length]
    rw [List.getElem?_append_left (by omega),
      List.getElem?_append_right (by rw [hndlHop1FsPrologue_length]; omega),
      hndlHop1FsPrologue_length, Nat.add_sub_cancel, shiftLift8, List.getElem?_map]
    congr 1
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt hk]
  have hSliceH_ep : ∀ j < 12, pH[(pH₁.length - 1 + 112) + j]? =
      (corrEpilogueCode (r := numRegs) qStart corrBase (pH₁.length - 1 + 112)
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]? := by
    intro j hj
    change (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
      shiftLift8 (r := numRegs) 112 pH₁.dropLast ++
      corrEpilogueCode (r := numRegs) qStart corrBase (112 + (pH₁.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[(pH₁.length - 1 + 112) + j]? = _
    have hL1 : (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
        shiftLift8 (r := numRegs) 112 pH₁.dropLast).length = pH₁.length - 1 + 112 := by
      simp [hndlHop1FsPrologue_length, RamGadgets.shiftLift8_length]; omega
    rw [List.getElem?_append_right (by omega), hL1, Nat.add_sub_cancel_left,
      Nat.add_comm 112 (pH₁.length - 1)]
  have hSliceRev : ∀ j < 34, pH[78 + j]? = (revDhHandlerCode (r := numRegs) w 1769 13 78)[j]? := by
    intro j hj
    rw [hSliceH_pre (78 + j) (by omega)]
    unfold hndlHop1FsPrologue
    have hL : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
        .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 qStart, .jump 112,
        .const s4 884, .branch (.eq s3 s4) 78, .const s7 qStart, .jump 112] ++
        scanSmGuardCode w qStart corrBase 14 73 112 ++ corrHandlerCode :
          RAMProgram (numRegs + 8)).length = 78 := rfl
    rw [List.getElem?_append_right (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
  have hSliceCorr : ∀ j < 5, pH[73 + j]? = (corrHandlerCode (r := numRegs))[j]? := by
    intro j hj
    rw [hSliceH_pre (73 + j) (by omega)]
    unfold hndlHop1FsPrologue
    have hL : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
        .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 qStart, .jump 112,
        .const s4 884, .branch (.eq s3 s4) 78, .const s7 qStart, .jump 112] ++
        scanSmGuardCode w qStart corrBase 14 73 112 :
          RAMProgram (numRegs + 8)).length = 73 := rfl
    rw [List.getElem?_append_left (by simp [RamGadgets.corrHandlerCode_length]; omega),
      List.getElem?_append_right (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
  have hFuelDeltaAll : ∀ gq : (BhCliGA S ℓ).Domain,
      stepFuel w R₁.tStep R₁.tStepK ws.game gq +
        (if bhQueryKind gq = 0 then 5 * (nIO + 1) else nIO + 1) ≤
      stepFuel w R_h.tStep R_h.tStepK ws.game gq := fun gq =>
    stepFuel_add_k_le R₁.tStep (hop1KFuel0 S ℓ b qStart nIO) (hop1KFuel1 nIO)
      (5 * (nIO + 1)) (nIO + 1) (by omega) gq
  -- Phase 1 (`initP`)
  have hInitPhase : RAMPhaseHaltsStepAt W w R_h.initP R_h.tInit 0 H.w0.S_mem ansW memOK
        (fun _ snap₀ => InvL qTot counts snap₀) (RAMSnapshot.empty R_h.r) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.initP R_h.tInit ansW
        (RAMSnapshot.empty R_h.r) (BitCodec.encode ()) := by
    obtain ⟨cI₀, hLoadI₀, hRunI₀⟩ := hInitLt.1
    change ramLoad w (RAMSnapshot.empty numRegs) (BitCodec.encode ()) = some cI₀ at hLoadI₀
    have hqI0 : cI₀.queries = 0 := (ramLoad_eq_some_props hLoadI₀).2.2.2.2.1
    have hI_ans := ramRunHaltsAt_zeroRemQueries_congr (ans₁ := ansW_tight) (ans₂ := ansW)
      (qBufOK' := hop1OnlyBhQBufOK S ℓ nIO) R₁.tInit hqI0 hRunI₀
    have hWfI : wordsFor w (BitCodec.encode ()).length ≤ 1 := by
      change wordsFor w 0 ≤ 1; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]; omega
    have hInLtI : 1 + wordsFor w (BitCodec.encode ()).length ≤ corrBase := by
      dsimp only [compNatHB] at hCorrBaseGeHB; omega
    have hI_mem0 : ∀ a, corrBase ≤ a → cI₀.data.mem a = 0 := by
      intro a ha
      have hm := (ramLoad_eq_some_props hLoadI₀).2.2.2.2.2.2.1
      rw [hm]
      have hW0 : (packBits w (BitCodec.encode ())).length + 1 ≤ a := by
        rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]; omega
      exact (Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge _ _ _ _ hW0).trans rfl
    have hI_runM := ramRunHaltsAt_preserves_mem_ge hI_mem0 hI_ans.1
    have hLoadI_p : ramLoad w (proj8Lt corrBase (RAMSnapshot.empty (numRegs + 8))) (BitCodec.encode ()) = some cI₀ := by
      simpa [proj8Lt_empty] using hLoadI₀
    obtain ⟨cI_h, hLI_h, hRelI⟩ := ramLoad_of_proj8Lt (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())
      hInLtI hw0 hLoadI_p
    have hBS_I : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < corrBase) →
        (t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (corrBase ≤ ·)).card ≤ H.w0.S_mem ∧
        ∀ a ∈ t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (corrBase ≤ ·),
          a < ramTime c1_exec qTot nIO := by
      intro t₀ ht₀
      have hAll : ∀ a ∈ t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (corrBase ≤ ·),
          a < ramTime c1_exec qTot nIO := by
        intro a ha; simp [RAMSnapshot.empty] at ha; have := ht₀ a ha; omega
      exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx))
        (by rw [Finset.card_range, hSMemEq]), hAll⟩
    have hShiftI := ramRun_shiftLift8_lt (P := fun q a => ShortAnsAt W ansW q a) hw0 hSliceI
      (by change R₁.tInit + 0 ≤ R₁.tInit; omega) hNE (fun _ _ h => h) hBS_I
      le_rfl hRelI hI_runM hI_ans.2
    refine ⟨⟨cI_h, hLI_h, ?_⟩, fun c' hL' => ?_⟩
    · refine ramRunHaltsAt_mono_post_h (fun out snap hm ⟨snap₀, ⟨hp₀, hM0⟩, hT0, hEq⟩ => ?_) hShiftI.1
      refine ⟨le_rfl, fun _ => le_rfl, hm, ?_⟩
      rw [hEq, proj8Lt_unproj8Lt _ _ _ (fun a ha => (Finset.mem_filter.mp ha).2) snap₀ hM0 hT0]
      exact hp₀
    · cases Option.some.inj (hLI_h.symm.trans hL')
      exact hShiftI.2.1
  -- Phase 3 (`finishP`)
  have hFinPhase : ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (bOut : Bool),
      InvL m rem snap →
      RAMPhaseHaltsStepAt W w R_h.finishP R_h.tFin 0 H.w0.S_mem ansW memOK
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
        snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.finishP R_h.tFin ansW
        snap (BitCodec.encode bOut) := by
    intro m rem snap bOut ⟨hqLe, hrem, hTch, s, hI, hR⟩
    obtain ⟨hFH, _⟩ := hFinLt m rem (proj8Lt corrBase snap) s bOut hqLe hrem
      (proj8Lt_touched_lt corrBase snap) hI hR
    obtain ⟨cF₀, hLoadF₀, hRunF₀⟩ := hFH
    have hqF0 : cF₀.queries = 0 := (ramLoad_eq_some_props hLoadF₀).2.2.2.2.1
    have hF_ans := ramRunHaltsAt_zeroRemQueries_congr (ans₁ := ansW_tight) (ans₂ := ansW)
      (qBufOK' := hop1OnlyBhQBufOK S ℓ nIO) R₁.tFin hqF0 hRunF₀
    have hInLtF : 1 + wordsFor w (BitCodec.encode bOut).length ≤ corrBase := by
      have : wordsFor w (BitCodec.encode bOut).length ≤ 1 := by
        have hlen1 : (BitCodec.encode bOut).length = 1 := by cases bOut <;> rfl
        rw [hlen1]; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
        rw [show 1 + w - 1 = w by omega, Nat.div_self hw0]
      dsimp only [compNatHB] at hCorrBaseGeHB; omega
    obtain ⟨cF_h, hLF_h, hRelF⟩ := ramLoad_of_proj8Lt snap (BitCodec.encode bOut) hInLtF hw0 hLoadF₀
    have hBS_F : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < corrBase) →
        (t₀ ∪ snap.touched.filter (corrBase ≤ ·)).card ≤ H.w0.S_mem ∧
        ∀ a ∈ t₀ ∪ snap.touched.filter (corrBase ≤ ·), a < ramTime c1_exec qTot nIO := by
      intro t₀ ht₀
      have hAll : ∀ a ∈ t₀ ∪ snap.touched.filter (corrBase ≤ ·), a < ramTime c1_exec qTot nIO := by
        intro a ha
        rw [Finset.mem_union] at ha; rcases ha with ha | ha
        · have := ht₀ a ha; omega
        · exact hTch a (Finset.mem_filter.mp ha).1
      exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx))
        (by rw [Finset.card_range, hSMemEq]), hAll⟩
    have hShiftF := ramRun_shiftLift8_lt (P := fun q a => ShortAnsAt W ansW q a) hw0 hSliceF
      (by change R₁.tFin + 0 ≤ R₁.tFin; omega) hNE (fun _ _ h => h) hBS_F
      le_rfl hRelF hF_ans.1 hF_ans.2
    refine ⟨⟨cF_h, hLF_h, ?_⟩, fun c' hL' => ?_⟩
    · exact ramRunHaltsAt_mono_post_h (fun _ _ _ h => h.choose_spec.1) hShiftF.1
    · cases Option.some.inj (hLF_h.symm.trans hL')
      exact hShiftF.2.1
  -- Phase 2 (`handleP`)
  have hHandlePhase : ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (gq : (BhCliGA S ℓ).Domain),
      InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n_h →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tH := stepFuel w R_h.tStep R_h.tStepK ws.game gq
      RAMPhaseHaltsStepAt W w R_h.handleP tH 1 H.w0.S_mem ansW memOK
        (fun out snap' =>
          out.length ≤ nAns ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          InvL m rem' snap')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
        R_h.handleP tH ansW snap (BitCodec.encode gq) := by
    intro m rem snap gq ⟨hqLe, hrem, hTch, s, hI, hR⟩ hpos hlen rem' tH
    change RAMPhaseHaltsStepAt W w pH tH 1 H.w0.S_mem ansW memOK
        (fun out snap' =>
          out.length ≤ nAns ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          InvL m rem' snap')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
        pH tH ansW snap (BitCodec.encode gq)
    have hBaseH := hHandleLt m rem (proj8Lt corrBase snap) s gq (Nat.lt_of_succ_le hqLe) hpos hrem
      (proj8Lt_touched_lt corrBase snap) hI hR hlen
    obtain ⟨⟨(c₁₀ : RAMCfg numRegs), hLoad10, hRun10⟩, hCan10, hHaltLast10⟩ := hBaseH
    have hnLeIO : n_h ≤ nIO := by dsimp [nIO]; unfold sessionIOBound sessionGameAnsBound; omega
    have hInLtH : 1 + wordsFor w (BitCodec.encode gq).length ≤ corrBase := by
      have := Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w
        (BitCodec.encode gq).length
      dsimp only [compNatHB] at hCorrBaseGeHB; omega
    have hInLtH_pack : (packBits w (BitCodec.encode gq)).length + 1 ≤ corrBase := by
      rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]; omega
    obtain ⟨c_h0, hLH0, hRel0⟩ := ramLoad_of_proj8Lt snap (BitCodec.encode gq) hInLtH hw0 hLoad10
    obtain ⟨hFitLen, _, hc0pc, hc0t, hc0q, hc0regs, hc0mem, hTch0⟩ := ramLoad_eq_some_props hLH0
    have hInTch0 : Finset.range (wordsFor w (BitCodec.encode gq).length + 1) ⊆ c_h0.touched := by
      rw [hTch0, Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]
      exact Finset.subset_union_right
    have hMem0_c : c_h0.data.mem 0 = (BitCodec.encode gq).length := by
      rw [hc0mem]; simp [writeWords]
    have hMemW_c : ∀ j < wordsFor w (BitCodec.encode gq).length,
        c_h0.data.mem (1 + j) = (packBits w (BitCodec.encode gq)).getD j 0 := by
      intro j hj
      rw [hc0mem]
      have hj' : j < (packBits w (BitCodec.encode gq)).length := by
        rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]; exact hj
      simp [writeWords, Nat.add_comm 1 j, hj']
    have hMemOK0 : memOK c_h0.touched := by
      intro a ha
      rw [hTch0, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact hTch a ha
      · rw [Finset.mem_range] at ha; omega
    have hTch0Sub : c_h0.touched ⊆ Finset.range (ramTime c1_exec qTot nIO) :=
      fun a ha => Finset.mem_range.mpr (hMemOK0 a ha)
    have hFuelDelta := hFuelDeltaAll gq
    have hDispTime : c_h0.time + hndlHop1FsPrologueSteps gq ≤ tH := by
      have hFuelD : stepFuel w R₁.tStep R₁.tStepK ws.game gq +
          (if bhQueryKind gq = 0 then 5 * (nIO + 1) else nIO + 1) ≤ tH := hFuelDelta
      cases gq with
      | inl gInl =>
          dsimp only [hndlHop1FsPrologueSteps]
          have h1 : nIO + 1 ≤ (if bhQueryKind (.inl gInl : (BhCliGA S ℓ).Domain) = 0 then 5 * (nIO + 1) else nIO + 1) := by
            split_ifs <;> omega
          omega
      | inr gInr =>
          dsimp only [hndlHop1FsPrologueSteps]
          have hk0 : bhQueryKind (.inr gInr : (BhCliGA S ℓ).Domain) = 0 := rfl
          rw [hk0] at hFuelD; simp only [↓reduceIte] at hFuelD
          have h5 : 5 * (nIO + 1) ≤ tH := le_trans (Nat.le_add_left _ _) hFuelD
          have hLenLe : (BitCodec.encode (Sum.inr gInr : (BhCliGA S ℓ).Domain)).length ≤ nIO :=
            le_trans hlen hnLeIO
          have hSub : c_h0.time + (4 * (BitCodec.encode (Sum.inr gInr : (BhCliGA S ℓ).Domain)).length + 4506) ≤
              5 * (nIO + 1) :=
            nat_fsProl_sub_le _ _ _ hc0t hLenLe hnIO_ge_28
          exact le_trans hSub h5
    obtain ⟨stepsP, cP, hStepsP, eProl, hMemP, hTchPSub, hTchPLt, hEmbP, hTimeP, hQP, hDispP⟩ :=
      hndlHop1FsPrologue_dispatch hMemMono pH hSliceH_pre hwWin.1 hwWin.2 hqSub2 hFitCorrEnd
        gq hFitLen c_h0 hc0pc (Finset.range (ramTime c1_exec qTot nIO)) hBaseCard hBaseMem
        hTch0Sub hCorrTch hInTch0 hMem0_c hMemW_c hDispTime
    generalize htH_v : tH = tH_v at hFuelDelta hDispTime eProl ⊢
    by_cases hRev : gq = .inl (.inl .revealDhSecrets)
    · subst hRev
      have hk0 : bhQueryKind (.inl (.inl .revealDhSecrets) : (BhCliGA S ℓ).Domain) = 0 := rfl
      let mMax : ℕ := max 1 (wordsFor w (13 + ansW (.inr (.inl (.inl .revealDhSecrets)))))
      have hAnsQ0Le : ansW (.inr (.inl (.inl .revealDhSecrets))) ≤ nAns :=
        hndlBhAnsBudget_le_sessionGameAnsBound S ℓ qep b qStart n (.inl (.inl .revealDhSecrets))
      have hnAnsLeIO : nAns ≤ nIO := by dsimp [nAns, nIO]; unfold sessionIOBound; omega
      have hmMaxLe : mMax ≤ nIO / 64 + 3 := by
        dsimp only [mMax]
        have hwf : wordsFor w (13 + ansW (.inr (.inl (.inl .revealDhSecrets)))) ≤ (13 + nIO) / 64 + 2 := by
          unfold wordsFor; split_ifs
          · omega
          · have : (13 + ansW (.inr (.inl (.inl .revealDhSecrets))) + w - 1) / w ≤ (13 + nIO) / w + 1 := by
              rw [show 13 + ansW (.inr (.inl (.inl .revealDhSecrets))) + w - 1 =
                  (13 + ansW (.inr (.inl (.inl .revealDhSecrets))) - 1) + 1 * w by omega,
                Nat.add_mul_div_right _ _ hw0]
              exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
            have : (13 + nIO) / w ≤ (13 + nIO) / 64 := Nat.div_le_div_left hwWin.1 (by decide)
            omega
        omega
      have hmMaxLtHB : mMax ≤ compNatHB nIO := by dsimp [compNatHB]; omega
      have hRangeSub : Finset.range mMax ⊆ Finset.range (ramTime c1_exec qTot nIO) :=
        Finset.range_mono (by omega)
      have hQ0Enc : BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) = encOutRevDhBhBits := rfl
      have hPairEnc : ∀ ans : KeyIndResponse,
          (BitCodec.encode (⟨.inr (.inl (.inl .revealDhSecrets)), ans⟩ : Σ q' : W.Domain, W.Range q')).drop 13 =
            BitCodec.encode ans ∧
          13 ≤ (BitCodec.encode (⟨.inr (.inl (.inl .revealDhSecrets)), ans⟩ : Σ q' : W.Domain, W.Range q')).length := fun ans => by
        have hE : BitCodec.encode (⟨.inr (.inl (.inl .revealDhSecrets)), ans⟩ : Σ q' : W.Domain, W.Range q') =
            BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) ++ BitCodec.encode ans := rfl
        rw [hE, hQ0Enc]
        refine ⟨by rw [List.drop_append_of_le_length (by rw [encOutRevDhBhBits_len]),
          List.drop_eq_nil_of_le (by rw [encOutRevDhBhBits_len]), List.nil_append],
          by simp [encOutRevDhBhBits_len]⟩
      have hQ0Dec : BitCodec.decode (α := W.Domain)
          (BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) : W.Domain)) =
          some (.inr (.inl (.inl .revealDhSecrets)), []) := by
        simpa using hLawW (.inr (.inl (.inl .revealDhSecrets))) []
      have hQBuf0 : hop1KindMatchQBufOK S ℓ nIO
          (bhQueryKind (.inl (.inl .revealDhSecrets) : (BhCliGA S ℓ).Domain)) 13
          (BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) : W.Domain)) := by
        refine ⟨.inl (.inl .revealDhSecrets), rfl, ?_, ?_, rfl⟩
        · change encInRevDhBits.length ≤ nIO; rw [encInRevDhBits_len]; omega
        · change (13 : ℕ) = encInRevDhBits.length + 1; rw [encInRevDhBits_len]
      have hRevTime : cP.time + 22 * mMax + 20 ≤ tH_v := by
        dsimp only [hndlHop1FsPrologueSteps] at hStepsP; rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta; omega
      have hRevFuel : 20 * mMax + 15 ≤ tH_v - stepsP := by
        dsimp only [hndlHop1FsPrologueSteps] at hStepsP; rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta; omega
      have hExec := revDhHandlerCode_exec (W := MPrimGA ℓ X25519Pt + BhGA S ℓ) (w := w) (qConst := 1769) (qLen := 13)
        (basePC := 78) (T := tH_v) (Q := 1) (S := H.w0.S_mem) (fuel := tH_v - stepsP)
        (memOK := memOK) hMemMono
        (ansW := ansW) (qBufOK := hop1KindMatchQBufOK S ℓ nIO
          (bhQueryKind (.inl (.inl .revealDhSecrets) : (BhCliGA S ℓ).Domain)))
        (post := fun out snap' => out.length ≤ nAns ∧
          BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhCliGA S ℓ).Domain) ++ out =
            BitCodec.encode (⟨.inl (.inl .revealDhSecrets),
              ws.game.decR (.inl (.inl .revealDhSecrets)) out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          InvL m rem' snap')
        pH hSliceRev (by decide) (by have := hwWin.1; omega)
        (.inr (.inl (.inl .revealDhSecrets)))
        (by rw [hQ0Enc]; exact encOutRevDhBhBits_len) (by rw [hQ0Enc]; exact encOutRevDhBhBits_nat)
        hQ0Dec hQBuf0 hPairEnc cP hDispP mMax le_rfl (Finset.range (ramTime c1_exec qTot nIO))
        hBaseCard hBaseMem hRangeSub hTchPSub
        (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by have := hwWin.2; omega) hPow64)
        (lt_of_le_of_lt (by omega) hW_lt) (lt_of_le_of_lt (by omega) hW_lt)
        (by omega) hRevTime hRevFuel (fun (ans : KeyIndResponse) c' hSh hMemHi hRegsC hTchC _ => by
          have hLenOut : (BitCodec.encode ans).length ≤ nAns := by
            have hE : (BitCodec.encode (⟨.inr (.inl (.inl .revealDhSecrets)), ans⟩ : Σ q' : W.Domain, W.Range q')).length =
                13 + (BitCodec.encode ans).length := by
              change (BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) ++ BitCodec.encode ans).length = _
              rw [List.length_append, hQ0Enc, encOutRevDhBhBits_len]
            omega
          have hDecAns : ws.game.decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode ans) = ans := by
            change _root_.MainSecurity.decodeOrDefault _ (BitCodec.encode ans) = ans
            unfold _root_.MainSecurity.decodeOrDefault
            have hL := lawful_keyIndResponse ans []
            simp only [List.append_nil] at hL; rw [hL]
          have hEncEq : BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhCliGA S ℓ).Domain) ++
              BitCodec.encode ans =
              BitCodec.encode (⟨.inl (.inl .revealDhSecrets),
                ws.game.decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode ans)⟩ :
                  Σ q', (BhCliGA S ℓ).Range q') := by rw [hDecAns]; rfl
          have hRegsEq : (proj8Lt corrBase ⟨c'.data, c'.touched⟩).data.regs =
              (proj8Lt corrBase snap).data.regs := by
            funext j; exact (hRegsC j).trans ((hEmbP j).trans (congrFun hc0regs (emb8 j)))
          have hMemHiSnap : ∀ a ≥ compNatHB nIO,
              (proj8Lt corrBase ⟨c'.data, c'.touched⟩).data.mem a =
              (proj8Lt corrBase snap).data.mem a := by
            intro a ha
            dsimp only [proj8Lt, proj8LtData]
            split_ifs with hlt
            · have h1 := hMemHi a (le_trans hmMaxLtHB ha)
              have h2 : cP.data.mem a = c_h0.data.mem a := congrFun hMemP a
              have h3 : c_h0.data.mem a = snap.data.mem a := by
                rw [hc0mem]
                apply Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge
                rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]
                have hw12 : wordsFor w (BitCodec.encode (.inl (.inl .revealDhSecrets) :
                    (BhCliGA S ℓ).Domain)).length ≤ 1 := by
                  change wordsFor w encInRevDhBits.length ≤ 1
                  rw [encInRevDhBits_len]; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
                  have hw64 := hwWin.1
                  rw [show 12 + w - 1 = 11 + 1 * w by omega, Nat.add_mul_div_right _ _ hw0,
                    Nat.div_eq_of_lt (by omega)]
                dsimp [compNatHB] at ha; omega
              exact h1.trans (h2.trans h3)
            · rfl
          obtain ⟨hI', hR'⟩ := hndlHop1Base_invN_preserved_of_lowMem S ℓ qep b qStart qs w n_h hwWin hS hℓ
            hW (.inl (.inl .revealDhSecrets)) hrem hpos hI hR hRegsEq hMemHiSnap
          exact ⟨hLenOut, hEncEq, Nat.le_of_succ_le hqLe, hRemUpd rem _ hrem,
            fun a ha => Finset.mem_range.mp (hTchC ha), s, hI', hR'⟩)
      have hfEq : stepsP + (tH_v - stepsP) = tH_v := Nat.add_sub_cancel' (by omega)
      exact ⟨mk_ramPhaseHaltsStepAt_of_pureExec hLH0 eProl (by omega) hExec.1 hfEq,
        mk_ramPhaseCanonQueriesWhere_of_pureExec hLH0 eProl hExec.2.1 hfEq⟩
    · by_cases hRef : ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ i < qStart ∧ c_h0.data.mem (corrBase + i) ≠ 0
      · rcases hRef with ⟨i, sqL, rfl, hiLt, hNZ⟩
        have hk0 : bhQueryKind (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA S ℓ).Domain) = 0 := rfl
        have hpc73 : cP.pc = 73 := by simpa [hiLt, hNZ] using hDispP
        have h0TchP : 0 ∈ cP.touched := (hTchPLt 0 (by dsimp [compNatHB] at hCorrBaseGeHB; omega)).2
          (hInTch0 (Finset.mem_range.mpr (Nat.succ_pos _)))
        have hCorrTime : cP.time + 6 ≤ tH_v := by
          dsimp only [hndlHop1FsPrologueSteps] at hStepsP; rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta; omega
        have hCorrFuel : 5 ≤ tH_v - stepsP := by
          dsimp only [hndlHop1FsPrologueSteps] at hStepsP; rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta; omega
        have hExec := corrHandlerCode_exec (W := W) (w := w) (basePC := 73) (T := tH_v) (Q := 1)
          (S := H.w0.S_mem) (fuel := tH_v - stepsP) (memOK := memOK) (ansW := ansW)
          (qBufOK := hop1KindMatchQBufOK S ℓ nIO
            (bhQueryKind (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA S ℓ).Domain)))
          (post := fun out snap' => out.length ≤ nAns ∧
            BitCodec.encode (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA S ℓ).Domain) ++ out =
              BitCodec.encode (⟨.inr ⟨i, .inl sqL⟩,
                ws.game.decR (.inr ⟨i, .inl sqL⟩) out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
            InvL m rem' snap')
          pH hSliceCorr hw0 (lt_of_lt_of_le (by decide) hPow64) h0TchP hpc73 hCorrTime
          hCorrFuel (by omega)
          (le_trans (Finset.card_le_card hTchPSub) hBaseCard) (hMemMono _ _ hTchPSub hBaseMem)
          (fun c' hMemC hRegsC hTchC _ _ => by
            have hLenOut : ([false] : List Bool).length ≤ nAns := by
              dsimp [nAns]; unfold sessionGameAnsBound sessionAnsSlack; omega
            have hEncEq := (sm_nonCorr_decR_false (S := S) (ℓ := ℓ) i sqL).2
            have hRegsEq : (proj8Lt corrBase ⟨c'.data, c'.touched⟩).data.regs =
                (proj8Lt corrBase snap).data.regs := by
              funext j; exact (hRegsC j).trans ((hEmbP j).trans (congrFun hc0regs (emb8 j)))
            have hMemHiSnap : ∀ a ≥ compNatHB nIO,
                (proj8Lt corrBase ⟨c'.data, c'.touched⟩).data.mem a =
                (proj8Lt corrBase snap).data.mem a := by
              intro a ha
              dsimp only [proj8Lt, proj8LtData]
              split_ifs with hlt
              · have ha0 : a ≠ 0 := by dsimp [compNatHB] at ha; omega
                have h1 : c'.data.mem a = cP.data.mem a := by rw [hMemC, Function.update_of_ne ha0]
                have h2 : cP.data.mem a = c_h0.data.mem a := congrFun hMemP a
                have h3 : c_h0.data.mem a = snap.data.mem a := by
                  rw [hc0mem]
                  apply Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge
                  rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]
                  have := Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w
                    (BitCodec.encode (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA S ℓ).Domain)).length
                  dsimp [compNatHB] at ha; omega
                exact h1.trans (h2.trans h3)
              · rfl
            obtain ⟨hI', hR'⟩ := hndlHop1Base_invN_preserved_of_lowMem S ℓ qep b qStart qs w n_h hwWin hS hℓ
              hW (.inr ⟨i, .inl sqL⟩) hrem hpos hI hR hRegsEq hMemHiSnap
            exact ⟨hLenOut, hEncEq, Nat.le_of_succ_le hqLe, hRemUpd rem _ hrem,
              hTchC ▸ hMemMono _ _ hTchPSub hBaseMem, s, hI', hR'⟩)
        have hfEq : stepsP + (tH_v - stepsP) = tH_v := Nat.add_sub_cancel' (by omega)
        exact ⟨mk_ramPhaseHaltsStepAt_of_pureExec hLH0 eProl (by omega) hExec.1 hfEq,
          mk_ramPhaseCanonQueriesWhere_of_pureExec hLH0 eProl hExec.2.1 hfEq⟩
      · -- Fallthrough (`pc = 112`): run `shiftLift8 112 R₁.handleP.dropLast ++ corrEpilogueCode`
        have hFallP : cP.pc = 112 ∧
            (cP.data.regs s7 < qStart → ∃ i P, gq = .inr ⟨i, .inr P⟩ ∧ i < qStart ∧ cP.data.regs s7 = i) := by
          rcases gq with (kq | cq) | ⟨i, sq⟩
          · cases kq with
            | revealDhSecrets => exact absurd rfl hRev
            | _ => exact ⟨hDispP.1, fun hlt => absurd hDispP.2 (by omega)⟩
          · exact ⟨hDispP.1, fun hlt => absurd hDispP.2 (by omega)⟩
          · rcases sq with sqL | P
            · have hNotRef : ¬ (i < qStart ∧ c_h0.data.mem (corrBase + i) ≠ 0) :=
                fun ⟨h1, h2⟩ => hRef ⟨i, sqL, rfl, h1, h2⟩
              simp only [hNotRef, ↓reduceIte] at hDispP
              exact ⟨hDispP.1, fun hlt => absurd hDispP.2 (by omega)⟩
            · refine ⟨hDispP.1, fun hlt => ?_⟩
              by_cases hi : i < qStart
              · exact ⟨i, P, rfl, hi, hDispP.2.1 hi⟩
              · exact absurd (hDispP.2.2 (Nat.le_of_not_lt hi)) (by omega)
        let tH₁ := stepFuel w R₁.tStep R₁.tStepK ws.game gq
        have hStepM := phaseOKG_mono w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A pH₁
          (hFsLe gq hlen) (proj8Lt corrBase snap) (ws.game.encQ gq) P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
          (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq (H.w0.InvN m rem'))
          (hStepOK_canon m rem gq (proj8Lt corrBase snap) s (Nat.lt_of_succ_le hqLe) hpos hrem hlen hI hR)
        have hNoBadPhase := pSat_handle_noBad_evalRAMPhase S ℓ b qStart w hw0
          (pSat_σ_eq S ℓ b qStart w hw0) (heq_of_eq (pSat_handle_eq_lift_h S ℓ b qStart w hw0))
          hStepM qcSpec.honest_to_A hRev
        have hNoBadRun := isQueryBoundP_zero_ramRunWithin_of_evalRAMPhase hLoad10 hNoBadPhase
        have hq10 : c₁₀.queries = 0 := (ramLoad_eq_some_props hLoad10).2.2.2.2.1
        have hAnsEq : ∀ q : W.Domain, ¬ (isBadInnerHop1Q q = true) → ansW_tight q = ansW q := by
          intro q hnb
          rcases q with mp | bq
          · rfl
          · have hne : bq ≠ .inl (.inl .revealDhSecrets) := fun h => hnb (by subst h; rfl)
            dsimp only [ansW_tight, ansW, ansBudgetSum]
            exact (hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart hne).symm
        have hCanQ : ∀ rawLen bs, hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq) rawLen bs →
            ∃ q : W.Domain, bs = BitCodec.encode q := by
          rintro rawLen bs ⟨bq, _, _, _, rfl⟩; exact ⟨.inr bq, rfl⟩
        obtain ⟨hRun10_h, hCan10_h⟩ := ramRunHaltsAt_congr_ansBudget_oneQuery hLawW hAnsEq hCanQ
          tH₁ hq10 hRun10 (hCan10 c₁₀ hLoad10) hNoBadRun
        have hHaltLast10_h : ∀ out c_end,
            some (out, c_end) ∈ supportAnsAt (spec := W) ansW
              (ramRunWithin (spec := W) w RAMMacros.none pH₁ tH₁ tH₁ c₁₀) →
            c_end.pc = pH₁.length - 1 := by
          intro out c_end ho
          have hSub := ramRunWithin_supportAnsAt_subset_of_canon hLawW
            (ans₁ := ansW_tight) (ans₂ := ansW)
            (fun rawLen bs ⟨_, hNb⟩ q hDec => hAnsEq q (hNb q hDec))
            (fun rawLen bs ⟨hQ, _⟩ => hCanQ rawLen bs hQ)
            hCan10_h hRun10_h (some (out, c_end)) ho
          apply hHaltLast10
          unfold _root_.MainSecurity.ramRunPhase
          rw [hLoad10]; exact hSub
        have hMem10_0 : ∀ a, corrBase ≤ a → c₁₀.data.mem a = 0 := by
          intro a ha
          have hm := (ramLoad_eq_some_props hLoad10).2.2.2.2.2.2.1
          rw [hm]
          exact (Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge _ _ _ _ (by omega)).trans
            (by dsimp only [proj8Lt, proj8LtData]; simp [show ¬ a < corrBase by omega])
        have hRun10_m := ramRunHaltsAt_preserves_mem_ge hMem10_0 hRun10_h
        have hT1Le : tH₁ + stepsP + 11 ≤ tH_v := by
          dsimp only [tH₁]
          rcases gq with gInl | ⟨i, sq⟩
          · dsimp only [hndlHop1FsPrologueSteps] at hStepsP
            have h2 : nIO + 1 ≤ (if bhQueryKind (.inl gInl : (BhCliGA S ℓ).Domain) = 0 then 5 * (nIO + 1) else nIO + 1) := by
              split_ifs <;> omega
            omega
          · have hk0 : bhQueryKind (Sum.inr ⟨i, sq⟩ : (BhCliGA S ℓ).Domain) = 0 := rfl
            rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta
            dsimp only [hndlHop1FsPrologueSteps] at hStepsP; omega
        let hiTchP : Finset ℕ := cP.touched.filter (corrBase ≤ ·)
        have hHiTchP : ∀ a ∈ hiTchP, corrBase ≤ a ∧ a < corrBase + qStart := fun a ha =>
          ⟨(Finset.mem_filter.mp ha).2, hCorrAdd ▸ hMemMono _ _ hTchPSub hBaseMem a (Finset.mem_filter.mp ha).1⟩
        have hRel112 : CfgLiftLtRel corrBase 112 stepsP cP.data.regs cP.data.mem hiTchP cP c₁₀ := by
          refine ⟨by have h0 := hRel0.1; omega,
            fun j => (hEmbP j).trans (hRel0.2.1 j), fun _ _ => rfl,
            fun a ha => (congrFun hMemP a).trans (hRel0.2.2.2.1 a ha), fun _ _ => rfl,
            by rw [hTimeP, hRel0.2.2.2.2.2.1]; omega, hQP.trans hRel0.2.2.2.2.2.2.1, ?_⟩
          ext a; simp only [Finset.mem_union, hiTchP, Finset.mem_filter]
          by_cases hlt : a < corrBase
          · have hNotGe : ¬ corrBase ≤ a := by omega
            simp only [hNotGe, and_false, or_false]
            rw [hTchPLt a hlt, hRel0.2.2.2.2.2.2.2, Finset.mem_union, Finset.mem_filter]
            simp [hNotGe]
          · have hGe : corrBase ≤ a := Nat.le_of_not_lt hlt
            have hNotIn10 : a ∉ c₁₀.touched := by
              intro hmem
              have h10T := (ramLoad_eq_some_props hLoad10).2.2.2.2.2.2.2
              rw [h10T, Finset.mem_union] at hmem
              rcases hmem with hmem | hmem
              · exact absurd (proj8Lt_touched_lt corrBase snap a hmem) hlt
              · rw [Finset.mem_range] at hmem; omega
            simp [hGe, hNotIn10]
        have hNonEmpty : cP.data.regs s7 < qStart → ∀ out snap₀,
            ((out.length ≤ nAns ∧
              BitCodec.encode gq ++ out =
                BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
              ∃ s', H.w0.InvN m rem' snap₀ s' ∧ H.w0.Reach m s') ∧
              ∀ a, corrBase ≤ a → snap₀.data.mem a = 0) → 0 < out.length := by
          intro hlt out _ ⟨⟨_, hEnc, _⟩, _⟩
          obtain ⟨i, P, rfl, _, _⟩ := hFallP.2 hlt
          exact (out_head_eq_isSome_of_encEq i P out hEnc).1
        have hShiftH := ramRun_dropLast_epilogue_lt (P := fun q a => ShortAnsAt W ansW q a)
          (fuel' := tH_v - stepsP)
          hw0 (lt_of_lt_of_le (by decide) hPow64) hFitCorrEnd (by rw [hCorrAdd, hSMemEq])
          hLastH hSliceH_body hSliceH_ep hT1Le hNE (fun _ _ h => h) hHiTchP hNonEmpty
          (by omega) hRel112 hRun10_m hCan10_h hHaltLast10_h
        have hShiftC' := ramCanonQueriesWhere_mono_h
          (qBuf₂ := hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
          (fun _ _ h => h.1) hShiftH.2.1
        have hfEq : stepsP + (tH_v - stepsP) = tH_v := Nat.add_sub_cancel' (by omega)
        refine ⟨mk_ramPhaseHaltsStepAt_of_pureExec hLH0 eProl (by omega) ?_ hfEq,
          mk_ramPhaseCanonQueriesWhere_of_pureExec hLH0 eProl hShiftC' hfEq⟩
        rw [hCorrAdd] at hShiftH
        exact ramRunHaltsAt_mono_post_h
          (fun out snap' hm ⟨snap₀, ⟨⟨hOutL, hEnc, s', hI', hR'⟩, hM0⟩, hT0, hEq⟩ => by
            refine ⟨hOutL, hEnc, Nat.le_of_succ_le hqLe, hRemUpd rem gq hrem, hm, s', ?_, hR'⟩
            rw [hEq]
            change H.w0.InvN m rem' (proj8Lt corrBase (corrEpilogueSnap corrBase qStart (cP.data.regs s7)
              cP.data.regs cP.data.mem hiTchP out snap₀)) s'
            have hP8 : proj8Lt corrBase (corrEpilogueSnap corrBase qStart (cP.data.regs s7)
                cP.data.regs cP.data.mem hiTchP out snap₀) = snap₀ :=
              proj8Lt_corrEpilogueSnap (r := numRegs) (B := corrBase) (qStart := qStart)
                (s7Val := cP.data.regs s7) cP.data.regs cP.data.mem hiTchP
                (fun a ha => (hHiTchP a ha).1) out snap₀ hM0 hT0
            rw [hP8]
            exact hI')
          hShiftH.1
  exact ⟨hInitPhase, hHandlePhase, hFinPhase⟩

set_option maxHeartbeats 800000 in
/-- Phase-OK coupling obligations (`init`, `handle`, `finish`) for the underlying base transducer,
stated directly in terms of `compilePhase` / `phaseFuel` to avoid unfolding `cliHop1Transducer`. -/
private theorem hndlHop1Base_phaseOKs (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n_h
    let counts := bhKindCounts b qStart qDR
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let sc := adapterSampCodeR S ℓ w hw0
    let EC := Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC
      (O := _root_.ReductionDsl.atomicPureOps ℓ X25519Pt) sc qcSpec.qc
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let ws := adapterWire S ℓ
    let pI₁ := Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC H.w0.rc.init P_sat.init
    let tI₁ := Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 H.w0.rc.init P_sat.init
    let pH₁ := Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC H.w0.rc.step P_sat.handle
    let pF₁ := Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC H.w0.rc.fin P_sat.finish
    let tF₁ := Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 H.w0.rc.fin P_sat.finish
    PhaseOK w RAMMacros.none (aEnc ℓ X25519Pt)
      qcSpec.A pI₁ tI₁ (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) P_sat.init
      (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ H.w0.InvN qTot counts p.2 q.2) ∧
    (∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (BitCodec.encode gq).length ≤ n_h →
      H.w0.InvN (m + 1) rem snap s → H.w0.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt)
        qcSpec.A pH₁ (H.w0.fS gq) snap (ws.game.encQ gq) P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
        (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
          (H.w0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1))))) ∧
    (∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
      H.w0.InvN m rem snap s → H.w0.Reach m s →
      PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt)
        qcSpec.A pF₁ tF₁ snap (ws.cAOut.encode bOut) P_sat.finish
        (.cons s (.cons bOut .nil)) id
        (fun p o => ws.cOut.decodeOut p.1 = o)) := by
  intro n_h qDR qTot nAns counts hw0 qcSpec E sc EC P_sat H ws pI₁ tI₁ pH₁ pF₁ tF₁
  let nIO := sessionIOBound ℓ qep n_h
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let J := adapterCompileIfaceR S ℓ w hw0
  obtain ⟨_, _, _, hReqI, hReqS, hReqF, _, _, _, hXbI, hXbILe, hXbS, hXbF, hXbFLe,
      hFitsI, hFitsS, hFitsF, _, hDsI, hDsS, hDsF, _, _, _⟩ := H.ok
  have hW_lt : (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
  have hqSub2 : qStart ≤ 2 ^ (w - 2) := by
    have hqLe : qStart ≤ ramTime c1_exec qTot nIO := by
      unfold ramTime ramTimeK ramQueryIOK ramTime0
      have : qStart ≤ qTot + 1 := by dsimp [qTot]; omega
      have : (qTot + 1) * 1 ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
      omega
    have hPowEq : 4 * 2 ^ (w - 2) = 2 ^ w := by
      have hw2 : 2 ≤ w := le_trans (by decide) hwWin.1
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.add_sub_of_le hw2]
    have hMul : 16 * ramTime c1_exec qTot nIO + nIO + 1 ≤
        (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hq192 : qStart < 2 ^ 192 := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hwWin.2
    have : 2 ^ (w - 2) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by have := hwWin.1; omega)
    omega
  obtain ⟨hOps, _, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  have hU := cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0
  have hwB : 23 * w + 30 ≤ 128 * 35 :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 23 hwWin.2) 30) (by norm_num)
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35'
    (O := _root_.ReductionDsl.atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hGen := gen_of_concreteOn_ops E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0) P_sat
    hExtOn hSampOK qcSpec.qc_ok hOps hU (le_refl 35) hwB
  have genStep := concreteCompileComp_okAtOn_on E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0)
    hExtOn hSampOK qcSpec.qc_ok (le_refl 35) hwB hXbS hOps.2.1 hU.handle
  refine ⟨?_, ?_, ?_⟩
  · exact phaseOK_of_genOKC (hGen.init hXbI) H.w0.rc.init (le_trans (Nat.le_add_left _ _) hReqI.1)
      _ _ _ hXbILe _ _ hDsI hFitsI
  · intro m rem gq snap s hm hpos hrem hgq hI hR
    obtain ⟨hfle, hds⟩ := hDsS m rem gq snap s hm hpos hrem hgq hI hR
    exact phaseOKG_mono w RAMMacros.none (aEnc ℓ X25519Pt)
      qcSpec.A _ hfle _ _ _ _ _ _
      (phaseOKG_of_genOKCF genStep H.w0.rc.step (le_trans (Nat.le_add_left _ _) hReqS.1)
        snap (ws.game.encQ gq) _ _ le_rfl id _ hds (hFitsS m rem gq snap s hm hpos hrem hgq hI hR))
  · intro m rem snap s bOut hm hrem hI hR
    exact phaseOKG_of_genOKC (hGen.finish hXbF) H.w0.rc.fin (le_trans (Nat.le_add_left _ _) hReqF.1)
      _ _ _ (hXbFLe m rem snap s bOut hm hrem hI hR) _ _ (hDsF m rem snap s bOut hm hrem hI hR)
      (hFitsF m rem snap s bOut hm hrem hI hR)

/-- Coupling invariant between `hndlHop1Transducer` snapshots (`numRegs + 8`) and
`(P_sat.σ, corr : ℕ → Bool)`: tracks the inner state invariant on `< corrBase`, the corruption
flag array `[corrBase, corrBase + qStart)` in lockstep with `corr`, and `corr k = false` for
all `k ≥ qStart`. -/
private def hndlHop1InvC (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot (numRegs + 8))
    (st : (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).σ.denote × (ℕ → Bool)) : Prop :=
  let n_h := hndlCliWireBound S b qStart n
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let counts := bhKindCounts b qStart qDR
  let nIO := sessionIOBound ℓ qep n_h
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n_h
  let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧
    (∀ a ∈ snap.touched, a < ramTime c1_exec qTot nIO) ∧
    H.w0.InvN m rem (proj8Lt corrBase snap) st.1 ∧ H.w0.Reach m st.1 ∧
    (∀ k < qStart, (snap.data.mem (corrBase + k) ≠ 0) ↔ st.2 k = true) ∧
    (∀ k, qStart ≤ k → st.2 k = false)

/-- Auxiliary implementation sending `.revealDhSecrets` to `noneResp` and all other queries to
`restrictHonest (hndlHop1HonestW ...)`, so `AnswersIn (castImpl ∘ₛ eW.impl) qcSpec.A` holds. -/
private def hndlHop1CastImpl (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ)
        (hndlHop1HonestW w S ℓ b qStart))) := fun q =>
  match q with
  | .inl u => query (spec := unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (hndlHop1HonestW w S ℓ b qStart)) (.inl u)
  | .inr (.inr (.inl (.inl .revealDhSecrets))) => pure KeyIndResponse.noneResp
  | .inr q' => Subtype.val <$> query (spec := unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (hndlHop1HonestW w S ℓ b qStart)) (.inr q')

private theorem hndlHop1CastImpl_props (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let eW := adapterWireIsoR S ℓ w hw0
    let honestH := hndlHop1HonestW w S ℓ b qStart
    let castImpl := hndlHop1CastImpl w S ℓ b qStart
    (∀ q a, honestH q a → ShortAnsAt W ansW q a) ∧
    Computational.Proofs.WordRAM.Compile.Guard.AnswersIn (castImpl ∘ₛ eW.impl) qcSpec.A ∧
    (∀ q : W.Domain, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) →
      castImpl (.inr q) = restrictHonest honestH (.inr q)) ∧
    (∀ g x a, eW.toQ ⟨g, x⟩ ≠ (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) →
      honestH (eW.toQ ⟨g, x⟩) a → qcSpec.A g x (eW.ansBack ⟨g, x⟩ a)) := by
  intro W ansW hw0 qcSpec eW honestH castImpl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (mp | bq) a ha
    · exact (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) mp a).2 ha
    · exact (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) bq a).2 ha.1
  · intro g x y hy
    have h1 : (castImpl ∘ₛ eW.impl) (.inr ⟨g, x⟩) =
        eW.ansBack ⟨g, x⟩ <$> castImpl (.inr (eW.toQ ⟨g, x⟩)) := by
      simp only [QueryImpl.compose, eW.impl_inr, simulateQ_map, simulateQ_spec_q]
    rw [h1, support_map, Set.mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    apply qcSpec.honest_to_A g x a
    revert a ha
    rcases hq : eW.toQ ⟨g, x⟩ with mp | ((kq | cq) | sm)
    · intro a ha
      simp only [castImpl, hndlHop1CastImpl, support_map, Set.mem_image] at ha
      obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha; exact ha'
    · cases kq with
      | revealDhSecrets =>
          intro a ha
          simp only [castImpl, hndlHop1CastImpl, support_pure, Set.mem_singleton_iff] at ha
          subst ha
          exact bhDfltWF_short_and_wf w S ℓ (.inl (.inl .revealDhSecrets))
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
      | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
      | roQuery _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
          intro a ha
          simp only [castImpl, hndlHop1CastImpl, support_map, Set.mem_image] at ha
          obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha; exact ha'
    · intro a ha
      simp only [castImpl, hndlHop1CastImpl, support_map, Set.mem_image] at ha
      obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha; exact ha'
    · intro a ha
      simp only [castImpl, hndlHop1CastImpl, support_map, Set.mem_image] at ha
      obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha; exact ha'
  · intro q hNe
    rcases q with mp | ((kq | cq) | sm)
    · rfl
    · cases kq with
      | revealDhSecrets => exact absurd rfl hNe
      | _ => rfl
    · rfl
    · rfl
  · intro g x a hNe ha
    apply qcSpec.honest_to_A g x a
    revert a ha
    rcases hq : eW.toQ ⟨g, x⟩ with mp | bq
    · intro a ha; exact ha
    · intro a ha
      have hne' : bq ≠ .inl (.inl .revealDhSecrets) :=
        fun hb => hNe (hq.trans (congrArg Sum.inr hb))
      refine ⟨?_, ha.2⟩
      have hEq := hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart hne'
      simpa [ShortAnsAt, hEq] using ha.1

private theorem hndlHop1_handle_castImpl_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    let hw0 := hwPos hwWin
    let eW := adapterWireIsoR S ℓ w hw0
    let honestH := hndlHop1HonestW w S ℓ b qStart
    let castImpl := hndlHop1CastImpl w S ℓ b qStart
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    ∀ (st : P_sat.σ.denote × (ℕ → Bool)) (gq : (BhCliGA S ℓ).Domain),
      gq ≠ .inl (.inl .revealDhSecrets) →
      simulateQ (castImpl ∘ₛ eW.impl) (wireEval P_sat.handle
          (.cons st.1 (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) =
        simulateQ (restrictHonest honestH ∘ₛ eW.impl) (wireEval P_sat.handle
          (.cons st.1 (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  intro hw0 eW honestH castImpl P_sat st gq hRev
  obtain ⟨_, _, hCastInr, hHonA⟩ := hndlHop1CastImpl_props S ℓ b qStart w hwWin hℓ
  exact pSat_handle_castImpl_eq S ℓ b qStart w hw0 (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
    (honestH := honestH) (impl₁ := castImpl) (fun _ => rfl) hCastInr hHonA
    (pSat_σ_eq S ℓ b qStart w hw0)
    (heq_of_eq (pSat_handle_eq_lift_h S ℓ b qStart w hw0)) st.1 gq hRev

private theorem hndlHop1_handle_noBad_evalRAMPhase (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    ∀ {p : RAMProgram numRegs} {t : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
      {st : P_sat.σ.denote × (ℕ → Bool)} {gq : (BhCliGA S ℓ).Domain}
      {β : Type} {m : ((e2eBhAdapterCodecSat S ℓ X25519Pt w).R.prod P_sat.σ).denote → β}
      {Rel : List Bool × RAMSnapshot numRegs → β → Prop},
      PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A p t snap bs P_sat.handle
        (.cons st.1 (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) m Rel →
      gq ≠ .inl (.inl .revealDhSecrets) →
      (simulateQ (restrictHonest (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) (hop1HonestW w S ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none p t snap bs)).IsQueryBoundP
        (isBadSum (W := MPrimGA ℓ X25519Pt + BhGA S ℓ) (fun q => isBadInnerHop1Q q = true)) 0 := by
  intro hw0 qcSpec P_sat p t snap bs st gq β m Rel hOK hRev
  exact pSat_handle_noBad_evalRAMPhase S ℓ b qStart w hw0
    (pSat_σ_eq S ℓ b qStart w hw0) (heq_of_eq (pSat_handle_eq_lift_h S ℓ b qStart w hw0))
    hOK qcSpec.honest_to_A hRev

private theorem gsupp_reach_of_simEq {S_dsl : _root_.ReductionDsl.Sig} {ιW ιW' : Type}
    {W : OracleSpec ιW} {W' : OracleSpec ιW'}
    {J : Iface S_dsl (unifSpec + W)} {A : AnsPred J}
    {impl₁ impl₂ : QueryImpl (unifSpec + wireSpec J) (OracleComp (unifSpec + W'))}
    {α : Type} {P : α → Prop} {oa : OracleComp (unifSpec + wireSpec J) α}
    (hCA : Computational.Proofs.WordRAM.Compile.Guard.AnswersIn impl₁ A)
    (hEq : simulateQ impl₁ oa = simulateQ impl₂ oa)
    (hRS : ∀ v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp J A oa, P v) :
    ∀ v ∈ support (simulateQ impl₂ oa), P v := fun v hv => by
  rw [← hEq] at hv
  exact hRS v (Computational.Proofs.WordRAM.Compile.Compiled.gsupp_of_simulateQ impl₁ A hCA oa hv)

private theorem mem_support_map_eq_fst_of_pure {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {α β γ : Type} (impl : QueryImpl W₁ (OracleComp W₂)) (f : α → β × γ)
    (oa : OracleComp W₁ α) (b₀ : β) (c₀ : γ) (h : f <$> oa = pure (b₀, c₀))
    {z : α} (hz : z ∈ support (simulateQ impl oa)) : (f z).1 = b₀ := by
  have h1 : f z ∈ support (f <$> simulateQ impl oa) := by
    rw [support_map]; exact Set.mem_image_of_mem f hz
  rw [← simulateQ_map, h, simulateQ_pure, support_pure, Set.mem_singleton_iff] at h1
  exact (Prod.mk.inj h1).1

set_option maxHeartbeats 800000 in
private theorem hndlHop1Base_fsLe (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let hw0 := hwPos hwWin
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let nIO := sessionIOBound ℓ qep n_h
    ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n_h →
      H.w0.fS gq ≤ stepFuel w
        (Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 H.w0.rc.step P_sat.handle)
        [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO] (adapterWire S ℓ).game gq :=
  fun gq hlen =>
    (hndlHop1BaseResidual S ℓ qep b qStart qs w (hndlCliWireBound S b qStart n) hwWin hS hℓ hW).ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      gq hlen

/-- Phase 1 (`init`) coupling for `hndlHop1Transducer`. -/
private theorem hndlHop1_initCoup (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let hw0 := hwPos hwWin
    let eW := adapterWireIsoR S ℓ w hw0
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let ws := adapterWire S ℓ
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let honestH := hndlHop1HonestW w S ℓ b qStart
    let tI₁ := Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 H.w0.rc.init P_sat.init
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8)) (q : Unit × (P_sat.σ.denote × (ℕ → Bool))) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW qTot counts p.2 q.2)
      (OptionT.lift (simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none R_h.initP tI₁
          (RAMSnapshot.empty (numRegs + 8)) (ws.cIn.encode ()))))
      (OptionT.lift (simulateQ (restrictHonest honestH)
        ((fun p => (p.1, (p.2, fun (_ : ℕ) => false))) <$>
          simulateQ eW.impl (wireEval P_sat.init (.cons () .nil))))) := by
  intro n_h qDR qTot counts hw0 eW P_sat H R_h ws W honestH tI₁
  let nIO := sessionIOBound ℓ qep n_h
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n_h
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
  let ansW_tight := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let sc := adapterSampCodeR S ℓ w hw0
  let EC := Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC
    (O := _root_.ReductionDsl.atomicPureOps ℓ X25519Pt) sc qcSpec.qc
  let pI : RAMProgram (numRegs + 8) := R_h.initP
  let pI₁ : RAMProgram numRegs :=
    Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC H.w0.rc.init P_sat.init
  let castImpl := hndlHop1CastImpl w S ℓ b qStart
  obtain ⟨hHonSub, hCastAns, hCastInr, hHonA⟩ :=
    hndlHop1CastImpl_props S ℓ b qStart w hwWin hℓ
  obtain ⟨_, _, _, _, _, _, _, hReachI, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := H.ok
  obtain ⟨hInitOK, _, _⟩ := hndlHop1Base_phaseOKs S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hInitLt := hndlHop1Base_init_halts_canon_lt S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hCorrBaseGtHB := hndlHop1Base_corrBase_gt_HB S ℓ qep b qStart qs n_h
  have hCorrBaseGeHB : compNatHB nIO ≤ corrBase := by
    dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, nIO] at hCorrBaseGtHB ⊢; omega
  have hSMemEq : H.w0.S_mem = ramTime c1_exec qTot nIO :=
    hndlHop1Base_sMem_eq S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hNE : ShortAnsNonemptyAt W ansW :=
    Computational.Proofs.WordRAM.Link.BankedChainLinkers.shortAnsNonemptyAt_sum
      (shortAnsNonemptyAt_mprim_h ℓ)
      (shortAnsNonemptyAt_hndlBh S ℓ b qStart)
  have hSliceI : ∀ k, pI[k + 0]? = (pI₁[k]?).map (shiftLiftInstr8 0) := by
    intro k; change (liftRegs8 (r := numRegs) pI₁)[k + 0]? = _; simp [liftRegs8, shiftLift8]
  obtain ⟨cI₀, hLoadI₀, hRunI₀⟩ := hInitLt.1
  change ramLoad w (RAMSnapshot.empty numRegs) (BitCodec.encode ()) = some cI₀ at hLoadI₀
  have hqI0 : cI₀.queries = 0 := (ramLoad_eq_some_props hLoadI₀).2.2.2.2.1
  have hI_ans := ramRunHaltsAt_zeroRemQueries_congr (ans₁ := ansW_tight) (ans₂ := ansW)
    (qBufOK' := hop1OnlyBhQBufOK S ℓ nIO) tI₁ hqI0 hRunI₀
  have hWfI : wordsFor w (BitCodec.encode ()).length ≤ 1 := by
    change wordsFor w 0 ≤ 1; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]; omega
  have hInLtI : 1 + wordsFor w (BitCodec.encode ()).length ≤ corrBase := by
    dsimp only [compNatHB] at hCorrBaseGeHB; omega
  have hI_mem0 : ∀ a, corrBase ≤ a → cI₀.data.mem a = 0 := by
    intro a ha
    have hm := (ramLoad_eq_some_props hLoadI₀).2.2.2.2.2.2.1
    rw [hm]
    have hW0 : (packBits w (BitCodec.encode ())).length + 1 ≤ a := by
      rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]; omega
    exact (Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge _ _ _ _ hW0).trans rfl
  have hI_runM := ramRunHaltsAt_preserves_mem_ge hI_mem0 hI_ans.1
  change ramRunHaltsAt W w pI₁ tI₁ 0 H.w0.S_mem ansW _ _ tI₁ cI₀ at hI_runM
  have hLoadI_p : ramLoad w (proj8Lt corrBase (RAMSnapshot.empty (numRegs + 8))) (BitCodec.encode ()) = some cI₀ := by
    simpa [proj8Lt_empty] using hLoadI₀
  obtain ⟨cI_h, hLI_h, hRelI⟩ := ramLoad_of_proj8Lt (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())
    hInLtI hw0 hLoadI_p
  have hBS_I : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < corrBase) →
      (t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (corrBase ≤ ·)).card ≤ H.w0.S_mem ∧
      ∀ a ∈ t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (corrBase ≤ ·),
        a < ramTime c1_exec qTot nIO := by
    intro t₀ ht₀
    have hAll : ∀ a ∈ t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (corrBase ≤ ·),
        a < ramTime c1_exec qTot nIO := by
      intro a ha; simp [RAMSnapshot.empty] at ha; have := ht₀ a ha
      dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, qDR, nIO] at this ⊢; omega
    exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx))
      (by rw [Finset.card_range, hSMemEq]), hAll⟩
  have hShiftI_all := ramRun_shiftLift8_lt (P := honestH) hw0 hSliceI
    (by omega : tI₁ + 0 ≤ tI₁) hNE hHonSub hBS_I le_rfl hRelI hI_runM hI_ans.2
  have hShiftI := evalRAMPhase_of_ramRunWithin_lt_restrictHonest hHonSub hLI_h hLoadI_p
    (Nat.zero_le tI₁) (PureExec.refl (memOK := memOK) cI_h) hI_runM
    (fun _ => unproj8Lt corrBase (RAMSnapshot.empty (numRegs + 8)).data.regs
      (RAMSnapshot.empty (numRegs + 8)).data.mem
      ((RAMSnapshot.empty (numRegs + 8)).touched.filter (corrBase ≤ ·)))
    hShiftI_all.2.2
  have hInitCoup1 := phaseOK_coup w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A pI₁ tI₁
    (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) P_sat.init (.cons () .nil) id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ H.w0.InvN qTot counts p.2 q.2)
    hInitOK (castImpl ∘ₛ eW.impl) hCastAns
  rw [Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport eW w RAMMacros.none pI₁ tI₁
      (RAMSnapshot.empty numRegs) (ws.cIn.encode ())] at hInitCoup1
  have hInitR1Eq : simulateQ castImpl
        (evalRAMPhase (spec := W) w RAMMacros.none pI₁ tI₁
          (RAMSnapshot.empty numRegs) (ws.cIn.encode ())) =
      simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none pI₁ tI₁
          (RAMSnapshot.empty numRegs) (ws.cIn.encode ())) := by
    unfold evalRAMPhase _root_.MainSecurity.ramRunPhase
    have hInEnc : ws.cIn.encode () = BitCodec.encode () := rfl
    rw [hInEnc, hLoadI₀]; dsimp only
    have hRunEq := ramRunWithin_zeroRemQueries_impl_eq (impl₁ := castImpl)
      (impl₂ := restrictHonest honestH) (fun _ => rfl) tI₁ cI₀ hqI0 hI_ans.1
    change simulateQ castImpl (ramRunWithin w RAMMacros.none pI₁ tI₁ tI₁ cI₀) = _ at hRunEq
    rw [simulateQ_bind, simulateQ_bind, hRunEq]
    exact bind_congr fun o => by cases o <;> simp
  have hInitWDEq : simulateQ (castImpl ∘ₛ eW.impl) (wireEval P_sat.init (.cons () .nil)) =
      simulateQ (restrictHonest honestH ∘ₛ eW.impl) (wireEval P_sat.init (.cons () .nil)) :=
    pSat_init_castImpl_eq S ℓ b qStart w hw0 qcSpec.A (honestH := honestH) (impl₁ := castImpl)
      (fun _ => rfl) hCastInr hHonA (pSat_σ_eq S ℓ b qStart w hw0)
      (heq_of_eq (pSat_init_eq_lift_h S ℓ b qStart w hw0))
  rw [hInitR1Eq, id_map, hInitWDEq, QueryImpl.simulateQ_compose] at hInitCoup1
  have hSuppI0 := ramPhaseHaltsStepAt_support_restrictHonest hHonSub ⟨cI₀, hLoadI₀, hI_runM⟩
  have hInitReach : ∀ (q : Unit × P_sat.σ.denote),
      q ∈ support (simulateQ (restrictHonest honestH)
        (simulateQ eW.impl (wireEval P_sat.init (.cons () .nil)))) →
      H.w0.Reach qTot q.2 := by
    intro q hq
    rw [← QueryImpl.simulateQ_compose, ← hInitWDEq] at hq
    have hRI := hReachI q
    have hCA := hCastAns
    generalize hoa : wireEval P_sat.init (.cons () .nil) = oa at hq hRI
    generalize himpl : (castImpl ∘ₛ eW.impl) = impl at hq hCA
    exact hRI (Computational.Proofs.WordRAM.Compile.Compiled.gsupp_of_simulateQ
      impl qcSpec.A hCA oa hq)
  have hInitCoup2 := coup_with_both_supp hInitCoup1 (fun z hz => hSuppI0 z hz) hInitReach
  let snapFnI : RAMSnapshot numRegs → RAMSnapshot (numRegs + 8) :=
    unproj8Lt corrBase (RAMSnapshot.empty (numRegs + 8)).data.regs
      (RAMSnapshot.empty (numRegs + 8)).data.mem
      ((RAMSnapshot.empty (numRegs + 8)).touched.filter (corrBase ≤ ·))
  have hMapped := hInitCoup2.map
    (R' := fun (p : List Bool × RAMSnapshot (numRegs + 8)) (q : Unit × (P_sat.σ.denote × (ℕ → Bool))) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧
      hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW qTot counts p.2 q.2)
    (f := fun (p : List Bool × RAMSnapshot numRegs) => (p.1, snapFnI p.2))
    (g := fun (q : Unit × P_sat.σ.denote) => (q.1, (q.2, fun (_ : ℕ) => false)))
    (fun a q₀ ⟨⟨hDec, hInv⟩, ⟨hT0, ⟨_, hM0⟩⟩, hR0⟩ => by
      have hProjEq : proj8Lt corrBase (snapFnI a.2) = a.2 :=
        proj8Lt_unproj8Lt _ _ _ (fun x hx => (Finset.mem_filter.mp hx).2) a.2 hM0 hT0
      refine ⟨hDec, le_rfl, fun _ => le_rfl, ?_, ?_, hR0, ?_, fun _ _ => rfl⟩
      · exact (hBS_I a.2.touched hT0).2
      · rw [hProjEq]; exact hInv
      · intro k hk
        have hNotLt : ¬ hndlHop1CorrBase S ℓ qep b qStart qs (hndlCliWireBound S b qStart n) + k < corrBase :=
          Nat.not_lt.mpr (Nat.le_add_right _ k)
        dsimp only [snapFnI, unproj8Lt, RAMSnapshot.empty, RAMData.zero]
        simp only [hNotLt, ↓reduceIte]
        decide)
  have hInEnc : ws.cIn.encode () = BitCodec.encode () := rfl
  have hShiftI' :
      (fun (p : List Bool × RAMSnapshot numRegs) => (p.1, snapFnI p.2)) <$>
        simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none pI₁ tI₁
            (RAMSnapshot.empty numRegs) (ws.cIn.encode ())) =
      simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none pI tI₁
          (RAMSnapshot.empty (numRegs + 8)) (ws.cIn.encode ())) := by
    simpa [proj8Lt_empty, hInEnc, snapFnI] using hShiftI.symm
  have hLMap : (fun (p : List Bool × RAMSnapshot numRegs) => (p.1, snapFnI p.2)) <$>
        OptionT.lift (simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none pI₁ tI₁
            (RAMSnapshot.empty numRegs) (ws.cIn.encode ()))) =
      OptionT.lift (simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none pI tI₁
          (RAMSnapshot.empty (numRegs + 8)) (ws.cIn.encode ()))) :=
    (optionT_map_lift _ _).trans (congrArg OptionT.lift hShiftI')
  have hRMap : (fun (q : Unit × P_sat.σ.denote) => (q.1, (q.2, fun (_ : ℕ) => false))) <$>
        OptionT.lift (simulateQ (restrictHonest honestH)
          (simulateQ eW.impl (wireEval P_sat.init (.cons () .nil)))) =
      OptionT.lift (simulateQ (restrictHonest honestH)
        ((fun p => (p.1, (p.2, fun (_ : ℕ) => false))) <$>
          simulateQ eW.impl (wireEval P_sat.init (.cons () .nil)))) := by
    rw [optionT_map_lift, simulateQ_map]
  rw [hLMap, hRMap] at hMapped
  exact hMapped

/-- Phase 3 (`finish`) coupling for `hndlHop1Transducer`. -/
private theorem hndlHop1_finCoup (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let hw0 := hwPos hwWin
    let eW := adapterWireIsoR S ℓ w hw0
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let ws := adapterWire S ℓ
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let honestH := hndlHop1HonestW w S ℓ b qStart
    let tF₁ := Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 H.w0.rc.fin P_sat.finish
    ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot (numRegs + 8))
      (st : P_sat.σ.denote × (ℕ → Bool)) (bOut : Bool),
      hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW m rem snap st →
      Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8)) (o : Bool) => ws.cOut.decodeOut p.1 = o)
        (OptionT.lift (simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none R_h.finishP tF₁ snap
            (ws.cAOut.encode bOut))))
        (OptionT.lift (simulateQ (restrictHonest honestH)
          (simulateQ eW.impl (wireEval P_sat.finish (.cons st.1 (.cons bOut .nil)))))) := by
  intro n_h hw0 eW P_sat H R_h ws W honestH tF₁ m rem snap st bOut ⟨hqLe, hrem, hTch, hI, hR, _, _⟩
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let nIO := sessionIOBound ℓ qep n_h
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n_h
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
  let ansW_tight := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let sc := adapterSampCodeR S ℓ w hw0
  let EC := Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC
    (O := _root_.ReductionDsl.atomicPureOps ℓ X25519Pt) sc qcSpec.qc
  let pF : RAMProgram (numRegs + 8) := R_h.finishP
  let pF₁ : RAMProgram numRegs :=
    Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC H.w0.rc.fin P_sat.finish
  let castImpl := hndlHop1CastImpl w S ℓ b qStart
  obtain ⟨hHonSub, hCastAns, hCastInr, hHonA⟩ :=
    hndlHop1CastImpl_props S ℓ b qStart w hwWin hℓ
  obtain ⟨_, _, hFinOK⟩ := hndlHop1Base_phaseOKs S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hFinLt := hndlHop1Base_finish_halts_canon_lt S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hCorrBaseGtHB := hndlHop1Base_corrBase_gt_HB S ℓ qep b qStart qs n_h
  have hCorrBaseGeHB : compNatHB nIO ≤ corrBase := by
    dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, nIO] at hCorrBaseGtHB ⊢; omega
  have hSMemEq : H.w0.S_mem = ramTime c1_exec qTot nIO :=
    hndlHop1Base_sMem_eq S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hNE : ShortAnsNonemptyAt W ansW :=
    Computational.Proofs.WordRAM.Link.BankedChainLinkers.shortAnsNonemptyAt_sum
      (shortAnsNonemptyAt_mprim_h ℓ)
      (shortAnsNonemptyAt_hndlBh S ℓ b qStart)
  have hSliceF : ∀ k, pF[k + 0]? = (pF₁[k]?).map (shiftLiftInstr8 0) := by
    intro k; change (liftRegs8 (r := numRegs) pF₁)[k + 0]? = _; simp [liftRegs8, shiftLift8]
  obtain ⟨hFH, _⟩ := hFinLt m rem (proj8Lt corrBase snap) st.1 bOut hqLe hrem
    (proj8Lt_touched_lt corrBase snap) hI hR
  obtain ⟨cF₀, hLoadF₀, hRunF₀⟩ := hFH
  have hqF0 : cF₀.queries = 0 := (ramLoad_eq_some_props hLoadF₀).2.2.2.2.1
  have hF_ans := ramRunHaltsAt_zeroRemQueries_congr (ans₁ := ansW_tight) (ans₂ := ansW)
    (qBufOK' := hop1OnlyBhQBufOK S ℓ nIO) tF₁ hqF0 hRunF₀
  have hInLtF : 1 + wordsFor w (BitCodec.encode bOut).length ≤ corrBase := by
    have : wordsFor w (BitCodec.encode bOut).length ≤ 1 := by
      have hlen1 : (BitCodec.encode bOut).length = 1 := by cases bOut <;> rfl
      rw [hlen1]; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      rw [show 1 + w - 1 = w by omega, Nat.div_self hw0]
    dsimp only [compNatHB] at hCorrBaseGeHB; omega
  obtain ⟨cF_h, hLF_h, hRelF⟩ := ramLoad_of_proj8Lt snap (BitCodec.encode bOut) hInLtF hw0 hLoadF₀
  have hBS_F : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < corrBase) →
      (t₀ ∪ snap.touched.filter (corrBase ≤ ·)).card ≤ H.w0.S_mem ∧
      ∀ a ∈ t₀ ∪ snap.touched.filter (corrBase ≤ ·), a < ramTime c1_exec qTot nIO := by
    intro t₀ ht₀
    have hAll : ∀ a ∈ t₀ ∪ snap.touched.filter (corrBase ≤ ·), a < ramTime c1_exec qTot nIO := by
      intro a ha
      rw [Finset.mem_union] at ha; rcases ha with ha | ha
      · have := ht₀ a ha; dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, qDR, nIO] at this ⊢; omega
      · exact hTch a (Finset.mem_filter.mp ha).1
    exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx))
      (by rw [Finset.card_range, hSMemEq]), hAll⟩
  have hF_run1 : ramRunHaltsAt W w pF₁ tF₁ 0 H.w0.S_mem ansW _ _ tF₁ cF₀ := hF_ans.1
  have hShiftF_all := ramRun_shiftLift8_lt (P := honestH) hw0 hSliceF
    (by omega : tF₁ + 0 ≤ tF₁) hNE hHonSub hBS_F le_rfl hRelF hF_run1 hF_ans.2
  have hShiftF := evalRAMPhase_of_ramRunWithin_lt_restrictHonest hHonSub hLF_h hLoadF₀
    (Nat.zero_le tF₁) (PureExec.refl (memOK := fun _ => True) cF_h) hF_run1
    (fun _ => unproj8Lt corrBase snap.data.regs snap.data.mem (snap.touched.filter (corrBase ≤ ·)))
    hShiftF_all.2.2
  have hFinCoup1 := phaseOKG_coup w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A pF₁ tF₁
    (proj8Lt corrBase snap) (ws.cAOut.encode bOut) P_sat.finish (.cons st.1 (.cons bOut .nil)) id
    (fun p o => ws.cOut.decodeOut p.1 = o)
    (hFinOK m rem (proj8Lt corrBase snap) st.1 bOut hqLe hrem hI hR) (castImpl ∘ₛ eW.impl) hCastAns
  rw [Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport eW w RAMMacros.none pF₁ tF₁ (proj8Lt corrBase snap)
      (ws.cAOut.encode bOut)] at hFinCoup1
  have hFinR1Eq : simulateQ castImpl
        (evalRAMPhase (spec := W) w RAMMacros.none pF₁ tF₁ (proj8Lt corrBase snap)
          (ws.cAOut.encode bOut)) =
      simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none pF₁ tF₁ (proj8Lt corrBase snap)
          (ws.cAOut.encode bOut)) := by
    unfold evalRAMPhase _root_.MainSecurity.ramRunPhase
    have hOutEnc : ws.cAOut.encode bOut = BitCodec.encode bOut := rfl
    have hLF0 : _root_.MainSecurity.ramLoad w (proj8Lt corrBase snap) (BitCodec.encode bOut) = some cF₀ := hLoadF₀
    rw [hOutEnc, hLF0]; dsimp only
    have hRunEq := ramRunWithin_zeroRemQueries_impl_eq (impl₁ := castImpl)
      (impl₂ := restrictHonest honestH) (fun _ => rfl) tF₁ cF₀ hqF0 hF_ans.1
    change simulateQ castImpl (ramRunWithin w RAMMacros.none pF₁ tF₁ tF₁ cF₀) = _ at hRunEq
    rw [simulateQ_bind, simulateQ_bind, hRunEq]
    exact bind_congr fun o => by cases o <;> simp
  have hFinWDEq : simulateQ (castImpl ∘ₛ eW.impl) (wireEval P_sat.finish (.cons st.1 (.cons bOut .nil))) =
      simulateQ (restrictHonest honestH ∘ₛ eW.impl) (wireEval P_sat.finish (.cons st.1 (.cons bOut .nil))) :=
    pSat_finish_castImpl_eq S ℓ b qStart w hw0 qcSpec.A (honestH := honestH) (impl₁ := castImpl)
      (fun _ => rfl) hCastInr hHonA (pSat_σ_eq S ℓ b qStart w hw0)
      (heq_of_eq (pSat_finish_eq_lift_h S ℓ b qStart w hw0)) st.1 bOut
  rw [hFinR1Eq, id_map, hFinWDEq, QueryImpl.simulateQ_compose] at hFinCoup1
  let snapFnF : RAMSnapshot numRegs → RAMSnapshot (numRegs + 8) :=
    unproj8Lt corrBase snap.data.regs snap.data.mem (snap.touched.filter (corrBase ≤ ·))
  have hMapped := hFinCoup1.map
    (R' := fun (p : List Bool × RAMSnapshot (numRegs + 8)) (o : Bool) => ws.cOut.decodeOut p.1 = o)
    (f := fun (p : List Bool × RAMSnapshot numRegs) => (p.1, snapFnF p.2))
    (g := id)
    (fun _ _ hab => hab)
  have hOutEnc : ws.cAOut.encode bOut = BitCodec.encode bOut := rfl
  have hShiftF' :
      (fun (p : List Bool × RAMSnapshot numRegs) => (p.1, snapFnF p.2)) <$>
        simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none pF₁ tF₁ (proj8Lt corrBase snap)
            (ws.cAOut.encode bOut)) =
      simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none pF tF₁ snap
          (ws.cAOut.encode bOut)) := by
    simpa [hOutEnc, snapFnF] using hShiftF.symm
  have hLMap : (fun (p : List Bool × RAMSnapshot numRegs) => (p.1, snapFnF p.2)) <$>
        OptionT.lift (simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none pF₁ tF₁ (proj8Lt corrBase snap)
            (ws.cAOut.encode bOut))) =
      OptionT.lift (simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none pF tF₁ snap
          (ws.cAOut.encode bOut))) :=
    (optionT_map_lift _ _).trans (congrArg OptionT.lift hShiftF')
  have hRMap : id <$> OptionT.lift (simulateQ (restrictHonest honestH)
        (simulateQ eW.impl (wireEval P_sat.finish (.cons st.1 (.cons bOut .nil))))) =
      OptionT.lift (simulateQ (restrictHonest honestH)
        (simulateQ eW.impl (wireEval P_sat.finish (.cons st.1 (.cons bOut .nil))))) := by simp
  rw [hLMap, hRMap] at hMapped
  exact hMapped

set_option maxHeartbeats 800000 in
/-- Phase 2 (`handle`) coupling for `hndlHop1Transducer` on `.revealDhSecrets` and post-corruption
non-corr SM queries (`gq = .inr ⟨i, .inl sqL⟩` with `st.2 i = true`). -/
private theorem hndlHop1_stepCoup_special (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let hw0 := hwPos hwWin
    let eW := adapterWireIsoR S ℓ w hw0
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let ws := adapterWire S ℓ
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let honestH := hndlHop1HonestW w S ℓ b qStart
    let wImplFsGuard := wImplFsGuardOf (S := S) (ℓ := ℓ) eW P_sat.handle
    ∀ (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA S ℓ).Domain)
      (snap : RAMSnapshot (numRegs + 8)) (st : P_sat.σ.denote × (ℕ → Bool)),
      m < qTot → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n_h →
      hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW (m + 1) rem snap st →
      (gq = .inl (.inl .revealDhSecrets) ∨ ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ st.2 i = true) →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tH := stepFuel w R_h.tStep R_h.tStepK ws.game gq
      Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8))
            (q : (BhCliGA S ℓ).Range gq × (P_sat.σ.denote × (ℕ → Bool))) =>
          ws.game.decR gq p.1 = q.1 ∧ hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW m rem' p.2 q.2)
        (OptionT.lift (simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none R_h.handleP tH snap (ws.game.encQ gq))))
        (OptionT.lift (simulateQ (restrictHonest honestH) ((wImplFsGuard (.inr gq)).run st))) := by
  intro n_h qDR qTot hw0 eW P_sat R_h ws W honestH wImplFsGuard
    m rem gq snap st hm hpos hlen ⟨hqLe, hrem, hTch, hI, hR, hCorrSync, hCorrGe⟩ hSpecial rem' tH
  let counts := bhKindCounts b qStart qDR
  let nAns := sessionGameAnsBound ℓ qep n_h
  let nIO := sessionIOBound ℓ qep n_h
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n_h
  let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n_h hwWin
    (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
  let pH : RAMProgram (numRegs + 8) := R_h.handleP
  let pH₁ : RAMProgram numRegs := R₁.handleP
  let revQ : W.Domain := .inr (.inl (.inl .revealDhSecrets))
  let InvC := hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW
  obtain ⟨hHonSub, _, _, _⟩ :=
    hndlHop1CastImpl_props S ℓ b qStart w hwWin hℓ
  have hHandleLt := hndlHop1Base_handle_halts_canon_flat_lt S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hCorrBaseGtHB := hndlHop1Base_corrBase_gt_HB S ℓ qep b qStart qs n_h
  have hW_lt : (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwWin.1
  have hnIO_ge_28 : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hRamGe : 1024 * (nIO + 1) ≤ ramTime c1_exec qTot nIO := by
    unfold ramTime ramTimeK ramQueryIOK ramTime0
    have : 1 * (nIO + 1) ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
    omega
  have hCorrAdd : corrBase + qStart = ramTime c1_exec qTot nIO := by
    dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, qDR, nIO] at hCorrBaseGtHB ⊢; omega
  have hCorrBaseGeHB : compNatHB nIO ≤ corrBase := by
    dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, qDR, nIO] at hCorrBaseGtHB ⊢; omega
  have hMulW : 16 * ramTime c1_exec qTot nIO + nIO + 1 ≤
      (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hFitCorrEnd : Fits w (corrBase + qStart) := by
    rw [hCorrAdd]; exact lt_of_le_of_lt (by omega) hW_lt
  have hqSub2 : qStart ≤ 2 ^ (w - 2) := by
    have hPowEq : 4 * 2 ^ (w - 2) = 2 ^ w := by
      have hw2 : 2 ≤ w := le_trans (by decide) hwWin.1
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.add_sub_of_le hw2]
    omega
  have hRemUpd : ∀ (rem : Fin 2 → ℕ) (gq : (BhCliGA S ℓ).Domain),
      (∀ k, rem k ≤ counts k) →
      ∀ k, Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k ≤ counts k := by
    intro rem gq hrem k
    by_cases heq : bhQueryKind gq = k
    · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hrem _)
    · rw [Function.update_of_ne (Ne.symm heq)]; exact hrem k
  have hLawW : LawfulBitCodec W.Domain :=
    lawfulBitCodec_sum (lawful_mPrimG_domain ℓ X25519Pt lawful_x25519Pt) (lawful_bhGADomain S ℓ)
  have hSMemEq : H.w0.S_mem = ramTime c1_exec qTot nIO :=
    hndlHop1Base_sMem_eq S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁ :=
    fun _ _ hSub hm a ha => hm a (hSub ha)
  have hBaseCard : (Finset.range (ramTime c1_exec qTot nIO)).card ≤ H.w0.S_mem := by
    rw [hSMemEq]; simp
  have hBaseMem : memOK (Finset.range (ramTime c1_exec qTot nIO)) :=
    fun a ha => Finset.mem_range.mp ha
  have hCorrTch : ∀ k < qStart, corrBase + k ∈ Finset.range (ramTime c1_exec qTot nIO) :=
    fun k hk => Finset.mem_range.mpr (by omega)
  have hSliceH_pre : ∀ j < 112, pH[j]? = (hndlHop1FsPrologue (r := numRegs) w qStart corrBase)[j]? := by
    intro j hj
    change (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
      shiftLift8 (r := numRegs) 112 pH₁.dropLast ++
      corrEpilogueCode (r := numRegs) qStart corrBase (112 + (pH₁.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]? = _
    rw [List.getElem?_append_left (by simp [hndlHop1FsPrologue_length]; omega),
      List.getElem?_append_left (by rw [hndlHop1FsPrologue_length]; exact hj)]
  have hSliceRev : ∀ j < 34, pH[78 + j]? = (revDhHandlerCode (r := numRegs) w 1769 13 78)[j]? := by
    intro j hj
    rw [hSliceH_pre (78 + j) (by omega)]
    unfold hndlHop1FsPrologue
    have hL : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
        .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 qStart, .jump 112,
        .const s4 884, .branch (.eq s3 s4) 78, .const s7 qStart, .jump 112] ++
        scanSmGuardCode w qStart corrBase 14 73 112 ++ corrHandlerCode :
          RAMProgram (numRegs + 8)).length = 78 := rfl
    rw [List.getElem?_append_right (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
  have hSliceCorr : ∀ j < 5, pH[73 + j]? = (corrHandlerCode (r := numRegs))[j]? := by
    intro j hj
    rw [hSliceH_pre (73 + j) (by omega)]
    unfold hndlHop1FsPrologue
    have hL : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
        .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 qStart, .jump 112,
        .const s4 884, .branch (.eq s3 s4) 78, .const s7 qStart, .jump 112] ++
        scanSmGuardCode w qStart corrBase 14 73 112 :
          RAMProgram (numRegs + 8)).length = 73 := rfl
    rw [List.getElem?_append_left (by simp [RamGadgets.corrHandlerCode_length]; omega),
      List.getElem?_append_right (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
  have hFuelDeltaAll : ∀ gq : (BhCliGA S ℓ).Domain,
      stepFuel w R₁.tStep R₁.tStepK ws.game gq +
        (if bhQueryKind gq = 0 then 5 * (nIO + 1) else nIO + 1) ≤
      stepFuel w R_h.tStep R_h.tStepK ws.game gq := fun gq =>
    stepFuel_add_k_le R₁.tStep (hop1KFuel0 S ℓ b qStart nIO) (hop1KFuel1 nIO)
      (5 * (nIO + 1)) (nIO + 1) (by omega) gq
  have hBaseH := hHandleLt m rem (proj8Lt corrBase snap) st.1 gq hm hpos hrem
    (proj8Lt_touched_lt corrBase snap) hI hR hlen
  obtain ⟨(c₁₀ : RAMCfg numRegs), hLoad10, _⟩ := hBaseH.1
  have hnLeIO : n_h ≤ nIO := by dsimp [nIO]; unfold sessionIOBound sessionGameAnsBound; omega
  have hInLtH : 1 + wordsFor w (BitCodec.encode gq).length ≤ corrBase := by
    have := Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w
      (BitCodec.encode gq).length
    dsimp only [compNatHB] at hCorrBaseGeHB; omega
  have hInLtH_pack : (packBits w (BitCodec.encode gq)).length + 1 ≤ corrBase := by
    rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]; omega
  obtain ⟨c_h0, hLH0, hRel0⟩ := ramLoad_of_proj8Lt snap (BitCodec.encode gq) hInLtH hw0 hLoad10
  obtain ⟨hFitLen, _, hc0pc, hc0t, hc0q, hc0regs, hc0mem, hTch0⟩ := ramLoad_eq_some_props hLH0
  have hInTch0 : Finset.range (wordsFor w (BitCodec.encode gq).length + 1) ⊆ c_h0.touched := by
    rw [hTch0, Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]
    exact Finset.subset_union_right
  have hMem0_c : c_h0.data.mem 0 = (BitCodec.encode gq).length := by
    rw [hc0mem]; simp [writeWords]
  have hMemW_c : ∀ j < wordsFor w (BitCodec.encode gq).length,
      c_h0.data.mem (1 + j) = (packBits w (BitCodec.encode gq)).getD j 0 := by
    intro j hj
    rw [hc0mem]
    have hj' : j < (packBits w (BitCodec.encode gq)).length := by
      rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]; exact hj
    simp [writeWords, Nat.add_comm 1 j, hj']
  have hMemCorr0 : ∀ k, c_h0.data.mem (corrBase + k) = snap.data.mem (corrBase + k) := fun k => by
    rw [hc0mem]
    exact Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge _ _ _ _ (by omega)
  have hMemOK0 : memOK c_h0.touched := by
    intro a ha
    rw [hTch0, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact hTch a ha
    · rw [Finset.mem_range] at ha; omega
  have hTch0Sub : c_h0.touched ⊆ Finset.range (ramTime c1_exec qTot nIO) :=
    fun a ha => Finset.mem_range.mpr (hMemOK0 a ha)
  have hFuelDelta := hFuelDeltaAll gq
  have hDispTime : c_h0.time + hndlHop1FsPrologueSteps gq ≤ tH := by
    have hFuelD : stepFuel w R₁.tStep R₁.tStepK ws.game gq +
        (if bhQueryKind gq = 0 then 5 * (nIO + 1) else nIO + 1) ≤ tH := hFuelDelta
    cases gq with
    | inl gInl =>
        dsimp only [hndlHop1FsPrologueSteps]
        have h1 : nIO + 1 ≤ (if bhQueryKind (.inl gInl : (BhCliGA S ℓ).Domain) = 0 then 5 * (nIO + 1) else nIO + 1) := by
          split_ifs <;> omega
        omega
    | inr gInr =>
        dsimp only [hndlHop1FsPrologueSteps]
        have hk0 : bhQueryKind (.inr gInr : (BhCliGA S ℓ).Domain) = 0 := rfl
        rw [hk0] at hFuelD; simp only [↓reduceIte] at hFuelD
        have h5 : 5 * (nIO + 1) ≤ tH := le_trans (Nat.le_add_left _ _) hFuelD
        have hLenLe : (BitCodec.encode (Sum.inr gInr : (BhCliGA S ℓ).Domain)).length ≤ nIO :=
          le_trans hlen hnLeIO
        have hSub : c_h0.time + (4 * (BitCodec.encode (Sum.inr gInr : (BhCliGA S ℓ).Domain)).length + 4506) ≤
            5 * (nIO + 1) :=
          nat_fsProl_sub_le _ _ _ hc0t hLenLe hnIO_ge_28
        exact le_trans hSub h5
  obtain ⟨stepsP, cP, hStepsP, eProl, hMemP, hTchPSub, hTchPLt, hEmbP, hTimeP, hQP, hDispP⟩ :=
    hndlHop1FsPrologue_dispatch hMemMono pH hSliceH_pre hwWin.1 hwWin.2 hqSub2 hFitCorrEnd
      gq hFitLen c_h0 hc0pc (Finset.range (ramTime c1_exec qTot nIO)) hBaseCard hBaseMem
      hTch0Sub hCorrTch hInTch0 hMem0_c hMemW_c hDispTime
  generalize htH_v : tH = tH_v at hFuelDelta hDispTime eProl ⊢
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · subst hRev
    have hk0 : bhQueryKind (.inl (.inl .revealDhSecrets) : (BhCliGA S ℓ).Domain) = 0 := rfl
    let mMax : ℕ := max 1 (wordsFor w (13 + ansW (.inr (.inl (.inl .revealDhSecrets)))))
    have hAnsQ0Le : ansW (.inr (.inl (.inl .revealDhSecrets))) ≤ nAns :=
      hndlBhAnsBudget_le_sessionGameAnsBound S ℓ qep b qStart n (.inl (.inl .revealDhSecrets))
    have hnAnsLeIO : nAns ≤ nIO := by dsimp [nAns, nIO]; unfold sessionIOBound; omega
    have hmMaxLe : mMax ≤ nIO / 64 + 3 := by
      dsimp only [mMax]
      have hwf : wordsFor w (13 + ansW (.inr (.inl (.inl .revealDhSecrets)))) ≤ (13 + nIO) / 64 + 2 := by
        unfold wordsFor; split_ifs
        · omega
        · have : (13 + ansW (.inr (.inl (.inl .revealDhSecrets))) + w - 1) / w ≤ (13 + nIO) / w + 1 := by
            rw [show 13 + ansW (.inr (.inl (.inl .revealDhSecrets))) + w - 1 =
                (13 + ansW (.inr (.inl (.inl .revealDhSecrets))) - 1) + 1 * w by omega,
              Nat.add_mul_div_right _ _ hw0]
            exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
          have : (13 + nIO) / w ≤ (13 + nIO) / 64 := Nat.div_le_div_left hwWin.1 (by decide)
          omega
      omega
    have hmMaxLtHB : mMax ≤ compNatHB nIO := by dsimp [compNatHB]; omega
    have hRangeSub : Finset.range mMax ⊆ Finset.range (ramTime c1_exec qTot nIO) :=
      Finset.range_mono (by omega)
    have hQ0Enc : BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) = encOutRevDhBhBits := rfl
    have hPairEnc : ∀ ans : KeyIndResponse,
        (BitCodec.encode (⟨.inr (.inl (.inl .revealDhSecrets)), ans⟩ : Σ q' : W.Domain, W.Range q')).drop 13 =
          BitCodec.encode ans ∧
        13 ≤ (BitCodec.encode (⟨.inr (.inl (.inl .revealDhSecrets)), ans⟩ : Σ q' : W.Domain, W.Range q')).length := fun ans => by
      have hE : BitCodec.encode (⟨.inr (.inl (.inl .revealDhSecrets)), ans⟩ : Σ q' : W.Domain, W.Range q') =
          BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) ++ BitCodec.encode ans := rfl
      rw [hE, hQ0Enc]
      refine ⟨by rw [List.drop_append_of_le_length (by rw [encOutRevDhBhBits_len]),
        List.drop_eq_nil_of_le (by rw [encOutRevDhBhBits_len]), List.nil_append],
        by simp [encOutRevDhBhBits_len]⟩
    have hQ0Dec : BitCodec.decode (α := W.Domain)
        (BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) : W.Domain)) =
        some (.inr (.inl (.inl .revealDhSecrets)), []) := by
      simpa using hLawW (.inr (.inl (.inl .revealDhSecrets))) []
    have hQBuf0 : hop1KindMatchQBufOK S ℓ nIO 0 13
        (BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) : W.Domain)) := by
      refine ⟨.inl (.inl .revealDhSecrets), rfl, ?_, ?_, rfl⟩
      · change encInRevDhBits.length ≤ nIO; rw [encInRevDhBits_len]; omega
      · change (13 : ℕ) = encInRevDhBits.length + 1; rw [encInRevDhBits_len]
    have hRevTime : cP.time + 22 * mMax + 20 ≤ tH_v := by
      dsimp only [hndlHop1FsPrologueSteps] at hStepsP; rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta; omega
    have hRevFuel : 20 * mMax + 15 ≤ tH_v - stepsP := by
      dsimp only [hndlHop1FsPrologueSteps] at hStepsP; rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta; omega
    have hExec := revDhHandlerCode_exec (W := MPrimGA ℓ X25519Pt + BhGA S ℓ) (w := w) (qConst := 1769) (qLen := 13)
      (basePC := 78) (T := tH_v) (Q := 1) (S := H.w0.S_mem) (fuel := tH_v - stepsP)
      (memOK := memOK) hMemMono
      (ansW := ansW) (qBufOK := hop1KindMatchQBufOK S ℓ nIO 0)
      (post := fun out snap' =>
        (∀ ans : KeyIndResponse, out = BitCodec.encode ans →
          ws.game.decR (.inl (.inl .revealDhSecrets)) out = ans) ∧
        InvC m rem' snap' st)
      pH hSliceRev (by decide) (by have := hwWin.1; omega)
      (.inr (.inl (.inl .revealDhSecrets)))
      (by rw [hQ0Enc]; exact encOutRevDhBhBits_len) (by rw [hQ0Enc]; exact encOutRevDhBhBits_nat)
      hQ0Dec hQBuf0 hPairEnc cP hDispP mMax le_rfl (Finset.range (ramTime c1_exec qTot nIO))
      hBaseCard hBaseMem hRangeSub hTchPSub
      (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by have := hwWin.2; omega) hPow64)
      (lt_of_le_of_lt (by have := hwWin.2; omega) hW_lt)
      (lt_of_le_of_lt (by have := hwWin.2; omega) hW_lt)
      (by omega) hRevTime hRevFuel
      (fun (ans : KeyIndResponse) c' hSh hMemHi hRegsC hTchC _ => by
        have hDecAns : ∀ ans' : KeyIndResponse, BitCodec.encode ans = BitCodec.encode ans' →
            ws.game.decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode ans) = ans' := by
          intro ans' hEq
          have hDec1 : BitCodec.decode (α := KeyIndResponse) (BitCodec.encode ans) = some (ans, []) := by
            simpa using lawful_keyIndResponse ans []
          have hDec2 : BitCodec.decode (α := KeyIndResponse) (BitCodec.encode ans') = some (ans', []) := by
            simpa using lawful_keyIndResponse ans' []
          rw [hEq, hDec2] at hDec1; cases hDec1
          change _root_.MainSecurity.decodeOrDefault _ (BitCodec.encode ans) = ans
          unfold _root_.MainSecurity.decodeOrDefault
          rw [hDec2]
        have hRegsEq : (proj8Lt corrBase ⟨c'.data, c'.touched⟩).data.regs =
            (proj8Lt corrBase snap).data.regs := by
          funext j; exact (hRegsC j).trans ((hEmbP j).trans (congrFun hc0regs (emb8 j)))
        have hMemHiSnap : ∀ a ≥ compNatHB nIO,
            (proj8Lt corrBase ⟨c'.data, c'.touched⟩).data.mem a =
            (proj8Lt corrBase snap).data.mem a := by
          intro a ha
          dsimp only [proj8Lt, proj8LtData]
          split_ifs with hlt
          · have h1 := hMemHi a (le_trans hmMaxLtHB ha)
            have h2 : cP.data.mem a = c_h0.data.mem a := congrFun hMemP a
            have h3 : c_h0.data.mem a = snap.data.mem a := by
              rw [hc0mem]
              apply Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge
              rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]
              have hw12 : wordsFor w (BitCodec.encode (.inl (.inl .revealDhSecrets) :
                  (BhCliGA S ℓ).Domain)).length ≤ 1 := by
                change wordsFor w encInRevDhBits.length ≤ 1
                rw [encInRevDhBits_len]; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
                have hw64 := hwWin.1
                rw [show 12 + w - 1 = 11 + 1 * w by omega, Nat.add_mul_div_right _ _ hw0,
                  Nat.div_eq_of_lt (by omega)]
              dsimp [compNatHB] at ha; omega
            exact h1.trans (h2.trans h3)
          · rfl
        have hCorrSync' : ∀ k < qStart, (c'.data.mem (corrBase + k) ≠ 0) ↔ st.2 k = true := fun k hk => by
          have h1 := hMemHi (corrBase + k) (by omega)
          have h2 : cP.data.mem (corrBase + k) = c_h0.data.mem (corrBase + k) := congrFun hMemP (corrBase + k)
          rw [h1, h2, hMemCorr0 k]
          exact hCorrSync k hk
        obtain ⟨hI', hR'⟩ := hndlHop1Base_invN_preserved_of_lowMem S ℓ qep b qStart qs w n_h hwWin hS hℓ
          hW (.inl (.inl .revealDhSecrets)) hrem hpos hI hR hRegsEq hMemHiSnap
        exact ⟨hDecAns, Nat.le_of_succ_le hqLe, hRemUpd rem _ hrem,
          fun a ha => Finset.mem_range.mp (hTchC ha), hI', hR', hCorrSync', hCorrGe⟩)
    obtain ⟨snapOf, hSnapPost, hEqOnAns⟩ := hExec.2.2
    have hEqHon := eqOnAnsAt_to_restrictHonest hHonSub hEqOnAns
    have hfEq : stepsP + (tH_v - stepsP) = tH_v := Nat.add_sub_cancel' (by omega)
    have hEvalL : simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none pH tH_v snap
            (ws.game.encQ (.inl (.inl .revealDhSecrets)))) =
        (fun z => (BitCodec.encode z.val, snapOf z.val)) <$>
          query (spec := unifSpec + specHonest W honestH) (.inr revQ) := by
      have hLH0' : ramLoad w snap (ws.game.encQ (.inl (.inl .revealDhSecrets))) = some c_h0 := hLH0
      rw [evalRAMPhase_eq_of_ramLoad_pureExec hLH0' eProl hfEq, simulateQ_map, hEqHon]
      simp [restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind, revQ]
      rfl
    have hEvalR : simulateQ (restrictHonest honestH)
          ((wImplFsGuard (.inr (.inl (.inl .revealDhSecrets)))).run st) =
        (fun z => (z.val, st)) <$>
          query (spec := unifSpec + specHonest W honestH) (.inr revQ) := by
      dsimp only [wImplFsGuard, wImplFsGuardOf, StateT.run_mk]
      rw [simulateQ_bind, pSat_handle_revDh_eq S ℓ b qStart w hw0 st.1, simulateQ_map,
        simulateQ_spec_q]
      simp only [restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind,
        simulateQ_pure, revQ]
      rfl
    rw [hEvalL, hEvalR]
    refine Coup.lift (query (spec := unifSpec + specHonest W honestH) (.inr revQ))
      (fun z => (BitCodec.encode z.val, snapOf z.val))
      (fun z => (z.val, st)) fun z _ => ?_
    obtain ⟨hDecAns, hInvS⟩ := hSnapPost z.val (hHonSub revQ z.val z.property)
    exact ⟨hDecAns z.val rfl, hInvS⟩
  · by_cases hRef : ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ st.2 i = true
    · obtain ⟨i, sqL, rfl, hStTrue⟩ := hRef
      have hiLt : i < qStart := by
        by_contra hGe
        exact Bool.noConfusion ((hCorrGe i (Nat.le_of_not_lt hGe)).symm.trans hStTrue)
      have hNZ : c_h0.data.mem (corrBase + i) ≠ 0 := by
        rw [hMemCorr0 i]; exact (hCorrSync i hiLt).2 hStTrue
      have hpc73 : cP.pc = 73 := by simpa [hiLt, hNZ] using hDispP
      have hk0 : bhQueryKind (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA S ℓ).Domain) = 0 := rfl
      have h0TchP : 0 ∈ cP.touched := (hTchPLt 0 (by dsimp [compNatHB] at hCorrBaseGeHB; omega)).2
        (hInTch0 (Finset.mem_range.mpr (Nat.succ_pos _)))
      have hCorrTime : cP.time + 6 ≤ tH_v := by
        dsimp only [hndlHop1FsPrologueSteps] at hStepsP; rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta; omega
      have hCorrFuel : 5 ≤ tH_v - stepsP := by
        dsimp only [hndlHop1FsPrologueSteps] at hStepsP; rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta; omega
      have hExec := corrHandlerCode_exec (W := W) (w := w) (basePC := 73) (T := tH_v) (Q := 1)
        (S := H.w0.S_mem) (fuel := tH_v - stepsP) (memOK := memOK) (ansW := ansW)
        (qBufOK := hop1KindMatchQBufOK S ℓ nIO 0)
        (post := fun _ snap' => InvC m rem' snap' st)
        pH hSliceCorr hw0 (lt_of_lt_of_le (by decide) hPow64) h0TchP hpc73 hCorrTime
        hCorrFuel (by omega)
        (le_trans (Finset.card_le_card hTchPSub) hBaseCard) (hMemMono _ _ hTchPSub hBaseMem)
        (fun c' hMemC hRegsC hTchC _ _ => by
          have hRegsEq : (proj8Lt corrBase ⟨c'.data, c'.touched⟩).data.regs =
              (proj8Lt corrBase snap).data.regs := by
            funext j; exact (hRegsC j).trans ((hEmbP j).trans (congrFun hc0regs (emb8 j)))
          have hMemHiSnap : ∀ a ≥ compNatHB nIO,
              (proj8Lt corrBase ⟨c'.data, c'.touched⟩).data.mem a =
              (proj8Lt corrBase snap).data.mem a := by
            intro a ha
            dsimp only [proj8Lt, proj8LtData]
            split_ifs with hlt
            · have ha0 : a ≠ 0 := by dsimp [compNatHB] at ha; omega
              have h1 : c'.data.mem a = cP.data.mem a := by rw [hMemC, Function.update_of_ne ha0]
              have h2 : cP.data.mem a = c_h0.data.mem a := congrFun hMemP a
              have h3 : c_h0.data.mem a = snap.data.mem a := by
                rw [hc0mem]
                apply Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge
                rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]
                have := Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w
                  (BitCodec.encode (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA S ℓ).Domain)).length
                dsimp [compNatHB] at ha; omega
              exact h1.trans (h2.trans h3)
            · rfl
          have hCorrSync' : ∀ k < qStart, (c'.data.mem (corrBase + k) ≠ 0) ↔ st.2 k = true := fun k hk => by
            have hk0' : corrBase + k ≠ 0 := by dsimp [compNatHB] at hCorrBaseGeHB; omega
            have h1 : c'.data.mem (corrBase + k) = cP.data.mem (corrBase + k) := by
              rw [hMemC, Function.update_of_ne hk0']
            have h2 : cP.data.mem (corrBase + k) = c_h0.data.mem (corrBase + k) := congrFun hMemP (corrBase + k)
            rw [h1, h2, hMemCorr0 k]
            exact hCorrSync k hk
          obtain ⟨hI', hR'⟩ := hndlHop1Base_invN_preserved_of_lowMem S ℓ qep b qStart qs w n_h hwWin hS hℓ
            hW (.inr ⟨i, .inl sqL⟩) hrem hpos hI hR hRegsEq hMemHiSnap
          exact ⟨Nat.le_of_succ_le hqLe, hRemUpd rem _ hrem,
            hTchC ▸ hMemMono _ _ hTchPSub hBaseMem, hI', hR', hCorrSync', hCorrGe⟩)
      obtain ⟨cEnd, _, _, _, hRunCorr⟩ := hExec.2.2
      have hfEq : stepsP + (tH_v - stepsP) = tH_v := Nat.add_sub_cancel' (by omega)
      have hEvalL : simulateQ (restrictHonest honestH)
            (evalRAMPhase (spec := W) w RAMMacros.none pH tH_v snap
              (ws.game.encQ (.inr ⟨i, .inl sqL⟩))) =
          pure ([false], (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (numRegs + 8))) := by
        have hLH0' : ramLoad w snap (ws.game.encQ (.inr ⟨i, .inl sqL⟩)) = some c_h0 := hLH0
        rw [evalRAMPhase_eq_of_ramLoad_pureExec hLH0' eProl hfEq, hRunCorr]
        simp
      have hEvalR : simulateQ (restrictHonest honestH) ((wImplFsGuard (.inr (.inr ⟨i, .inl sqL⟩))).run st) =
          pure (bhSmDefaultWithSpqr (.inl sqL), st) := by
        simp [wImplFsGuard, wImplFsGuardOf, hStTrue]
      have hPostC : InvC m rem' ⟨cEnd.data, cEnd.touched⟩ st := by
        have hSuppC := ramPhaseHaltsStepAt_support_restrictHonest hHonSub
          (mk_ramPhaseHaltsStepAt_of_pureExec hLH0 eProl (by omega) hExec.1 hfEq)
        have hMemC' : ([false], (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (numRegs + 8))) ∈
            support (simulateQ (restrictHonest honestH)
              (evalRAMPhase (spec := W) w RAMMacros.none pH tH_v snap
                (BitCodec.encode (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA S ℓ).Domain)))) := by
          change _ ∈ support (simulateQ (restrictHonest honestH)
            (evalRAMPhase (spec := W) w RAMMacros.none pH tH_v snap
              (ws.game.encQ (.inr ⟨i, .inl sqL⟩))))
          rw [hEvalL]; simp
        exact (hSuppC _ hMemC').2
      rw [hEvalL, hEvalR]
      exact Coup.pure ⟨(sm_nonCorr_decR_false i sqL).1, hPostC⟩
    · exact False.elim (hSpecial.elim hRev hRef)

/-- Helper: on any oracle computation that never issues `.revealDhSecrets` or `SM.corr` under
`restrictHonest (hop1HonestW w S ℓ)`, `hndlHop1CastImpl` agrees with `restrictHonest honestH`. -/
private theorem hndlHop1_castImpl_eq_restrictHonest (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α)
    (hQ : OracleComp.IsQueryBoundP
      (simulateQ (restrictHonest (hop1HonestW w S ℓ)) oa)
      (isBadSum (W := MPrimGA ℓ X25519Pt + BhGA S ℓ) (fun q => isBadInnerHop1Q q = true)) 0) :
    simulateQ (hndlHop1CastImpl w S ℓ b qStart) oa =
      simulateQ (restrictHonest (hndlHop1HonestW w S ℓ b qStart)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | q'
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, restrictHonest, hndlHop1CastImpl] at hQ ⊢
        rw [OracleComp.isQueryBoundP_query_bind_iff] at hQ
        exact bind_congr fun a => ih a (hQ.2 a)
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, restrictHonest, map_eq_bind_pure_comp,
          Function.comp, bind_assoc, pure_bind] at hQ
        rw [OracleComp.isQueryBoundP_query_bind_iff] at hQ
        have hNotBad : isBadInnerHop1Q q' ≠ true := hQ.1.resolve_right (by omega)
        have hCastQ : hndlHop1CastImpl w S ℓ b qStart (.inr q') =
            restrictHonest (hndlHop1HonestW w S ℓ b qStart) (.inr q') := by
          rcases q' with mp | ((kq | cq) | sm)
          · rfl
          · cases kq with
            | revealDhSecrets => exact absurd rfl hNotBad
            | _ => rfl
          · rfl
          · rfl
        have hHonEq : ∀ a, hndlHop1HonestW w S ℓ b qStart q' a → hop1HonestW w S ℓ q' a := by
          intro a ha
          rcases q' with mp | bq
          · exact ha
          · have hne' : bq ≠ .inl (.inl .revealDhSecrets) :=
              fun h => hNotBad (by subst h; rfl)
            refine ⟨?_, ha.2⟩
            have hEq := hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart hne'
            simpa [ShortAnsAt, hEq] using ha.1
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, hCastQ, restrictHonest, map_eq_bind_pure_comp,
          Function.comp, bind_assoc, pure_bind]
        exact bind_congr fun ⟨a, ha⟩ => by
          have hNext := hQ.2 ⟨a, hHonEq a ha⟩
          simp only [isBadSum, hNotBad] at hNext
          exact ih a hNext

set_option maxHeartbeats 1200000 in
/-- Phase 2 (`handle`) coupling for `hndlHop1Transducer` on all fallthrough queries
(non-`.revealDhSecrets` and not post-corruption non-corr SM queries — including `SM.corr`!). -/
private theorem hndlHop1_stepCoup_else (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let hw0 := hwPos hwWin
    let eW := adapterWireIsoR S ℓ w hw0
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let ws := adapterWire S ℓ
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let honestH := hndlHop1HonestW w S ℓ b qStart
    let wImplFsGuard := wImplFsGuardOf (S := S) (ℓ := ℓ) eW P_sat.handle
    ∀ (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA S ℓ).Domain)
      (snap : RAMSnapshot (numRegs + 8)) (st : P_sat.σ.denote × (ℕ → Bool)),
      m < qTot → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n_h →
      hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW (m + 1) rem snap st →
      gq ≠ .inl (.inl .revealDhSecrets) →
      (∀ i sqL, gq = .inr ⟨i, .inl sqL⟩ → st.2 i = false) →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tH := stepFuel w R_h.tStep R_h.tStepK ws.game gq
      Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8))
            (q : (BhCliGA S ℓ).Range gq × (P_sat.σ.denote × (ℕ → Bool))) =>
          ws.game.decR gq p.1 = q.1 ∧ hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW m rem' p.2 q.2)
        (OptionT.lift (simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none R_h.handleP tH snap (ws.game.encQ gq))))
        (OptionT.lift (simulateQ (restrictHonest honestH) ((wImplFsGuard (.inr gq)).run st))) := by
  intro n_h qDR qTot hw0 eW P_sat R_h ws W honestH wImplFsGuard
    m rem gq snap st hm hpos hlen ⟨hqLe, hrem, hTch, hI, hR, hCorrSync, hCorrGe⟩ hRev hNotRef rem' tH
  let counts := bhKindCounts b qStart qDR
  let nAns := sessionGameAnsBound ℓ qep n_h
  let nIO := sessionIOBound ℓ qep n_h
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n_h
  let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n_h hwWin
    (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
  let ansW_tight := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let pH : RAMProgram (numRegs + 8) := R_h.handleP
  let pH₁ : RAMProgram numRegs := R₁.handleP
  let castImpl := hndlHop1CastImpl w S ℓ b qStart
  obtain ⟨hHonSub, hCastAns, hCastInr, hHonA⟩ :=
    hndlHop1CastImpl_props S ℓ b qStart w hwWin hℓ
  have hHandleLt := hndlHop1Base_handle_halts_canon_flat_lt S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hLastH := hndlHop1Base_handle_last_eq S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hCorrBaseGtHB := hndlHop1Base_corrBase_gt_HB S ℓ qep b qStart qs n_h
  have hFsLe := hndlHop1Base_fsLe S ℓ qep b qStart qs w n hwWin hS hℓ hW
  obtain ⟨_, hStepOK_canon, _⟩ := hndlHop1Base_phaseOKs S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hW_lt : (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwWin.1
  have hnIO_ge_28 : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hRamGe : 1024 * (nIO + 1) ≤ ramTime c1_exec qTot nIO := by
    unfold ramTime ramTimeK ramQueryIOK ramTime0
    have : 1 * (nIO + 1) ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
    omega
  have hCorrAdd : corrBase + qStart = ramTime c1_exec qTot nIO := by
    dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, qDR, nIO] at hCorrBaseGtHB ⊢; omega
  have hCorrBaseGeHB : compNatHB nIO ≤ corrBase := by
    dsimp only [corrBase, hndlHop1CorrBase, c1_exec, qTot, qDR, nIO] at hCorrBaseGtHB ⊢; omega
  have hMulW : 16 * ramTime c1_exec qTot nIO + nIO + 1 ≤
      (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hFitCorrEnd : Fits w (corrBase + qStart) := by
    rw [hCorrAdd]; exact lt_of_le_of_lt (by omega) hW_lt
  have hqSub2 : qStart ≤ 2 ^ (w - 2) := by
    have hPowEq : 4 * 2 ^ (w - 2) = 2 ^ w := by
      have hw2 : 2 ≤ w := le_trans (by decide) hwWin.1
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.add_sub_of_le hw2]
    omega
  have hLawW : LawfulBitCodec W.Domain :=
    lawfulBitCodec_sum (lawful_mPrimG_domain ℓ X25519Pt lawful_x25519Pt) (lawful_bhGADomain S ℓ)
  have hSMemEq : H.w0.S_mem = ramTime c1_exec qTot nIO :=
    hndlHop1Base_sMem_eq S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  have hNE : ShortAnsNonemptyAt W ansW :=
    Computational.Proofs.WordRAM.Link.BankedChainLinkers.shortAnsNonemptyAt_sum
      (shortAnsNonemptyAt_mprim_h ℓ)
      (shortAnsNonemptyAt_hndlBh S ℓ b qStart)
  have hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁ :=
    fun _ _ hSub hm a ha => hm a (hSub ha)
  have hBaseCard : (Finset.range (ramTime c1_exec qTot nIO)).card ≤ H.w0.S_mem := by
    rw [hSMemEq]; simp
  have hBaseMem : memOK (Finset.range (ramTime c1_exec qTot nIO)) :=
    fun a ha => Finset.mem_range.mp ha
  have hCorrTch : ∀ k < qStart, corrBase + k ∈ Finset.range (ramTime c1_exec qTot nIO) :=
    fun k hk => Finset.mem_range.mpr (by omega)
  have hRemUpd : ∀ k, rem' k ≤ counts k := by
    intro k
    by_cases heq : bhQueryKind gq = k
    · subst heq; dsimp only [rem']; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hrem _)
    · dsimp only [rem']; rw [Function.update_of_ne (Ne.symm heq)]; exact hrem k
  have hSliceH_pre : ∀ j < 112, pH[j]? = (hndlHop1FsPrologue (r := numRegs) w qStart corrBase)[j]? := by
    intro j hj
    change (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
      shiftLift8 (r := numRegs) 112 pH₁.dropLast ++
      corrEpilogueCode (r := numRegs) qStart corrBase (112 + (pH₁.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]? = _
    rw [List.getElem?_append_left (by simp [hndlHop1FsPrologue_length]; omega),
      List.getElem?_append_left (by rw [hndlHop1FsPrologue_length]; exact hj)]
  have hSliceH_body : ∀ k < pH₁.length - 1, pH[k + 112]? = (pH₁[k]?).map (shiftLiftInstr8 112) := by
    intro k hk
    change (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
      shiftLift8 (r := numRegs) 112 pH₁.dropLast ++
      corrEpilogueCode (r := numRegs) qStart corrBase (112 + (pH₁.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[k + 112]? = _
    have hL1 : (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
        shiftLift8 (r := numRegs) 112 pH₁.dropLast).length = 112 + (pH₁.length - 1) := by
      simp [hndlHop1FsPrologue_length, RamGadgets.shiftLift8_length]
    rw [List.getElem?_append_left (by omega),
      List.getElem?_append_right (by rw [hndlHop1FsPrologue_length]; omega),
      hndlHop1FsPrologue_length, Nat.add_sub_cancel, shiftLift8, List.getElem?_map]
    congr 1
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt hk]
  have hSliceH_ep : ∀ j < 12, pH[(pH₁.length - 1 + 112) + j]? =
      (corrEpilogueCode (r := numRegs) qStart corrBase (pH₁.length - 1 + 112)
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]? := by
    intro j hj
    change (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
      shiftLift8 (r := numRegs) 112 pH₁.dropLast ++
      corrEpilogueCode (r := numRegs) qStart corrBase (112 + (pH₁.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[(pH₁.length - 1 + 112) + j]? = _
    have hL1 : (hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
        shiftLift8 (r := numRegs) 112 pH₁.dropLast).length = pH₁.length - 1 + 112 := by
      simp [hndlHop1FsPrologue_length, RamGadgets.shiftLift8_length]; omega
    rw [List.getElem?_append_right (by omega), hL1, Nat.add_sub_cancel_left,
      Nat.add_comm 112 (pH₁.length - 1)]
  have hFuelDeltaAll : ∀ gq : (BhCliGA S ℓ).Domain,
      stepFuel w R₁.tStep R₁.tStepK ws.game gq +
        (if bhQueryKind gq = 0 then 5 * (nIO + 1) else nIO + 1) ≤
      stepFuel w R_h.tStep R_h.tStepK ws.game gq := fun gq =>
    stepFuel_add_k_le R₁.tStep (hop1KFuel0 S ℓ b qStart nIO) (hop1KFuel1 nIO)
      (5 * (nIO + 1)) (nIO + 1) (by omega) gq
  have hBaseH := hHandleLt m rem (proj8Lt corrBase snap) st.1 gq hm hpos hrem
    (proj8Lt_touched_lt corrBase snap) hI hR hlen
  obtain ⟨⟨(c₁₀ : RAMCfg numRegs), hLoad10, hRun10⟩, hCan10, hHaltLast10⟩ := hBaseH
  have hnLeIO : n_h ≤ nIO := by dsimp [nIO]; unfold sessionIOBound sessionGameAnsBound; omega
  have hInLtH : 1 + wordsFor w (BitCodec.encode gq).length ≤ corrBase := by
    have := Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w
      (BitCodec.encode gq).length
    dsimp only [compNatHB] at hCorrBaseGeHB; omega
  have hInLtH_pack : (packBits w (BitCodec.encode gq)).length + 1 ≤ corrBase := by
    rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]; omega
  obtain ⟨c_h0, hLH0, hRel0⟩ := ramLoad_of_proj8Lt snap (BitCodec.encode gq) hInLtH hw0 hLoad10
  obtain ⟨hFitLen, _, hc0pc, hc0t, hc0q, hc0regs, hc0mem, hTch0⟩ := ramLoad_eq_some_props hLH0
  have hInTch0 : Finset.range (wordsFor w (BitCodec.encode gq).length + 1) ⊆ c_h0.touched := by
    rw [hTch0, Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]
    exact Finset.subset_union_right
  have hMem0_c : c_h0.data.mem 0 = (BitCodec.encode gq).length := by
    rw [hc0mem]; simp [writeWords]
  have hMemW_c : ∀ j < wordsFor w (BitCodec.encode gq).length,
      c_h0.data.mem (1 + j) = (packBits w (BitCodec.encode gq)).getD j 0 := by
    intro j hj
    rw [hc0mem]
    have hj' : j < (packBits w (BitCodec.encode gq)).length := by
      rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.packBits_length hw0]; exact hj
    simp [writeWords, Nat.add_comm 1 j, hj']
  have hMemCorr0 : ∀ k, c_h0.data.mem (corrBase + k) = snap.data.mem (corrBase + k) := fun k => by
    rw [hc0mem]
    exact Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge _ _ _ _ (by omega)
  have hMemOK0 : memOK c_h0.touched := by
    intro a ha
    rw [hTch0, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact hTch a ha
    · rw [Finset.mem_range] at ha; omega
  have hTch0Sub : c_h0.touched ⊆ Finset.range (ramTime c1_exec qTot nIO) :=
    fun a ha => Finset.mem_range.mpr (hMemOK0 a ha)
  have hFuelDelta := hFuelDeltaAll gq
  have hDispTime : c_h0.time + hndlHop1FsPrologueSteps gq ≤ tH := by
    have hFuelD : stepFuel w R₁.tStep R₁.tStepK ws.game gq +
        (if bhQueryKind gq = 0 then 5 * (nIO + 1) else nIO + 1) ≤ tH := hFuelDelta
    cases gq with
    | inl gInl =>
        dsimp only [hndlHop1FsPrologueSteps]
        have h1 : nIO + 1 ≤ (if bhQueryKind (.inl gInl : (BhCliGA S ℓ).Domain) = 0 then 5 * (nIO + 1) else nIO + 1) := by
          split_ifs <;> omega
        omega
    | inr gInr =>
        dsimp only [hndlHop1FsPrologueSteps]
        have hk0 : bhQueryKind (.inr gInr : (BhCliGA S ℓ).Domain) = 0 := rfl
        rw [hk0] at hFuelD; simp only [↓reduceIte] at hFuelD
        have h5 : 5 * (nIO + 1) ≤ tH := le_trans (Nat.le_add_left _ _) hFuelD
        have hLenLe : (BitCodec.encode (Sum.inr gInr : (BhCliGA S ℓ).Domain)).length ≤ nIO :=
          le_trans hlen hnLeIO
        have hSub : c_h0.time + (4 * (BitCodec.encode (Sum.inr gInr : (BhCliGA S ℓ).Domain)).length + 4506) ≤
            5 * (nIO + 1) :=
          nat_fsProl_sub_le _ _ _ hc0t hLenLe hnIO_ge_28
        exact le_trans hSub h5
  obtain ⟨stepsP, cP, hStepsP, eProl, hMemP, hTchPSub, hTchPLt, hEmbP, hTimeP, hQP, hDispP⟩ :=
    hndlHop1FsPrologue_dispatch hMemMono pH hSliceH_pre hwWin.1 hwWin.2 hqSub2 hFitCorrEnd
      gq hFitLen c_h0 hc0pc (Finset.range (ramTime c1_exec qTot nIO)) hBaseCard hBaseMem
      hTch0Sub hCorrTch hInTch0 hMem0_c hMemW_c hDispTime
  generalize htH_v : tH = tH_v at hFuelDelta hDispTime eProl ⊢
  have hFallP : cP.pc = 112 ∧
      (∀ i P, gq = .inr ⟨i, .inr P⟩ →
        (i < qStart → cP.data.regs s7 = i) ∧ (qStart ≤ i → qStart ≤ cP.data.regs s7)) ∧
      ((∀ i P, gq ≠ .inr ⟨i, .inr P⟩) → qStart ≤ cP.data.regs s7) := by
    rcases gq with (kq | cq) | ⟨i, sq⟩
    · cases kq with
      | revealDhSecrets => exact absurd rfl hRev
      | _ => exact ⟨hDispP.1, (fun _ _ h => nomatch h), fun _ => hDispP.2⟩
    · exact ⟨hDispP.1, (fun _ _ h => nomatch h), fun _ => hDispP.2⟩
    · rcases sq with sqL | P
      · have hNotNZ : ¬ (i < qStart ∧ c_h0.data.mem (corrBase + i) ≠ 0) := by
          rintro ⟨hiLt, hNZ⟩
          rw [hMemCorr0 i] at hNZ
          have hT := (hCorrSync i hiLt).1 hNZ
          exact Bool.noConfusion (hT.symm.trans (hNotRef i sqL rfl))
        simp only [hNotNZ, ↓reduceIte] at hDispP
        exact ⟨hDispP.1, (fun _ _ h => nomatch h), fun _ => hDispP.2⟩
      · refine ⟨hDispP.1, fun i' P' hEq => ?_, fun hNe => absurd rfl (hNe i P)⟩
        cases hEq; exact hDispP.2
  have hS7Lt : cP.data.regs s7 < qStart → ∃ i P, gq = .inr ⟨i, .inr P⟩ ∧ i < qStart ∧ cP.data.regs s7 = i := by
    intro hlt
    rcases gq with (kq | cq) | ⟨i, sq⟩
    · exact absurd (hFallP.2.2 (fun _ _ h => nomatch h)) (by omega)
    · exact absurd (hFallP.2.2 (fun _ _ h => nomatch h)) (by omega)
    · rcases sq with sqL | P
      · exact absurd (hFallP.2.2 (fun _ _ h => nomatch h)) (by omega)
      · by_cases hi : i < qStart
        · exact ⟨i, P, rfl, hi, (hFallP.2.1 i P rfl).1 hi⟩
        · exact absurd ((hFallP.2.1 i P rfl).2 (Nat.le_of_not_lt hi)) (by omega)
  let tH₁ := stepFuel w R₁.tStep R₁.tStepK ws.game gq
  have hT1Le : tH₁ + stepsP + 11 ≤ tH_v := by
    dsimp only [tH₁]
    rcases gq with gInl | ⟨i, sq⟩
    · dsimp only [hndlHop1FsPrologueSteps] at hStepsP
      have h2 : nIO + 1 ≤ (if bhQueryKind (.inl gInl : (BhCliGA S ℓ).Domain) = 0 then 5 * (nIO + 1) else nIO + 1) := by
        split_ifs <;> omega
      omega
    · have hk0 : bhQueryKind (Sum.inr ⟨i, sq⟩ : (BhCliGA S ℓ).Domain) = 0 := rfl
      rw [hk0] at hFuelDelta; simp only [↓reduceIte] at hFuelDelta
      dsimp only [hndlHop1FsPrologueSteps] at hStepsP; omega
  have hTStepEq : R₁.tStep =
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 H.w0.rc.step P_sat.handle := rfl
  have hTStepKEq : R₁.tStepK = [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO] := rfl
  have hStepM := phaseOKG_mono w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A pH₁
    (hFsLe gq hlen) (proj8Lt corrBase snap) (ws.game.encQ gq) P_sat.handle
    (.cons st.1 (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
    (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq (H.w0.InvN m rem'))
    (hStepOK_canon m rem gq (proj8Lt corrBase snap) st.1 hm hpos hrem hlen hI hR)
  rw [← hTStepEq, ← hTStepKEq] at hStepM
  have hCan10_c := hCan10 c₁₀ hLoad10
  change ramRunHaltsAt W w pH₁ tH₁ 1 H.w0.S_mem ansW_tight _ _ tH₁ c₁₀ at hRun10
  change ramCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pH₁ tH₁ ansW_tight tH₁ c₁₀ at hCan10_c
  change ∀ out c_end, some (out, c_end) ∈ supportAnsAt (spec := W) ansW_tight
    (_root_.MainSecurity.ramRunPhase w RAMMacros.none pH₁ tH₁ (proj8Lt corrBase snap) (BitCodec.encode gq)) →
    c_end.pc = pH₁.length - 1 at hHaltLast10
  change PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A pH₁ tH₁ _ _ _ _ _ _ at hStepM
  generalize htH1_v : tH₁ = tH1_v at hT1Le hRun10 hCan10_c hHaltLast10 hStepM
  have hNoBadPhase := hndlHop1_handle_noBad_evalRAMPhase S ℓ b qStart w hwWin hℓ hStepM hRev
  have hNoBadRun := isQueryBoundP_zero_ramRunWithin_of_evalRAMPhase hLoad10 hNoBadPhase
  have hq10 : c₁₀.queries = 0 := (ramLoad_eq_some_props hLoad10).2.2.2.2.1
  have hAnsEq : ∀ q : W.Domain, ¬ (isBadInnerHop1Q q = true) → ansW_tight q = ansW q := by
    intro q hnb
    rcases q with mp | bq
    · rfl
    · have hne : bq ≠ .inl (.inl .revealDhSecrets) := fun h => hnb (by subst h; rfl)
      dsimp only [ansW_tight, ansW, ansBudgetSum]
      exact (hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart hne).symm
  have hCanQ : ∀ rawLen bs, hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq) rawLen bs →
      ∃ q : W.Domain, bs = BitCodec.encode q := by
    rintro rawLen bs ⟨bq, _, _, _, rfl⟩; exact ⟨.inr bq, rfl⟩
  obtain ⟨hRun10_h, hCan10_h⟩ := ramRunHaltsAt_congr_ansBudget_oneQuery hLawW hAnsEq hCanQ
    tH1_v hq10 hRun10 hCan10_c hNoBadRun
  have hHaltLast10_h : ∀ out c_end,
      some (out, c_end) ∈ supportAnsAt (spec := W) ansW
        (ramRunWithin (spec := W) w RAMMacros.none pH₁ tH1_v tH1_v c₁₀) →
      c_end.pc = pH₁.length - 1 := by
    intro out c_end ho
    have hSub := ramRunWithin_supportAnsAt_subset_of_canon hLawW
      (ans₁ := ansW_tight) (ans₂ := ansW)
      (fun rawLen bs ⟨_, hNb⟩ q hDec => hAnsEq q (hNb q hDec))
      (fun rawLen bs ⟨hQ, _⟩ => hCanQ rawLen bs hQ)
      hCan10_h hRun10_h (some (out, c_end)) ho
    apply hHaltLast10
    unfold _root_.MainSecurity.ramRunPhase
    have hL10 : _root_.MainSecurity.ramLoad w (proj8Lt corrBase snap) (BitCodec.encode gq) = some c₁₀ := hLoad10
    rw [hL10]; exact hSub
  have hMem10_0 : ∀ a, corrBase ≤ a → c₁₀.data.mem a = 0 := by
    intro a ha
    have hm' := (ramLoad_eq_some_props hLoad10).2.2.2.2.2.2.1
    rw [hm']
    exact (Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge _ _ _ _ (by omega)).trans
      (by dsimp only [proj8Lt, proj8LtData]; simp [show ¬ a < corrBase by omega])
  have hRun10_m := ramRunHaltsAt_preserves_mem_ge hMem10_0 hRun10_h
  let hiTchP : Finset ℕ := cP.touched.filter (corrBase ≤ ·)
  have hHiTchP : ∀ a ∈ hiTchP, corrBase ≤ a ∧ a < corrBase + qStart := fun a ha =>
    ⟨(Finset.mem_filter.mp ha).2, hCorrAdd ▸ hMemMono _ _ hTchPSub hBaseMem a (Finset.mem_filter.mp ha).1⟩
  have hRel112 : CfgLiftLtRel corrBase 112 stepsP cP.data.regs cP.data.mem hiTchP cP c₁₀ := by
    refine ⟨by have h0 := hRel0.1; omega,
      fun j => (hEmbP j).trans (hRel0.2.1 j), fun _ _ => rfl,
      fun a ha => (congrFun hMemP a).trans (hRel0.2.2.2.1 a ha), fun _ _ => rfl,
      by rw [hTimeP, hRel0.2.2.2.2.2.1]; omega, hQP.trans hRel0.2.2.2.2.2.2.1, ?_⟩
    ext a; simp only [Finset.mem_union, hiTchP, Finset.mem_filter]
    by_cases hlt : a < corrBase
    · have hNotGe : ¬ corrBase ≤ a := by omega
      simp only [hNotGe, and_false, or_false]
      rw [hTchPLt a hlt, hRel0.2.2.2.2.2.2.2, Finset.mem_union, Finset.mem_filter]
      simp [hNotGe]
    · have hGe : corrBase ≤ a := Nat.le_of_not_lt hlt
      have hNotIn10 : a ∉ c₁₀.touched := by
        intro hmem
        have h10T := (ramLoad_eq_some_props hLoad10).2.2.2.2.2.2.2
        rw [h10T, Finset.mem_union] at hmem
        rcases hmem with hmem | hmem
        · exact absurd (proj8Lt_touched_lt corrBase snap a hmem) hlt
        · rw [Finset.mem_range] at hmem; omega
      simp [hGe, hNotIn10]
  have hNonEmpty : cP.data.regs s7 < qStart → ∀ out snap₀,
      ((out.length ≤ nAns ∧
        BitCodec.encode gq ++ out =
          BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
        ∃ s', H.w0.InvN m rem' snap₀ s' ∧ H.w0.Reach m s') ∧
        ∀ a, corrBase ≤ a → snap₀.data.mem a = 0) → 0 < out.length := by
    intro hlt out _ ⟨⟨_, hEnc, _⟩, _⟩
    obtain ⟨i, P, rfl, _, _⟩ := hS7Lt hlt
    exact (out_head_eq_isSome_of_encEq i P out hEnc).1
  have hShiftH_all := ramRun_dropLast_epilogue_lt (P := honestH) (fuel' := tH_v - stepsP)
    hw0 (lt_of_lt_of_le (by decide) hPow64) hFitCorrEnd (by omega)
    hLastH hSliceH_body hSliceH_ep hT1Le hNE hHonSub hHiTchP hNonEmpty
    (by omega) hRel112 hRun10_m hCan10_h hHaltLast10_h
  let snapFnH : List Bool → RAMSnapshot numRegs → RAMSnapshot (numRegs + 8) :=
    corrEpilogueSnap corrBase qStart (cP.data.regs s7) cP.data.regs cP.data.mem hiTchP
  have hShiftH := evalRAMPhase_of_ramRunWithin_lt_restrictHonest hHonSub hLH0 hLoad10
    (by omega : stepsP ≤ tH_v) eProl hRun10_m snapFnH hShiftH_all.2.2
  have hCoupR1 := phaseOKG_coup w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A pH₁ tH1_v
    (proj8Lt corrBase snap) (ws.game.encQ gq) P_sat.handle
    (.cons st.1 (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
    (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq (H.w0.InvN m rem'))
    hStepM (castImpl ∘ₛ eW.impl) hCastAns
  rw [Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport eW w RAMMacros.none pH₁ tH1_v (proj8Lt corrBase snap)
      (ws.game.encQ gq)] at hCoupR1
  have hPhaseCastEq :
      simulateQ castImpl
        (evalRAMPhase (spec := W) w RAMMacros.none pH₁ tH1_v (proj8Lt corrBase snap) (ws.game.encQ gq)) =
      simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none pH₁ tH1_v (proj8Lt corrBase snap) (ws.game.encQ gq)) :=
    hndlHop1_castImpl_eq_restrictHonest S ℓ b qStart w _ hNoBadPhase
  have hWireCastEq := hndlHop1_handle_castImpl_eq S ℓ b qStart w hwWin hℓ st gq hRev
  rw [hPhaseCastEq, id_map, hWireCastEq, QueryImpl.simulateQ_compose] at hCoupR1
  have hSupp10 := ramPhaseHaltsStepAt_support_restrictHonest hHonSub ⟨c₁₀, hLoad10, hRun10_m⟩
  let updCorr (r : (BhCliGA S ℓ).Range gq) : ℕ → Bool :=
    match gq, r with
    | .inr ⟨i, .inr _⟩, r => if r.isSome then Function.update st.2 i true else st.2
    | _, _ => st.2
  have hRS := H.ok.2.2.2.2.2.2.2.2.1 m st.1 hm hR gq hlen
  have hSmGe_opt : ∀ i P, gq = .inr ⟨i, .inr P⟩ → qStart ≤ i →
      (fun (v : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × P_sat.σ.denote) =>
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec (.inr ⟨i, .inr P⟩) v.1, v.2)) <$>
        simulateQ eW.impl
          (wireEval P_sat.handle
            (.cons st.1 (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) =
      pure (none, st.1) := by
    intro i P hEqG hiGe
    subst hEqG
    have h := pSat_handle_smGe_eq S ℓ b qStart w hw0 hqSub2 st.1 i hiGe (.inr P)
    dsimp only [Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl, StateT.run_mk] at h
    rwa [simulateQ_map] at h
  have hRHS_w : ((wImplFsGuard (.inr gq)).run st) =
      (fun (v : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × P_sat.σ.denote) =>
        let r := (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1
        (r, (v.2, updCorr r))) <$>
        simulateQ eW.impl
          (wireEval P_sat.handle
            (.cons st.1 (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
    have h1 : ((wImplFsGuard (.inr gq)).run st) =
        (fun p => (p.1, (p.2, updCorr p.1))) <$>
          simulateQ eW.impl
            ((Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl P_sat.handle
              (.inr gq)).run st.1) := by
      cases gq with
      | inl t =>
          dsimp only [wImplFsGuard, wImplFsGuardOf, updCorr, StateT.run_mk]
          simp [map_eq_bind_pure_comp]
      | inr sm =>
          rcases sm with ⟨i, sqL | P⟩
          · have hF : st.2 i = false := hNotRef i sqL rfl
            dsimp only [wImplFsGuard, wImplFsGuardOf, updCorr, StateT.run_mk]
            simp [hF, map_eq_bind_pure_comp]
          · dsimp only [wImplFsGuard, wImplFsGuardOf, updCorr, StateT.run_mk]
            simp [map_eq_bind_pure_comp]
    rw [h1]
    dsimp only [Computational.Proofs.WordRAM.Compile.Simulation.wireHandlerImpl, StateT.run_mk]
    rw [simulateQ_map, Functor.map_map]
  generalize hoa_w : wireEval P_sat.handle
    (.cons st.1 (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) = oa_w
    at hCoupR1 hWireCastEq hRS hSmGe_opt hRHS_w
  have hStepReach : ∀ (z : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × P_sat.σ.denote),
      z ∈ support (simulateQ (restrictHonest honestH) (simulateQ eW.impl oa_w)) →
      H.w0.Reach m z.2 := fun z hz =>
    gsupp_reach_of_simEq (impl₁ := castImpl ∘ₛ eW.impl) (impl₂ := restrictHonest honestH ∘ₛ eW.impl)
      (P := fun v => H.w0.Reach m v.2) hCastAns hWireCastEq hRS z
      (by rwa [QueryImpl.simulateQ_compose])
  have hCoupR2 := coup_with_both_supp
    (Q₂ := fun (z : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × P_sat.σ.denote) =>
      H.w0.Reach m z.2 ∧
      z ∈ support (simulateQ (restrictHonest honestH) (simulateQ eW.impl oa_w)))
    hCoupR1 (fun z hz => hSupp10 z hz) (fun z hz => ⟨hStepReach z hz, hz⟩)
  have hMapped := hCoupR2.map
    (R' := fun (p : List Bool × RAMSnapshot (numRegs + 8))
        (q : (BhCliGA S ℓ).Range gq × (P_sat.σ.denote × (ℕ → Bool))) =>
      ws.game.decR gq p.1 = q.1 ∧ hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW m rem' p.2 q.2)
    (f := fun (p : List Bool × RAMSnapshot numRegs) => (p.1, snapFnH p.1 p.2))
    (g := fun (v : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × P_sat.σ.denote) =>
      let r := (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1
      (r, (v.2, updCorr r)))
    (fun (a : List Bool × RAMSnapshot numRegs)
        (q₀ : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × P_sat.σ.denote)
        ⟨⟨_, hRdec, _, hInvM⟩, ⟨hT0, ⟨⟨_, hEnc, _⟩, hM0⟩⟩, ⟨hR0, hBSupp⟩⟩ => by
      have hProjEq : proj8Lt corrBase (snapFnH a.1 a.2) = a.2 :=
        proj8Lt_corrEpilogueSnap _ _ _ (fun x hx => (hHiTchP x hx).1) a.1 a.2 hM0 hT0
      have hTchNew : ∀ x ∈ (snapFnH a.1 a.2).touched, x < ramTime c1_exec qTot nIO := by
        intro x hx
        dsimp only [snapFnH, corrEpilogueSnap, corrEpilogueTouched] at hx
        split_ifs at hx with hcond
        · rw [Finset.mem_insert, Finset.mem_union] at hx
          rcases hx with rfl | hx | hx
          · omega
          · have := hT0 x hx; omega
          · have := (hHiTchP x hx).2; omega
        · rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · have := hT0 x hx; omega
          · have := (hHiTchP x hx).2; omega
      have hCorrSyncAndGe :
          (∀ k < qStart, ((snapFnH a.1 a.2).data.mem (corrBase + k) ≠ 0) ↔
            updCorr ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq q₀.1) k = true) ∧
          (∀ k, qStart ≤ k → updCorr ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq q₀.1) k = false) := by
        have hMemAt : ∀ k, (snapFnH a.1 a.2).data.mem (corrBase + k) =
            if cP.data.regs s7 < qStart ∧ a.1.getD 0 false = true ∧ corrBase + k = corrBase + cP.data.regs s7
            then 1 else snap.data.mem (corrBase + k) := fun k => by
          dsimp only [snapFnH, corrEpilogueSnap, corrEpilogueMem]
          simp only [show ¬ corrBase + k < corrBase by omega, ↓reduceIte]
          rw [congrFun hMemP (corrBase + k), hMemCorr0 k]
        cases gq with
        | inl t =>
            have hGeS7 : qStart ≤ cP.data.regs s7 := hFallP.2.2 (fun _ _ h => nomatch h)
            refine ⟨fun k hk => ?_, fun k hk => hCorrGe k hk⟩
            rw [hMemAt k]
            simp only [show ¬ (cP.data.regs s7 < qStart ∧ a.1.getD 0 false = true ∧
              corrBase + k = corrBase + cP.data.regs s7) by omega, ↓reduceIte]
            exact hCorrSync k hk
        | inr sm =>
            rcases sm with ⟨i, sqL | P⟩
            · have hGeS7 : qStart ≤ cP.data.regs s7 := hFallP.2.2 (fun _ _ h => nomatch h)
              refine ⟨fun k hk => ?_, fun k hk => hCorrGe k hk⟩
              rw [hMemAt k]
              simp only [show ¬ (cP.data.regs s7 < qStart ∧ a.1.getD 0 false = true ∧
                corrBase + k = corrBase + cP.data.regs s7) by omega, ↓reduceIte]
              exact hCorrSync k hk
            · by_cases hi : i < qStart
              · have hs7Eq : cP.data.regs s7 = i := (hFallP.2.1 i P rfl).1 hi
                have hHead : a.1.getD 0 false =
                    ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec (.inr ⟨i, .inr P⟩) q₀.1).isSome := by
                  rw [(out_head_eq_isSome_of_encEq i P a.1 hEnc).2, hRdec]
                dsimp only [updCorr]
                refine ⟨fun k hk => ?_, fun k hk => ?_⟩
                · rw [hMemAt k, hs7Eq, hHead]
                  by_cases hIs :
                      ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec (.inr ⟨i, .inr P⟩) q₀.1).isSome = true
                  · simp only [hIs, ↓reduceIte]
                    by_cases hki : k = i
                    · subst hki; simp [hi]
                    · simp only [show ¬ (i < qStart ∧ True ∧ corrBase + k = corrBase + i) by omega,
                        ↓reduceIte, Function.update_of_ne hki]
                      exact hCorrSync k hk
                  · simp only [hIs, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
                    exact hCorrSync k hk
                · split_ifs
                  · rw [Function.update_of_ne (by omega)]; exact hCorrGe k hk
                  · exact hCorrGe k hk
              · have hiGe : qStart ≤ i := Nat.le_of_not_lt hi
                have hGeS7 : qStart ≤ cP.data.regs s7 := (hFallP.2.1 i P rfl).2 hiGe
                have hNone : (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec (.inr ⟨i, .inr P⟩) q₀.1 = none :=
                  mem_support_map_eq_fst_of_pure (restrictHonest honestH)
                    (fun v => ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec (.inr ⟨i, .inr P⟩) v.1, v.2))
                    (simulateQ eW.impl oa_w) none st.1 (hSmGe_opt i P rfl hiGe) hBSupp
                dsimp only [updCorr]
                rw [hNone]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                refine ⟨fun k hk => ?_, fun k hk => hCorrGe k hk⟩
                rw [hMemAt k]
                simp only [show ¬ (cP.data.regs s7 < qStart ∧ a.1.getD 0 false = true ∧
                  corrBase + k = corrBase + cP.data.regs s7) by omega, ↓reduceIte]
                exact hCorrSync k hk
      exact ⟨hRdec, Nat.le_of_succ_le hqLe, hRemUpd, hTchNew,
        by change H.w0.InvN m rem' (proj8Lt corrBase (snapFnH a.1 a.2)) q₀.2; rw [hProjEq]; exact hInvM,
        hR0, hCorrSyncAndGe.1, hCorrSyncAndGe.2⟩)
  have hShiftH' :
      (fun (p : List Bool × RAMSnapshot numRegs) => (p.1, snapFnH p.1 p.2)) <$>
        simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none pH₁ tH1_v (proj8Lt corrBase snap)
            (ws.game.encQ gq)) =
      simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none pH tH_v snap (ws.game.encQ gq)) :=
    hShiftH.symm
  have hLMap : (fun (p : List Bool × RAMSnapshot numRegs) => (p.1, snapFnH p.1 p.2)) <$>
        OptionT.lift (simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none pH₁ tH1_v (proj8Lt corrBase snap)
            (ws.game.encQ gq))) =
      OptionT.lift (simulateQ (restrictHonest honestH)
        (evalRAMPhase (spec := W) w RAMMacros.none pH tH_v snap
          (ws.game.encQ gq))) :=
    (optionT_map_lift _ _).trans (congrArg OptionT.lift hShiftH')
  have hRMap : (fun (v : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × P_sat.σ.denote) =>
        let r := (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1
        (r, (v.2, updCorr r))) <$>
        OptionT.lift (simulateQ (restrictHonest honestH) (simulateQ eW.impl oa_w)) =
      OptionT.lift (simulateQ (restrictHonest honestH) ((wImplFsGuard (.inr gq)).run st)) := by
    refine (optionT_map_lift _ _).trans (congrArg OptionT.lift ?_)
    rw [hRHS_w, simulateQ_map]
  rw [hLMap, hRMap] at hMapped
  exact hMapped

/-- Phase 2 (`handle`) coupling for `hndlHop1Transducer` across all queries. -/
private theorem hndlHop1_stepCoup (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let hw0 := hwPos hwWin
    let eW := adapterWireIsoR S ℓ w hw0
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let ws := adapterWire S ℓ
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let honestH := hndlHop1HonestW w S ℓ b qStart
    let wImplFsGuard := wImplFsGuardOf (S := S) (ℓ := ℓ) eW P_sat.handle
    ∀ (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA S ℓ).Domain)
      (snap : RAMSnapshot (numRegs + 8)) (st : P_sat.σ.denote × (ℕ → Bool)),
      m < qTot → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n_h →
      hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW (m + 1) rem snap st →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tH := stepFuel w R_h.tStep R_h.tStepK ws.game gq
      Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8))
            (q : (BhCliGA S ℓ).Range gq × (P_sat.σ.denote × (ℕ → Bool))) =>
          ws.game.decR gq p.1 = q.1 ∧ hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW m rem' p.2 q.2)
        (OptionT.lift (simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none R_h.handleP tH snap (ws.game.encQ gq))))
        (OptionT.lift (simulateQ (restrictHonest honestH) ((wImplFsGuard (.inr gq)).run st))) := by
  intro n_h qDR qTot hw0 eW P_sat R_h ws W honestH wImplFsGuard m rem gq snap st hm hpos hlen hInv
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · exact hndlHop1_stepCoup_special S ℓ qep b qStart qs w n hwWin hS hℓ hW
      m rem gq snap st hm hpos hlen hInv (Or.inl hRev)
  · by_cases hRef : ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ st.2 i = true
    · exact hndlHop1_stepCoup_special S ℓ qep b qStart qs w n hwWin hS hℓ hW
        m rem gq snap st hm hpos hlen hInv (Or.inr hRef)
    · refine hndlHop1_stepCoup_else S ℓ qep b qStart qs w n hwWin hS hℓ hW
        m rem gq snap st hm hpos hlen hInv hRev ?_
      intro i sqL hEq
      cases hB : st.2 i
      · rfl
      · exact absurd ⟨i, sqL, hEq, hB⟩ hRef

/-- Honest `BhG` coupling (`deqOnAnsPred (hndlBhGoodAns ...)`) between
`cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)` and `hndlHop1Transducer.evalKernel A`. -/
private theorem hndlHop1_coupling_closed (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let ws := adapterWire S ℓ
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      AllQueriesFit n_h (cliGameAdversaryReassoc A) →
      IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr _ => true) = true) qTot ∧
      (∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
        (counts k)) ∧
      ∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)
          (cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A))
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (R_h.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro n_h qDR qTot counts R_h ws A hA hFitA
  obtain ⟨hQTotA_l, hKindA_l⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA
  have hQTotA : IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr _ => true) = true) qTot :=
    isQueryBoundP_mono_pred hQTotA_l (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl
  have hKindA : ∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
      (counts k) := fun k =>
    isQueryBoundP_mono_pred (hKindA_l k) (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl
  refine ⟨hQTotA, hKindA, fun X hP => ?_⟩
  intro MP
  let nIO := sessionIOBound ℓ qep n_h
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let hw0 := hwPos hwWin
  let eW := adapterWireIsoR S ℓ w hw0
  let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
  let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
  let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
  let honestH := hndlHop1HonestW w S ℓ b qStart
  let pI : RAMProgram (numRegs + 8) := R_h.initP
  let pH : RAMProgram (numRegs + 8) := R_h.handleP
  let pF : RAMProgram (numRegs + 8) := R_h.finishP
  let tI₁ : ℕ := Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 H.w0.rc.init P_sat.init
  let tF₁ : ℕ := Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 H.w0.rc.fin P_sat.finish
  have hW_lt : (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
  have hqSub2 : qStart ≤ 2 ^ (w - 2) := by
    have hqLe : qStart ≤ ramTime c1_exec qTot nIO := by
      unfold ramTime ramTimeK ramQueryIOK ramTime0
      have : qStart ≤ qTot + 1 := by dsimp [qTot]; omega
      have : (qTot + 1) * 1 ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
      omega
    have hPowEq : 4 * 2 ^ (w - 2) = 2 ^ w := by
      have hw2 : 2 ≤ w := le_trans (by decide) hwWin.1
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.add_sub_of_le hw2]
    have hMul : 16 * ramTime c1_exec qTot nIO + nIO + 1 ≤
        (16 * ramTime c1_exec qTot nIO + nIO + 1) * (w + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hHonestEq :
      simulateQ (restrictHonest honestH)
        (P_sat.eval (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()) =
      simulateQ (restrictHonest honestH)
        (R_h.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot) := by
    let wImplFsGuard := wImplFsGuardOf (S := S) (ℓ := ℓ) eW P_sat.handle
    have hPSatAsWireRed :
        P_sat.eval (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) () =
          Computational.Proofs.WordRAM.Compile.Simulation.wireRed
            ((fun p => (p.1, (p.2, fun _ => false))) <$>
              simulateQ eW.impl (wireEval P_sat.init (.cons () .nil)))
            wImplFsGuard
            (fun st bOut => simulateQ eW.impl (wireEval P_sat.finish (.cons st.1 (.cons bOut .nil))))
            (fun _ => cliGameAdversaryReassoc A) := by
      rw [← Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_wireRedR P_sat,
        cliGameAdversaryReassoc_guardPostCorrCli, ← adapterWireIsoR_impl_eq_wireBridge S ℓ w hw0]
      simp only [Computational.Proofs.WordRAM.Compile.Simulation.wireRedR,
        Computational.Proofs.WordRAM.Compile.Simulation.wireRed, simulateQ_bind,
        guardPostCorrBh, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
      refine bind_congr fun p => ?_
      rw [simulateQ_wireHandler_guardPostCorrBh_eq eW P_sat.handle]
      simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
      rfl
    let InvC := hndlHop1InvC S ℓ qep b qStart qs w n hwWin hS hℓ hW
    have hInitCoup := hndlHop1_initCoup S ℓ qep b qStart qs w n hwWin hS hℓ hW
    have hStepCoup := hndlHop1_stepCoup S ℓ qep b qStart qs w n hwWin hS hℓ hW
    have hFinCoup := hndlHop1_finCoup S ℓ qep b qStart qs w n hwWin hS hℓ hW
    -- Handle loop coupling
    have hLoopCoup : ∀ (oa : OracleComp (unifSpec + BhCliG S ℓ) Bool) (m : ℕ) (rem : Fin 2 → ℕ)
        (snap : RAMSnapshot (numRegs + 8)) (st : P_sat.σ.denote × (ℕ → Bool)),
        IsQueryBoundP oa (fun t => (match t with | .inl _ => false | .inr _ => true) = true) m →
        (∀ k : Fin 2, IsQueryBoundP oa
          (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
          (rem k)) →
        AllQueriesFit n_h oa →
        InvC m rem snap st →
        Coup (fun (p : Bool × RAMSnapshot (numRegs + 8)) (q : Bool × (P_sat.σ.denote × (ℕ → Bool))) =>
            p.1 = q.1 ∧ ∃ m' rem', InvC m' rem' p.2 q.2)
          (OptionT.lift (simulateQ (restrictHonest honestH)
            (_root_.MainSecurity.runRAMHandleLoop (W_chal := W) w RAMMacros.none pH
              (stepFuel w R_h.tStep R_h.tStepK ws.game) ws.game ws.cAOut oa m snap)))
          (OptionT.lift (simulateQ (restrictHonest honestH) ((simulateQ wImplFsGuard oa).run st))) := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure b =>
          intro m rem snap st _ _ _ hInv
          simp only [Computational.Proofs.WordRAM.Compile.Simulation.runRAMHandleLoop_pure,
            simulateQ_pure, StateT.run_pure]
          exact Coup.pure ⟨rfl, m, rem, hInv⟩
      | query_bind q mx ih =>
          intro m rem snap st hQ hK hF hInv
          rcases q with u | gq
          · rw [Computational.Proofs.WordRAM.Compile.Simulation.runRAMHandleLoop_inl]
            rw [isQueryBoundP_query_bind_iff] at hQ
            have hK' : ∀ a (k : Fin 2), IsQueryBoundP (mx a)
                (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
                (rem k) := fun a k => by
              have hk := hK k; rw [isQueryBoundP_query_bind_iff] at hk; exact hk.2 a
            have hF' : ∀ a, AllQueriesFit n_h (mx a) := by
              rw [AllQueriesFit, OracleComp.construct_query_bind] at hF
              exact hF
            simp only [simulateQ_bind, simulateQ_spec_q, StateT.run_bind,
              wImplFsGuard, restrictHonest, OptionT.lift_bind]
            exact (Coup.refl _).bind fun a b hab => by
              subst hab; exact ih a m rem snap st (hQ.2 a) (hK' a) (hF' a) hInv
          · rw [isQueryBoundP_query_bind_iff] at hQ
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hQ; omega⟩
            have hpos : 0 < rem (bhQueryKind gq) := by
              have hk := hK (bhQueryKind gq); rw [isQueryBoundP_query_bind_iff] at hk
              simp at hk; omega
            rw [AllQueriesFit, OracleComp.construct_query_bind] at hF
            have hlen : (BitCodec.encode gq).length ≤ n_h := hF.1
            have hF' : ∀ a, AllQueriesFit n_h (mx a) := hF.2
            have hK' : ∀ a (k : Fin 2), IsQueryBoundP (mx a)
                (fun t => (match t with | .inl _ => false | .inr gq' => decide (bhQueryKind gq' = k)) = true)
                (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k) := fun a k => by
              have hk := hK k; rw [isQueryBoundP_query_bind_iff] at hk
              by_cases heq : bhQueryKind gq = k
              · subst heq; rw [Function.update_self]; simpa using hk.2 a
              · rw [Function.update_of_ne (Ne.symm heq)]; simpa [heq] using hk.2 a
            rw [Computational.Proofs.WordRAM.Compile.Simulation.runRAMHandleLoop_inr]
            simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, OptionT.lift_bind]
            have hhm : m' < qTot := by have := hInv.1; omega
            refine (hStepCoup m' rem gq snap st hhm hpos hlen hInv).bind fun p q hpq => ?_
            rw [hpq.1]
            exact ih q.1 m' _ p.2 q.2 (by simpa using hQ.2 q.1) (hK' q.1) (hF' q.1) hpq.2
    have hWholeCoup :
        Coup (· = ·)
          (OptionT.lift (simulateQ (restrictHonest honestH)
            (R_h.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)))
          (OptionT.lift (simulateQ (restrictHonest honestH)
            (P_sat.eval (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()))) := by
      rw [hPSatAsWireRed]
      change Coup (· = ·)
        (OptionT.lift (simulateQ (restrictHonest honestH)
          (evalRAMPhase (spec := W) w RAMMacros.none pI tI₁
              (RAMSnapshot.empty (numRegs + 8)) (ws.cIn.encode ()) >>= fun p₀ =>
            _root_.MainSecurity.runRAMHandleLoop (W_chal := W) w RAMMacros.none pH
              (stepFuel w R_h.tStep R_h.tStepK ws.game) ws.game ws.cAOut
              (cliGameAdversaryReassoc A) qTot p₀.2 >>= fun p₁ =>
            evalRAMPhase (spec := W) w RAMMacros.none pF tF₁ p₁.2
              (ws.cAOut.encode p₁.1) >>= fun p₂ =>
            pure (ws.cOut.decodeOut p₂.1)))) _
      simp only [Computational.Proofs.WordRAM.Compile.Simulation.wireRed, simulateQ_bind,
        OptionT.lift_bind]
      refine hInitCoup.bind fun p₀ q₀ hp₀ => ?_
      refine (hLoopCoup (cliGameAdversaryReassoc A) qTot counts p₀.2 q₀.2
        hQTotA hKindA hFitA hp₀.2).bind fun p₁ q₁ hp₁ => ?_
      rw [hp₁.1]
      obtain ⟨m₁, rem₁, hInv₁⟩ := hp₁.2
      have hFinB := hFinCoup m₁ rem₁ p₁.2 q₁.2 q₁.1 hInv₁
      simp only [simulateQ_pure, OptionT.lift_pure]
      rw [← bind_pure (OptionT.lift (simulateQ (restrictHonest honestH)
        (simulateQ eW.impl (wireEval P_sat.finish (.cons q₁.2.1 (.cons q₁.1 .nil))))))]
      exact hFinB.bind fun p₂ o ho => Coup.pure ho
    exact (Computational.Proofs.WordRAM.Compile.Simulation.optionT_lift_inj false hWholeCoup.eq).symm
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hTreeEq := eqOnAnsPred_simMPrimAdv_of_restrictHonest_hndl S ℓ b qStart
    (modelPrims X realPEParams) hP hSpqr hHonestEq
  have hEval := simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq S ℓ b hw0 hqSub2 MP (guardPostCorrCli A)
  exact (congrArg (simulateQ (restrictAnsPred (hndlBhGoodAns w S ℓ b qStart))) hEval).symm.trans hTreeEq

/-- **Public Stage-1 HNDL Hop-1 Phase & Coupling Bundle (`hndlHop1_flatStage1_bundle`):**
direct HNDL companion to `FlatCliModelInstBank3.cliHop1_flatStage1_bundle` for `hndlHop1Transducer`,
exposing:
* `R_h.r ≤ 256`, `relocTransducer1BitsTight R_h ≤ 129_000_000`, phase length caps `340 / 91390 / 114`;
* `R_h.tInit + ∑ k, counts k * hndlHop1StepMax ... k + R_h.tFin ≤ ramTime c1_exec qTot nIO` and
  `stepFuel ≤ hndlHop1StepMax ... (bhQueryKind gq)`;
* Per-phase `RAMPhaseHaltsStepAt` (`qInit = 0, qStep = 1, qFin = 0`, `out.length ≤ nAns` on
  `handleP`!) + `RAMPhaseCanonQueriesWhere` (`hop1OnlyBhQBufOK` on `initP`/`finishP` and
  kind-preserving `hop1KindMatchQBufOK` on `handleP`) at `hndlBhAnsBudget`;
* Adversary per-kind query counts and honest `BhG` coupling `deqOnAnsPred (hndlBhGoodAns ...)`
  against `cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)`. -/
theorem hndlHop1_flatStage1_bundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n_h
    let nIO := sessionIOBound ℓ qep n_h
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let stepMax := hndlHop1StepMax w S ℓ b qStart nIO
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
    let ws := adapterWire S ℓ
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
    R_h.r ≤ 256 ∧
    relocTransducer1BitsTight R_h ≤ 129000000 ∧
    R_h.initP.length ≤ 340 ∧
    R_h.handleP.length ≤ 91390 ∧
    R_h.finishP.length ≤ 114 ∧
    R_h.tInit + (∑ k : Fin 2, counts k * stepMax k) + R_h.tFin ≤ ramTime c1_exec qTot nIO ∧
    (∀ gq : (BhCliGA S ℓ).Domain,
      (BitCodec.encode gq).length ≤ n_h →
      stepFuel w R_h.tStep R_h.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) ∧
    (∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R_h.r → Prop),
      (RAMPhaseHaltsStepAt W w R_h.initP R_h.tInit 0 H.w0.S_mem ansW memOK
        (fun _ snap₀ => InvL qTot counts snap₀)
        (RAMSnapshot.empty R_h.r) (BitCodec.encode ()) ∧
       RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.initP R_h.tInit ansW
        (RAMSnapshot.empty R_h.r) (BitCodec.encode ())) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (gq : (BhCliGA S ℓ).Domain),
        InvL (m + 1) rem snap →
        0 < rem (bhQueryKind gq) →
        (BitCodec.encode gq).length ≤ n_h →
        let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
        let tH := stepFuel w R_h.tStep R_h.tStepK ws.game gq
        RAMPhaseHaltsStepAt W w R_h.handleP tH 1 H.w0.S_mem ansW memOK
          (fun out snap' =>
            out.length ≤ nAns ∧
            BitCodec.encode gq ++ out =
              BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
            InvL m rem' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
          R_h.handleP tH ansW snap (BitCodec.encode gq)) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (bOut : Bool),
        InvL m rem snap →
        RAMPhaseHaltsStepAt W w R_h.finishP R_h.tFin 0 H.w0.S_mem ansW memOK
          (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
          snap (BitCodec.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.finishP R_h.tFin ansW
          snap (BitCodec.encode bOut))) ∧
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      AllQueriesFit n_h (cliGameAdversaryReassoc A) →
      IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr _ => true) = true) qTot ∧
      (∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
        (counts k)) ∧
      ∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)
          (cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A))
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (R_h.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  obtain ⟨hrH, hRelocH, hLI, hLH, hLF, hTimeH, hStepLe⟩ :=
    hndlHop1Transducer_static_bounds S ℓ qep b qStart qs w (hndlCliWireBound S b qStart n) hwWin hS hℓ hW
  exact ⟨hrH, hRelocH, hLI, hLH, hLF, hTimeH, hStepLe,
    ⟨hndlHop1InvL S ℓ qep b qStart qs w n hwWin hS hℓ hW,
      hndlHop1_phases_closed S ℓ qep b qStart qs w n hwWin hS hℓ hW⟩,
    hndlHop1_coupling_closed S ℓ qep b qStart qs w n hwWin hS hℓ hW⟩

end Stage1Bundle

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap
