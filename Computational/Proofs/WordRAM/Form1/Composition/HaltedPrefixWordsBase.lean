/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted in public signatures
public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import OpQTbl, SampQTbl, TEmbed, liftC, withOpQ in public signatures
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import WireQDom in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile -- proof-setup: allow-public-import ExtCodeC, compileComp in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueriesIn in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed -- proof-setup: allow-public-import PhaseCode, compilePhase in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import DesSerOKG in public signatures
public import Computational.Proofs.WordRAM.Compile.ExprCompile -- proof-setup: allow-public-import ExtCode in public signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import QueryCode, SampCode in public signatures
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import AnsPred in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import SampFn, reSampC, reSampI, reSampR2 in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import RAMPhaseMPrimWordsAt in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer -- proof-setup: allow-public-import prefixLiftAnsPred in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon -- proof-setup: allow-public-import prefixLiftExactBuf in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import RAMPhaseMPrimCountAt in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import e2eTargetGameCodecSat, haltedPurePrefixRed2Sat, withCodec2Sat in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt -- proof-setup: allow-public-import WCost in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt -- proof-setup: allow-public-import isPow8Tag, prefixNoSessQDom, prefixStage2QDom in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import e2eSessionReSampFn, liftPureRed2, prefixLiftIface in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import MPrimSessHonest, modelSessChalPreds in public signatures
public import Computational.Proofs.WordRAM.Form1.LiftModelCaps -- proof-setup: allow-public-import wOp in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import AdvGameBounded, restrictHonest in public signatures
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PrefixChainWords
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Linarith

/-!
# Additive `#67 COMP-SESS-1` Word-Slack Base Lemmas (`HaltedPrefixWordsBase`)

**Not trusted.** Base layer of `HaltedPrefixWordsClose`: `WCost` budget division, `prefixLiftQueryCode`
word domination, 1-shot phase words/counts & canonical `flatPrefixQBufOK1/2` bridges, and per-kind
`MPrimG` query bounds (`CompQBound1`, `2 * c_min`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt ansBudgetSum evalRAMPhase packBits ramRunPhase
  ramRunWithin supportAnsAt wordsFor)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty anyML atomicPureOps atomicSig
  consumeFirstML findML foldML iterM mapML)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (mprimAnsBudget)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs SessG modelWireMin)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn WireQDom
  compQFit_of_queriesIn ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_mono wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFoldM (foldML_append_singleton)
open Computational.Proofs.WordRAM.Compile.CompIter (iterM_succ')
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK asmExtCodeC
  concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs regFp wireCoins wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap_le_rawExt
  e2eOpRawExt e2eOpSer e2eOpSer_bits one_zero_two_four_le_e2eOpGuardCap prefixLiftAnsPred
  prefixLiftQueryCode prefixLiftShortAns prefixLiftShortAns_of_shortAnsAt ptWidth)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (concreteCompileComp_canonAtL_on
  prefixLiftExactBuf prefixLiftQueryCode_canonOn_of_qfree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt (QueryCodeCleanOn
  concreteCompileComp_cleanAtL_on wCost_bind_add_where)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  decode_sum_head_false_isLeft ramMPrimCountAt_of_wCost wCost_mono wCost_pure wCost_query_inr_bind
  wCost_simulateQ_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords (packBits_length_le_wordsFor
  qBufWD qBufWE_imp_qBufWD ramMPrimWordsAt_of_wCost_canonD wordsFor_mono_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (mem_gsupp_of_mem_supportWhere
  phase_clean_wCost_dom prefixLiftQueryCode_cleanOn wireAnsOk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose (prefixLiftShortAns_of_wireShortAns
  prefixLiftWireShortAns)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eActiveTag isNonHmacE2EOp
  prefixLiftIface prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_prefixWire_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_pure)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunWithin_transport)

@[reducible] local instance instPrefixLiftDomCodecLocal {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :=
  (prefixWireBij ℓ Pt MP w hw0).domCodec

@[reducible] local instance instPrefixLiftPairCodecLocal {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ q : (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote),
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q) :=
  (prefixWireBij ℓ Pt MP w hw0).pairCodec

/-! ## §1. `WCost` Budget Division, `CompXB` → `WCost`, & `phase_clean_wCost_dom` -/

theorem div_sub_le_sub_div {B W k : ℕ} (h : W ≤ B) :
    (B - W) / k ≤ B / k - W / k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine Nat.le_sub_of_add_le ?_
    rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
    calc (B - W) / k * k + W / k * k
        ≤ (B - W) + W := Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
      _ = B := Nat.sub_add_cancel h

/-- Scaling query weights and total budget by `/ k` preserves `WCost` along every execution tree. -/
theorem wCost_div {ι : Type} {spec : OracleSpec ι}
    (Ok : ∀ q : spec.Domain, spec.Range q → Prop)
    (wt : spec.Domain → ℕ) (k : ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    ∀ B, WCost Ok wt oa B → WCost Ok (fun q => wt q / k) oa (B / k) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t mx ih =>
    intro B h
    simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v B (h v)
    · exact ⟨Nat.div_le_div_right h.1, fun y hy =>
        wCost_mono (ih y (B - wt q) (h.2 y hy)) (div_sub_le_sub_div h.1)⟩

private theorem wCost_bind_where_add {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ}
    {α β : Type} {oa : OracleComp (unifSpec + spec) α}
    {ob : α → OracleComp (unifSpec + spec) β} {B₁ B₂ : ℕ}
    (ha : WCost Ok wt oa B₁)
    (hb : ∀ a ∈ supportWhere Ok oa, WCost Ok wt (ob a) B₂) :
    WCost Ok wt (oa >>= ob) (B₁ + B₂) :=
  wCost_bind_add_where oa pure ob B₂
    (fun a ha_in r _ => wCost_mono (hb a ha_in) (Nat.le_add_left B₂ r))
    B₁ (by simpa only [bind_pure] using ha)

private theorem wCost_wireCoins {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (Ok : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (wt : (wireSpec I).Domain → ℕ) {α : Type} (p : ProbComp α) :
    WCost Ok wt (simulateQ (wireCoins I) p) 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [WCost]
  | query_bind u mx ih =>
    rw [simulateQ_query_bind]
    refine wCost_bind_where_add ?_ (fun v _ => ih v)
    dsimp only [wireCoins]
    change WCost Ok wt (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= pure) 0
    simp only [WCost, construct_query_bind]
    exact fun _ => trivial

private theorem wCost_iterM_gsupp {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) (wt : (wireSpec I).Domain → ℕ) {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) α) (X : α → ℕ) (n : ℕ) (a₀ : α) (Y : ℕ)
    (hf : ∀ a, WCost (wireAnsOk A) wt (f a) (X a))
    (hY : ∀ k < n, ∀ a ∈ gsupp I A (iterM f k a₀), X a ≤ Y) :
    ∀ k ≤ n, WCost (wireAnsOk A) wt (iterM f k a₀) (k * Y)
  | 0, _ => by simp [iterM, WCost]
  | k + 1, hk => by
    rw [iterM_succ', Nat.succ_mul]
    exact wCost_bind_where_add (wCost_iterM_gsupp A wt f X n a₀ Y hf hY k (by omega))
      fun a ha => wCost_mono (hf a)
        (hY k (by omega) a (mem_gsupp_of_mem_supportWhere A _ ha))

private theorem wCost_findML {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (p : α → OracleComp (unifSpec + spec) Bool) (X : α → ℕ)
    (hp : ∀ x, WCost Ok wt (p x) (X x)) :
    ∀ xs : List α, WCost Ok wt (findML p xs) ((xs.map X).sum)
  | [] => by simp [findML, WCost]
  | x :: xs => by
    simp only [findML, List.map_cons, List.sum_cons]
    exact wCost_bind_where_add (hp x) fun b _ => by
      cases b
      · exact wCost_findML p X hp xs
      · exact wCost_pure (some x) _

private theorem wCost_anyML {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (p : α → OracleComp (unifSpec + spec) Bool) (X : α → ℕ)
    (hp : ∀ x, WCost Ok wt (p x) (X x)) :
    ∀ xs : List α, WCost Ok wt (anyML p xs) ((xs.map X).sum)
  | [] => by simp [anyML, WCost]
  | x :: xs => by
    simp only [anyML, List.map_cons, List.sum_cons]
    exact wCost_bind_where_add (hp x) fun b _ => by
      cases b
      · exact wCost_anyML p X hp xs
      · exact wCost_pure true _

private theorem wCost_mapML {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α β : Type}
    (f : α → OracleComp (unifSpec + spec) β) (X : α → ℕ)
    (hf : ∀ x, WCost Ok wt (f x) (X x)) :
    ∀ xs : List α, WCost Ok wt (mapML f xs) ((xs.map X).sum)
  | [] => by simp [mapML, WCost]
  | x :: xs => by
    simp only [mapML, List.map_cons, List.sum_cons]
    refine wCost_bind_where_add (hf x) fun y _ => ?_
    simpa only [Nat.add_zero] using
      wCost_bind_where_add (wCost_mapML f X hf xs) fun ys _ => wCost_pure (y :: ys) 0

private theorem wCost_consumeFirstML {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (p : α → OracleComp (unifSpec + spec) Bool) (mk : α → α) (X : α → ℕ)
    (hp : ∀ x, WCost Ok wt (p x) (X x)) :
    ∀ xs : List α, WCost Ok wt (consumeFirstML p mk xs) ((xs.map X).sum)
  | [] => by simp [consumeFirstML, WCost]
  | x :: xs => by
    simp only [consumeFirstML, List.map_cons, List.sum_cons]
    refine wCost_bind_where_add (hp x) fun b _ => ?_
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa only [Nat.add_zero] using
        wCost_bind_where_add (wCost_consumeFirstML p mk X hp xs) fun r _ =>
          wCost_pure (r.1, x :: r.2) 0
    · simp only [↓reduceIte]
      exact wCost_pure (true, mk x :: xs) _

private theorem getElem_mem_take_of_lt {α : Type} :
    ∀ (xs : List α) {k K : ℕ} (hk : k < xs.length), k < K → xs[k] ∈ xs.take K
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | x :: xs, 0, K + 1, _, _ => by simp [List.take]
  | _ :: xs, k + 1, K + 1, hk, hkK => by
    simp only [List.take, List.mem_cons]
    exact Or.inr (getElem_mem_take_of_lt xs (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hkK))

private theorem wCost_foldML_take {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) (wt : (wireSpec I).Domain → ℕ) {α β : Type}
    (f : α → β → OracleComp (unifSpec + wireSpec I) β) (X : α → β → ℕ)
    (xs : List α) (z : β) (K Y : ℕ)
    (hf : ∀ x acc, WCost (wireAnsOk A) wt (f x acc) (X x acc))
    (hY : ∀ k < K, ∀ x ∈ xs.take K, ∀ acc ∈ gsupp I A (foldML f z (xs.take k)), X x acc ≤ Y) :
    WCost (wireAnsOk A) wt (foldML f z (xs.take K)) (K * Y) := by
  suffices hcore : ∀ k ≤ min K xs.length,
      WCost (wireAnsOk A) wt (foldML f z (xs.take k)) (k * Y) by
    have hm : xs.take K = xs.take (min K xs.length) := by
      rcases Nat.le_total K xs.length with hle | hle
      · rw [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right hle, List.take_of_length_le hle, List.take_length]
    rw [hm]
    exact wCost_mono (hcore (min K xs.length) le_rfl)
      (Nat.mul_le_mul_right Y (Nat.min_le_left K xs.length))
  intro k hk
  induction k with
  | zero => simp [List.take, foldML, WCost]
  | succ k ih =>
    have hk_lt_len : k < xs.length := lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (Nat.min_le_right _ _))
    have hk_lt_K : k < K := lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (Nat.min_le_left _ _))
    rw [List.take_succ_eq_append_getElem hk_lt_len, foldML_append_singleton, Nat.succ_mul]
    refine wCost_bind_where_add (ih (Nat.le_of_succ_le hk)) fun acc hacc => ?_
    exact wCost_mono (hf xs[k] acc)
      (hY k hk_lt_K xs[k] (getElem_mem_take_of_lt xs hk_lt_len hk_lt_K) acc
        (mem_gsupp_of_mem_supportWhere A _ hacc))

/-- **Direct `CompXB` → `WCost` bridge (`wCost_of_compXB`):**
every `CompXB A E (concreteExtCodeC sc qc) cm X` derivation already bounds the cumulative sum of
`qc.XQ g x` along every `wireAnsOk A`-guarded execution path of `wireEval cm ρ` by `X ρ`! -/
private theorem wCost_of_compXB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A : AnsPred I} {E : ExtCode O} {sc : SampCode I} {qc : QueryCode I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) :
    ∀ ρ, WCost (wireAnsOk A) (fun q => qc.XQ q.1 q.2) (wireEval cm ρ) (X ρ) := by
  induction hX with
  | ret _ X _ => intro ρ; exact wCost_pure _ (X ρ)
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro ρ
    obtain ⟨h1, h2⟩ := h ρ
    have hsum : Xc ρ + (X ρ - Xc ρ) = X ρ := Nat.add_sub_of_le h1
    rw [← hsum]
    refine wCost_bind_where_add (ihc ρ) fun x hx => ?_
    have hxk := h2 x (mem_gsupp_of_mem_supportWhere A _ hx)
    exact wCost_mono (ihk (.cons x ρ)) (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro ρ
    have hb := h ρ
    dsimp only [wireEval]
    split_ifs with he
    · exact wCost_mono (ihc ρ) (by simp only [he, ↓reduceIte] at hb; omega)
    · exact wCost_mono (ihd ρ) (by simp only [he, Bool.false_eq_true, ↓reduceIte] at hb; omega)
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro ρ
    have hb := h ρ
    dsimp only [wireEval]
    rcases he : e.eval ρ with _ | v
    · exact wCost_mono (ihn ρ) (by simp only [he, Option.elim] at hb; omega)
    · exact wCost_mono (ihs (.cons v ρ)) (by simp only [he, Option.elim] at hb; omega)
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro ρ
    have hb := h ρ
    dsimp only [wireEval]
    rcases he : e.eval ρ with a | b
    · exact wCost_mono (ihl (.cons a ρ)) (by simp only [he, Sum.elim_inl] at hb; omega)
    · exact wCost_mono (ihr (.cons b ρ)) (by simp only [he, Sum.elim_inr] at hb; omega)
  | sample s e X _ =>
    intro ρ
    exact wCost_mono (wCost_wireCoins _ _ (I.smp.samp s (e.eval ρ))) (Nat.zero_le _)
  | query g e X h =>
    intro ρ
    have hb := h ρ
    dsimp only [concreteExtCodeC, asmExtCodeC, mkExtCodeC] at hb
    have hq : WCost (wireAnsOk A) (fun q => qc.XQ q.1 q.2)
        (query (spec := unifSpec + wireSpec I) (.inr (⟨g, e.eval ρ⟩ : (wireSpec I).Domain)) >>= pure)
        (X ρ) :=
      (wCost_query_inr_bind (Ok := wireAnsOk A) (wt := fun q => qc.XQ q.1 q.2)
        (⟨g, e.eval ρ⟩ : (wireSpec I).Domain) (ob := pure) (rem := X ρ)).2
        ⟨by dsimp only; omega, fun a _ => wCost_pure a _⟩
    rw [bind_pure] at hq
    exact hq
  | iter n e body Xb Y X _ hY h ihb =>
    intro ρ
    have hb := h ρ
    exact wCost_mono
      (wCost_iterM_gsupp A _ (fun a => wireEval body (.cons a ρ))
        (fun a => Xb (.cons a ρ)) n (e.eval ρ) (Y ρ)
        (fun a => ihb (.cons a ρ)) (hY ρ) n le_rfl)
      (by omega)
  | findM K l p Xp X _ h ihp =>
    intro ρ
    have hb := h ρ
    exact wCost_mono
      (wCost_findML (fun x => wireEval p (.cons x ρ)) (fun x => Xp (.cons x ρ))
        (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K))
      (by dsimp only [loopX] at hb; omega)
  | anyM K l p Xp X _ h ihp =>
    intro ρ
    have hb := h ρ
    exact wCost_mono
      (wCost_anyML (fun x => wireEval p (.cons x ρ)) (fun x => Xp (.cons x ρ))
        (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K))
      (by dsimp only [loopX] at hb; omega)
  | mapM K l f Xf X _ h ihf =>
    intro ρ
    have hb := h ρ
    exact wCost_mono
      (wCost_mapML (fun x => wireEval f (.cons x ρ)) (fun x => Xf (.cons x ρ))
        (fun x => ihf (.cons x ρ)) ((l.eval ρ).take K))
      (by dsimp only [loopX] at hb; omega)
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro ρ
    have hb := h ρ
    have hsum_le : (((l.eval ρ).take K).map (fun x => Xp (.cons x ρ))).sum ≤
        loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + exprExtra E mk (.cons x ρ)) := by
      dsimp only [loopX]
      exact List.sum_le_sum fun x _ => Nat.le_add_right _ _
    exact wCost_mono
      (wCost_consumeFirstML (fun x => wireEval p (.cons x ρ))
        (fun x => mk.eval (.cons x ρ)) (fun x => Xp (.cons x ρ))
        (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K))
      (by omega)
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro ρ
    have hb := h ρ
    exact wCost_mono
      (wCost_foldML_take A _ (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) (l.eval ρ) (z.eval ρ) K (Y ρ)
        (fun x acc => ihf (.cons x (.cons acc ρ))) (hY ρ))
      (by omega)

/-! ## §2. `prefixLiftQueryCode.XQ / 64` Dominates `MPrimG` Buffer I/O Words -/

/-- Challenger-domain word weight induced by `(prefixLiftQueryCode ...).XQ / 64` via `prefixWireBij`. -/
private def prefixXQWt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) (capM capS : ℕ)
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) : ℕ :=
  let gx := (prefixWireBij ℓ Pt MP w hw0).ofQ q
  (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ gx.1 gx.2 / 64

private theorem prefixXQWt_toQ {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :
    prefixXQWt ℓ Pt MP w hw0 hw4 capM capS ((prefixWireBij ℓ Pt MP w hw0).toQ g x) =
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g x / 64 := by
  dsimp only [prefixXQWt]
  rw [(prefixWireBij ℓ Pt MP w hw0).ofQ_toQ g x]

private theorem wordsFor_le_div64 {w m : ℕ} (hw64 : 64 ≤ w) :
    wordsFor w m ≤ (m + 63) / 64 := by
  unfold wordsFor
  rw [ite_eq_right_iff.2 fun h => absurd h (by omega)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · have h1 : m + w - 1 = (m - 1) + w := by omega
    have h2 : m + 63 = (m - 1) + 64 := by omega
    rw [h1, h2, Nat.add_div_right _ (by omega), Nat.add_div_right _ (by decide)]
    exact Nat.add_le_add_right (Nat.div_le_div_left hw64 (by decide)) 1

/-- **Unconditional `prefixLiftExactBuf (fun _ _ => True)` → `qBufWD` (`Q := True`!):**
every active `MPrimG` query (`bs.head? = some false`) charges at most `prefixXQWt q` I/O words
across `64 ≤ w` whenever `nAns ≤ nIO`. -/
private theorem prefixLiftExactBuf_true_imp_qBufWD {ℓ w nAns nIO : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hnAns : nAns ≤ nIO)
    (rawLen : ℕ) (bs : List Bool)
    (h : prefixLiftExactBuf MP hw0 (fun _ _ => True) rawLen bs) :
    qBufWD (MPrimG ℓ Pt + SessG ℓ) w (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (prefixXQWt ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO) rawLen bs := by
  refine qBufWE_imp_qBufWD (lawful_prefixWire_domain ℓ Pt hLaw) w _ _ rawLen bs ?_
  intro hh
  obtain ⟨g, x, hg, -, hlen, hbs⟩ := h
  let Bij := prefixWireBij ℓ Pt MP w hw0
  refine ⟨Bij.toQ g x, hbs, fun a ha => ?_⟩
  rw [prefixXQWt_toQ]
  rcases g with (⟨o, ho⟩ | (s | gS)) | r
  · have hnh : isNonHmacE2EOp o = true := hg
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inl ⟨o, ho⟩)
    let S0 := e2eOpSer MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
    let qlen := (BitCodec.encode (Bij.toQ g0 x)).length
    let rExt := e2eOpRawExt ℓ o qlen
    have hbits : S0.2.bits x =
        BitCodec.encode (⟨g0, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
          ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote) :=
      e2eOpSer_bits MP _ (Inst2.e2eSessionWireBijR ℓ Pt w hw0) w o ho hnh x
    have hqlen_le_tS : qlen ≤ S0.2.time x := by
      have hbt := S0.2.bits_le_time x
      rw [hbits] at hbt
      exact hbt
    have hrExt_ge : 1024 ≤ rExt :=
      (one_zero_two_four_le_e2eOpGuardCap ℓ o).trans (e2eOpGuardCap_le_rawExt ℓ o qlen)
    have hSh : prefixLiftShortAns ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO g0 x (Bij.ansBack g0 x a) :=
      prefixLiftShortAns_of_shortAnsAt MP hw0 le_rfl hnAns g0 x (Bij.ansBack g0 x a)
        (by rwa [Bij.fwd_back g0 x a])
    dsimp only [prefixLiftShortAns, g0] at hSh
    have hAnsLe : (BitCodec.encode (⟨Bij.toQ g0 x, a⟩ :
        Σ q', (MPrimG ℓ Pt + SessG ℓ).Range q')).length ≤ qlen + rExt := by
      have h1 := hSh hnh
      rw [Bij.fwd_back g0 x a] at h1
      exact h1
    have hw1 : wordsFor w rawLen ≤ (qlen + 63) / 64 := by
      rw [hlen]; exact wordsFor_le_div64 hw64
    have hw2 : (packBits w (BitCodec.encode (⟨Bij.toQ g0 x, a⟩ :
        Σ q', (MPrimG ℓ Pt + SessG ℓ).Range q'))).length ≤ (qlen + rExt + 63) / 64 :=
      (packBits_length_le_wordsFor w _).trans
        ((wordsFor_mono_w w hAnsLe).trans (wordsFor_le_div64 hw64))
    have hXQ_ge : 2 * qlen + rExt + 126 ≤
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO).XQ g0 x := by
      dsimp only [prefixLiftQueryCode, g0]
      simp only [hnh, ↓reduceDIte]
      split_ifs <;> dsimp only [qlen, rExt, S0, Bij, g0] at hqlen_le_tS hrExt_ge ⊢ <;> omega
    have hdiv_sum : (qlen + 63) / 64 + (qlen + rExt + 63) / 64 ≤
        (2 * qlen + rExt + 126) / 64 := by
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 64)).2 ?_
      rw [Nat.add_mul]
      calc (qlen + 63) / 64 * 64 + (qlen + rExt + 63) / 64 * 64
          ≤ (qlen + 63) + (qlen + rExt + 63) :=
            Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        _ = 2 * qlen + rExt + 126 := by omega
    exact (Nat.add_le_add hw1 hw2).trans (hdiv_sum.trans (Nat.div_le_div_right hXQ_ge))
  · nomatch s
  · exfalso
    have htrue : (BitCodec.encode (Bij.toQ (.inl (.inr (.inr gS))) x)).head? = some true := rfl
    rw [hbs] at hh
    exact Option.some.inj (hh.symm.trans htrue) |> Bool.noConfusion
  · exact hg.elim

/-! ## §3. 1-Shot Phase Words & MPrim Count Bridges -/

private theorem wireQDom_true {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    WireQDom I A (fun _ _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WireQDom]
  | query_bind t mx ih =>
    simp only [WireQDom, construct_query_bind]
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v
    · exact ⟨trivial, fun y _ => ih y⟩

/-- **1-shot phase `RAMPhaseMPrimWordsAt` closer (`prefixPhase_mprimWordsAt`):**
turns `DesSerOKG` + `CompXB` + `X ρ ≤ xCap` + `compFitsW` directly into
`RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w ... (xCap / 64) ansChal snap bs` across **all 6**
phases of `R` uniformly (`Q := fun _ _ => True`, zero extra `compQFit` walks!). -/
theorem prefixPhase_mprimWordsAt {ℓ w nAns nIO : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hLaw : LawfulBitCodec Pt)
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hnAns : nAns ≤ nIO)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E)
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 (prefixSampCode ℓ Pt MP w hw0))
    (hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO))
    (hqc_canon_true : QueryCodeCanonOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) (fun _ _ => True)
      (prefixLiftExactBuf MP hw0 (fun _ _ => True)) w (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (pc : PhaseCode) (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ t)
    (ρ : Env Γ) {X : Env Γ → ℕ} {tB fuel xCap : ℕ}
    (hX : CompXB (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) E
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) cm X)
    (hxCap : X ρ ≤ xCap)
    (hOps : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap) cm)
    (hAct : QueriesIn e2eActiveTag cm)
    (hreq : compReq E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) cm ≤ pc.room)
    (htB : 35 * compCostAtL cm ρ + X ρ ≤ tB)
    (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) pc
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) pc cm)
      (compLen E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) cm)
      tB snap bs cm ρ m Rel)
    (hfits : compFitsW w (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) cm ρ) :
    RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) pc cm)
      fuel (xCap / 64) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap bs := by
  let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  let sc := prefixSampCode ℓ Pt MP w hw0
  let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let wtW := prefixXQWt ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by omega
  have hGenCl := concreteCompileComp_cleanAtL_on P_wire E sc qc hE_ok hsc_ok hqc_clean
    (by decide) hw35 hX hOps hAct
  have hWE_div : WCost (wireAnsOk (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO))
      (fun q => qc.XQ q.1 q.2 / 64) (wireEval cm ρ) (xCap / 64) :=
    wCost_mono (wCost_div _ _ 64 _ _ (wCost_of_compXB hX ρ)) (Nat.div_le_div_right hxCap)
  have hW_phase : WCost P_wire (fun q => qc.XQ q.1 q.2 / 64)
      (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
        (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel snap bs) (xCap / 64) :=
    phase_clean_wCost_dom (I := prefixLiftIface ℓ Pt MP w hw0) P_wire hGenCl pc hreq fuel snap bs ρ
      htB hfuel hds hfits hWE_div
  have hGenCan := concreteCompileComp_canonAtL_on E sc qc hE_ok hsc_ok hqc_canon_true
    (by decide) hw35 hX hOps hAct
  have hCan_buf : RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w
      (qBufWD (MPrimG ℓ Pt + SessG ℓ) w ansChal wtW)
      (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel ansChal snap bs :=
    ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ)
      (prefixLiftExactBuf_true_imp_qBufWD hLaw MP hw0 hw4 hw64 hnAns)
      (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
        e_iso ansChal w (aEnc ℓ Pt)
        (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) (fun _ _ => True)
        (prefixLiftExactBuf MP hw0 (fun _ _ => True)) pc cm hGenCan hreq tB fuel snap bs ρ
        htB m Rel hfits (wireQDom_true _ _) hds)
  intro c₀ hload
  have hW_run : WCost (ShortAnsAt (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) (ansChal ∘ e_iso.toQ))
      (fun q => qc.XQ q.1 q.2 / 64)
      (ramRunWithin (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
        (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel fuel c₀) (xCap / 64) := by
    dsimp only [P_wire, prefixLiftWireShortAns, ansChal, e_iso] at hW_phase
    simpa [ramRunPhase, hload] using hW_phase
  have hW_tr := wCost_simulateQ_wireIso e_iso
    (wt := fun q => qc.XQ q.1 q.2 / 64) (wt' := wtW)
    (fun q a ha => (shortAnsAt_wireIso_iff e_iso ansChal q a).1 ha)
    (fun ⟨g, x⟩ => by dsimp only [wtW, e_iso, WireIso.ofBij]; rw [prefixXQWt_toQ])
    _ (xCap / 64) hW_run
  rw [← ramRunWithin_transport e_iso] at hW_tr
  exact ramMPrimWordsAt_of_wCost_canonD ansChal wtW w _ fuel fuel (xCap / 64) c₀
    (hCan_buf c₀ hload) hW_tr

private theorem wCost_of_isQueryBoundP_wireBridge {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (prefixLiftIface ℓ Pt MP w hw0)) α)
    (rem : ℕ)
    (hQB : IsQueryBoundP
      (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireBridge
        (prefixLiftIface ℓ Pt MP w hw0)) oa)
      (fun i => CryptoVerification.E2E.RAM.modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) rem) :
    WCost (wireAnsOk A)
      (fun q => if ((prefixWireBij ℓ Pt MP w hw0).toQ q.1 q.2).isLeft then 1 else 0)
      oa rem := by
  let I := prefixLiftIface ℓ Pt MP w hw0
  let B := prefixWireBij ℓ Pt MP w hw0
  let P1 : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain → Prop :=
    fun i => CryptoVerification.E2E.RAM.modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [WCost]
  | query_bind q mx ih =>
      simp only [WCost, construct_query_bind]
      rcases q with u | ⟨g, x⟩
      · intro v
        have hEq : simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireBridge I)
            (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
            (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (.inl u)) >>=
              fun r => simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireBridge I)
                (mx r)) := by
          rw [simulateQ_bind]
          change (I.fwdU u >>= fun r =>
            simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireBridge I) (mx r)) = _
          rfl
        rw [hEq, isQueryBoundP_query_bind_iff] at hQB
        have hF : ¬ CryptoVerification.E2E.RAM.modelCls ℓ Pt (SessG ℓ).Domain 1 (.inl u) = true := by
          simp [CryptoVerification.E2E.RAM.modelCls]
        exact ih v rem (by simpa [hF] using hQB.2 v)
      · have hEq : simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireBridge I)
            (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
            (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (I.enc g x)) >>=
              fun r => simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireBridge I)
                (mx (I.dec g x r))) := by
          rw [simulateQ_bind]
          change ((I.dec g x <$> liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (I.enc g x))) >>=
            fun y => simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireBridge I) (mx y)) = _
          simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
        rw [hEq] at hQB
        have hStep : ∀ (q0 : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain)
            (hq : q0 = .inr (B.toQ g x))
            (dec0 : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Range q0 → (I.cod g).denote)
            (hdec : HEq dec0 (B.ansBack g x)),
            IsQueryBoundP
              (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query q0) >>=
                fun r => simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireBridge I)
                  (mx (dec0 r))) P1 rem →
            (if (B.toQ g x).isLeft then 1 else 0) ≤ rem ∧
            ∀ a, wireAnsOk A ⟨g, x⟩ a →
              WCost (wireAnsOk A)
                (fun q => if (B.toQ q.1 q.2).isLeft then 1 else 0) (mx a)
                (rem - if (B.toQ g x).isLeft then 1 else 0) := by
          rintro _ rfl dec0 hdec hQ
          cases eq_of_heq hdec
          rw [isQueryBoundP_query_bind_iff] at hQ
          cases hL : B.toQ g x with
          | inl mp =>
              have hT : P1 (.inr (B.toQ g x)) := by rw [hL]; rfl
              have hPos : 0 < rem := hQ.1.resolve_left (not_not.mpr hT)
              refine ⟨by simp; omega, fun a _ => ?_⟩
              have ha' := hQ.2 (B.ansFwd g x a)
              rw [B.back_fwd g x a] at ha'
              simp only [hT, ↓reduceIte] at ha'
              simpa using ih a (rem - 1) ha'
          | inr sq =>
              have hF : ¬ P1 (.inr (B.toQ g x)) := by
                rw [hL]; simp [P1, CryptoVerification.E2E.RAM.modelCls]
              refine ⟨by simp, fun a _ => ?_⟩
              have ha' := hQ.2 (B.ansFwd g x a)
              rw [B.back_fwd g x a] at ha'
              simp only [hF, ↓reduceIte] at ha'
              simpa using ih a rem ha'
        exact hStep (I.enc g x) (B.enc_eq g x) (I.dec g x) (B.dec_heq g x) hQB

/-- **1-shot phase `RAMPhaseMPrimCountAt` closer (`prefixPhase_mprimCountAt`):**
turns `DesSerOKG` + `CompXB` + `IsQueryBoundP (cm.eval ρ) P1 qCap` + `compFitsW` directly into
`RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w ... qCap ansChal snap bs`. -/
theorem prefixPhase_mprimCountAt {ℓ w nAns nIO : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E)
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 (prefixSampCode ℓ Pt MP w hw0))
    (hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (pc : PhaseCode) (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ t)
    (ρ : Env Γ) {X : Env Γ → ℕ} {tB fuel qCap : ℕ}
    (hX : CompXB (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) E
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) cm X)
    (hQB : IsQueryBoundP (cm.eval ρ)
      (fun i => CryptoVerification.E2E.RAM.modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) qCap)
    (hOps : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap) cm)
    (hAct : QueriesIn e2eActiveTag cm)
    (hreq : compReq E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) cm ≤ pc.room)
    (htB : 35 * compCostAtL cm ρ + X ρ ≤ tB)
    (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) pc
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) pc cm)
      (compLen E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) cm)
      tB snap bs cm ρ m Rel)
    (hfits : compFitsW w (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) cm ρ) :
    RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) pc cm)
      fuel qCap (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap bs := by
  let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  let sc := prefixSampCode ℓ Pt MP w hw0
  let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let wtW : (MPrimG ℓ Pt + SessG ℓ).Domain → ℕ := fun q => if q.isLeft then 1 else 0
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by omega
  have hGenCl := concreteCompileComp_cleanAtL_on P_wire E sc qc hE_ok hsc_ok hqc_clean
    (by decide) hw35 hX hOps hAct
  have hWE : WCost (wireAnsOk (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO))
      (fun q => wtW (e_iso.toQ q)) (wireEval cm ρ) qCap :=
    wCost_of_isQueryBoundP_wireBridge _ (wireEval cm ρ) qCap
      (by rwa [wireBridge_sound cm ρ])
  have hW_phase : WCost P_wire (fun q => wtW (e_iso.toQ q))
      (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
        (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel snap bs) qCap :=
    phase_clean_wCost_dom (I := prefixLiftIface ℓ Pt MP w hw0) P_wire hGenCl pc hreq fuel snap bs ρ
      htB hfuel hds hfits hWE
  intro c₀ hload
  have hW_run : WCost (ShortAnsAt (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) (ansChal ∘ e_iso.toQ))
      (fun q => wtW (e_iso.toQ q))
      (ramRunWithin (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
        (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel fuel c₀) qCap := by
    dsimp only [P_wire, prefixLiftWireShortAns] at hW_phase
    simpa [ramRunPhase, hload] using hW_phase
  have hW_tr := wCost_simulateQ_wireIso e_iso
    (wt := fun q => wtW (e_iso.toQ q)) (wt' := wtW)
    (fun q a ha => (shortAnsAt_wireIso_iff e_iso ansChal q a).1 ha)
    (fun _ => le_rfl) _ qCap hW_run
  rw [← ramRunWithin_transport e_iso] at hW_tr
  exact ramMPrimCountAt_of_wCost ansChal wtW
    (fun bs' q rest hd hh => by
      have hL := decode_sum_head_false_isLeft bs' q rest hd hh
      simp [wtW, hL])
    w _ fuel fuel qCap c₀ hW_tr

/-- Exact Stage-1 query-buffer predicate matching `flatR2QBufOK Pt ℓ nIO (fun _ => True) false`. -/
@[expose] def flatPrefixQBufOK1 (Pt : Type) [BitCodec Pt] (ℓ : ℕ)
    (_rawLen : ℕ) (bs : List Bool) : Prop :=
  ∃ pq : (MPrimG ℓ Pt).Domain,
    bs = BitCodec.encode (.inl pq : (MPrimG ℓ Pt + SessG ℓ).Domain)

/-- Exact Stage-2 query-buffer predicate matching `flatR2QBufOK Pt ℓ nIO (fun _ => True) true`. -/
@[expose] def flatPrefixQBufOK2 (Pt : Type) [BitCodec Pt] (ℓ nIO : ℕ)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  (∃ pq : (MPrimG ℓ Pt).Domain,
    bs = BitCodec.encode (.inl pq : (MPrimG ℓ Pt + SessG ℓ).Domain)) ∨
  (∃ sq : (SessG ℓ).Domain,
    (BitCodec.encode sq).length ≤ nIO ∧
    rawLen = (BitCodec.encode sq).length + 1 ∧
    bs = BitCodec.encode (.inr sq : (MPrimG ℓ Pt + SessG ℓ).Domain))

theorem prefixLiftExactBuf_imp_flat1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {rawLen : ℕ} {bs : List Bool}
    (h : prefixLiftExactBuf MP hw0
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.prefixNoSessQDom
        ℓ Pt MP w hw0) rawLen bs) :
    flatPrefixQBufOK1 Pt ℓ rawLen bs := by
  obtain ⟨g, x, -, hQ, -, hbs⟩ := h
  cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x with
  | inl pq => exact ⟨pq, by rw [hbs, hq]⟩
  | inr sq => exact (hQ sq hq).elim

theorem prefixLiftExactBuf_imp_flat2 {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {rawLen : ℕ} {bs : List Bool}
    (h : prefixLiftExactBuf MP hw0
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.prefixStage2QDom
        ℓ Pt MP w nIO hw0) rawLen bs) :
    flatPrefixQBufOK2 Pt ℓ nIO rawLen bs := by
  obtain ⟨g, x, -, hQ, hlen, hbs⟩ := h
  cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x with
  | inl pq => exact Or.inl ⟨pq, by rw [hbs, hq]⟩
  | inr sq =>
      refine Or.inr ⟨sq, hQ sq hq, ?_, by rw [hbs, hq]⟩
      rw [hlen, hq]; rfl

theorem wireQDom_of_queriesIn_w {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) {U : I.Tag → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} (hUQ : ∀ g x, U g → Q g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ)
    (h : QueriesIn U cm) : WireQDom I A Q (wireEval cm ρ) :=
  wireQDom_mono I hUQ (wireQDom_of_compQFit I cm ρ (compQFit_of_queriesIn I cm ρ h))

theorem isPow8Tag_imp_noSess {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (h : Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.isPow8Tag g) :
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.prefixNoSessQDom
      ℓ Pt MP w hw0 g x := by
  cases g with
  | inl g1 =>
      cases g1 with
      | inl op =>
          rcases op with ⟨o, ho⟩
          intro sq hq
          change (Sum.inl _ : (MPrimG ℓ Pt + SessG ℓ).Domain) = Sum.inr sq at hq
          cases hq
      | inr _ => exact h.elim
  | inr _ => exact h.elim

theorem isPow8Tag_imp_stage2 {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (h : Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.isPow8Tag g) :
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.prefixStage2QDom
      ℓ Pt MP w nIO hw0 g x :=
  fun sq hq => (isPow8Tag_imp_noSess g x h sq hq).elim

theorem prefixPhase_flatQBufOK {ℓ w nAns nIO : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E)
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 (prefixSampCode ℓ Pt MP w hw0))
    {Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hqc_canon : QueryCodeCanonOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) Q
      (prefixLiftExactBuf MP hw0 Q) w (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO))
    (hImp : ∀ rawLen bs, prefixLiftExactBuf MP hw0 Q rawLen bs → qBufOK rawLen bs)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (pc : PhaseCode) (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ t)
    (ρ : Env Γ) {X : Env Γ → ℕ} {tB fuel : ℕ}
    (hX : CompXB (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) E
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) cm X)
    (hOps : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap) cm)
    (hAct : QueriesIn e2eActiveTag cm)
    (hreq : compReq E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) cm ≤ pc.room)
    (htB : 35 * compCostAtL cm ρ + X ρ ≤ tB)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) pc
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) pc cm)
      (compLen E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) cm)
      tB snap bs cm ρ m Rel)
    (hfits : compFitsW w (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) cm ρ)
    (hQDom : WireQDom (prefixLiftIface ℓ Pt MP w hw0)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) Q (wireEval cm ρ)) :
    RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) pc cm)
      fuel (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap bs := by
  let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  let sc := prefixSampCode ℓ Pt MP w hw0
  let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by omega
  have hGenCan := concreteCompileComp_canonAtL_on E sc qc hE_ok hsc_ok hqc_canon
    (by decide) hw35 hX hOps hAct
  exact ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ) hImp
    (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansChal w (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) Q
      (prefixLiftExactBuf MP hw0 Q) pc cm hGenCan hreq tB fuel snap bs ρ
      htB m Rel hfits hQDom hds)

/-! ## §4. Per-Kind `MPrimG` Query Bounds (`2 * c_min`), `PrefixChainWithin`, & Master Slack Closer -/

section SlackCloserAndWitnesses


open scoped BigOperators ENNReal
open _root_.MainSecurity (AllGameQueriesFit GameWireCodec OracleRangeCodec RAMPhaseHaltsStepAt
  RAMTransducerMid RAMWidthOK TwoStageRAMTransducer nativeWire ramKindIO stepFuel)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime ramQueryIOK ramTime ramTime0
  ramTimeK)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (GameCodec Mid TwoStageCostedReduction Var atomicE2EOps
  e2eSessionTargetIface keyIndQT keyIndQenc prefixCtxT runFuel)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit bhE2ECostBudgetByKindN bhIdKeyOf
  bhKindCounts bhQueryKind bhTargetGameSpec e2eTargetGameCodec stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (SessionGroupAndKemOK modelAdviceBudget modelStepCostMin
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG PrefixCtx bhGame modelCls modelRAMTime modelRAMTimeByKind
  prefixStage1 prefixStage2 prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted redsHalted_familyBounded
  redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (bhKindCounts_one bhKindCounts_zero)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renComp_cost renExpr
  wk1Ren)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval OpQTbl SampQTbl TEmbed
  WireBij liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK phaseFuel phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries PhaseOKG compQFit
  phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (answersInOpt_liftImpl compileRed2B
  compileRed2B_tCD compileRed2B_tFin compileRed2B_tInit compileRed2B_tRes)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryW SampL SampR SampW
  compReq_concreteExtCodeC_le_nodes)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW FrameRepr Repr ValFitsW regHp wireBridge)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesPre Hmax InOK InvN LayoutOK Repr_valFitsW
  desStore_facts loadCfg ramLoad_eq regLen regOut regSt stStoreCode stStoreCode_safe
  writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer execs)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA run_eq_of_implA)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (compileComp_okOnHT)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.TwoStage (simulateQ_wireEval1 simulateQ_wireEval2
  wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight
  deqOnAnsPred isBhDlOrIj restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (DesSerOKGT InvPQT
  bhGame_decR_bhRespPairSer bhQueryDesCode bhQueryDesCode_length bhQueryDesLen bhQueryTD
  bhRespPairSer bhRespPairSer_bits bhRespPairSer_len_le bhRespPairSer_tS_le boolLayA
  boolLayA_layMaxK boolLayA_noList boolLayA_phaseDesLen boolPairLayA boolPairLayA_layMaxK
  boolPairLayA_noList boolPairLayA_phaseDesLen boolSerA compCdPC compCd_dsCD_touched compFin2PC
  compHandlePC compHandlePC_size_wide compHandle_dsPost_touched compInitPC compInit_dsInit
  compInit_dsInit_touched compNatRC2SaveQ compPreSaveQPC compPreSaveQPC_size_wide
  compPreSaveQ_dsPre_touched compPreSumSer compPreSumSer_inl_tS_le compPreSumSer_inr_tS_le
  compPreSumSer_len_le compResPairPC compResPairPC_size_wide compResPair_dsRes_strong
  compResPair_dsRes_touched emptySnap_touched_lt lawful_prefixCtx natDesSerOK_haltVS natSerSufS
  nsersBranch pcCaps_of_bhPhase_wide pcCaps_of_resPair_wide preQLoadSaveCode preQLoadSaveCode_exec
  preQLoadSaveCode_safe prefixCtxSerA prefixCtxSerA_len_le sp_boolSerA sp_prefixCtxSerA sp_unitSerA
  unitLayA unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (nsersPrefixed qfree_rrGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn
  compCostAtL_le_cost compFullEMF_extBounds_193 compLen_concreteExtCodeC_le_nodes_size_on
  concreteCompileComp_okAtL_on five12_le_sessionIOBound gen2_of_concreteOn_ops liftE_noExecOpLoop
  nine_ell_le_of_ramWidthOK noExecOpLoop)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (PreRelCanon PreRelPaused
  answersIn_restrictHonest_comp phaseOKG_mono_rel phaseOKG_support_of_answersIn
  phaseOK_support_of_answersIn ramPhaseHaltsAt_mono ramPhaseHaltsAt_of_stepAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst
  compTwoOpsInst compXB_exactX_on prefixLiftAnsPred_active_finite
  redsHalted_prefixRed_unlifted_costs_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (eval1_prefixWire_eq_eval1Kernel
  eval2_prefixWire_eq_eval2Kernel exists_joint_run'_of_coup_implA haltedPurePrefixRed2Sat_stateDflt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl haltedPurePrefixRed2Sat nInst_succ_le_two_pow_of_ramWidthOK
  withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec
  TwoUncoveredInlineOps eight_ell_add_1024_le_sessionIOBound extraTblOfTwoOps extraTblOfTwoOps_len
  extraTblOfTwoOps_ok extraTblOfTwoOps_req extraTblOfTwoOps_w fits_and_succ_le_193_of_ramWidthOK
  nine_ell_add_23_le_sessionIOBound queryLOn_of_queryL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain (MidRelQPausedT
  eval1Kernel_coup_phases_kind_pausedT eval2Kernel_eq_phases_kind_pausedT
  pccaps2_descBits_le_two_pow_50)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (bhAnsBudgetTight_le_sessionIOBound
  compNatFB compNatHB compNatTDC compNatTDF compNatTDI compNatTDR compNatTSC compNatTSF compNatTSI
  compNat_inOK compNat_layoutOK_of_req_le compNat_sR_fits_w desSerOKG_mono_gsupp
  encode_bhG_range_le_of_shortAnsAt two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (bhAns_of_prefixHandleAnsPost
  prefixQTot two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (mem_gsupp_of_mem_supportWhere
  phase_clean_wCost_dom wireAnsOk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit (haltedPrefixGuarded_stage1_compQFit
  haltedPrefixGuarded_stage2_compQFit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose (guardedRC2Of guardedTDS guardedTSO guardedTSP guardedTSR guarded_XS1_XS2_roQuery_le
  guarded_handlePost_ser_time_le guarded_roQuery_compCostAtL_le
  haltedPurePrefixRed2Guarded_init_cd_res_cost_le
  haltedPurePrefixRed2Guarded_tight_size_and_nodes_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded haltedPurePrefixRed2Guarded_opSize_le_cap
  haltedPurePrefixRed2Guarded_perKind_cost_le haltedPurePrefixRed2Guarded_queriesIn_active
  haltedPurePrefixRed2Guarded_totalCost_le qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit (PrefixResumeInvOKFor
  guarded_resume_reach2_and_ansPost_with_inv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (GuardedPostBhAnsFor
  GuardedPreAnsFor PrefixReach1Inv PrefixReach2Inv PrefixReachPInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal (isQueryBoundP_simulateQ_of_imp
  isQueryBoundP_single_query)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim (haltedPrefixGuardedKernel_qb_and_joint)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (InvN_mono_Δ InvPQT_mono_Δ
  compFin2_dsFin_touched_add haltedPurePrefixRed2Sat_queriesIn_isPow8Tag isPow8Tag
  phases_halt_of_desSerOK_and_touched_gen prefixNoSessQDom prefixStage2QDom)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv
  PrefixCanonicalPreInv drvFlipPres_canonicalInv guardedPreAns_closed
  prefixAnsOKWithInv_and_ex_honest)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed (qStart_le_two_pow_32_add_prefixQTot_succ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PausedT prefixReachP_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  bhQueryDes_desOK_tight bhQueryTightTD bhRespPairSer_time_tight48_sm compHandle_dsPost_tight
  haltedPurePrefixRed2Sat_sigma_eq prefixRC2_stepFuel_bounds prefix_XC_le prefix_XI_eq_zero
  prefix_XR_eq_zero)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest
  mprimGuardOn_prefixLiftAnsPred prefixHonestAnsPred two_prefixQTot_add_two_le_144)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose (compFullEMF_twoOps_extOKOnT_cap_aEnc
  prefixLiftExtCodeC_extOKCHaltOn prefixLiftShortAns_of_wireShortAns prefixLiftWireShortAns
  extraTblOfTwoOps_twoUncoveredInlineOps97_OKT)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK
  bridgeCompatJ_prefixLift₁ bridgeCompatJ_prefixLift₂ e2eSessionReSampFn e2eSessionTargetIfaceR
  liftPureRed2 prefixLiftIface red2Ops_isPure_liftRestRed2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred RAMStage1LoopHaltsOrAbortByKind
  RAMStage1LoopHonestRespPred RAMStage2PostLoopHaltsOrAbortByKind RAMStage2PostLoopHonestRespPred
  SessHonestAns modelSessChalPreds)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixChainWords (PrefixChainWithin)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PrefRelocLinearOK)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compFullEMF
  compFullEMF_extOKOn_cap compOpSizeCap compUnInl_eval pureifyRed2)
open Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations (handlerFuels_le_of_totalTime)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono ramKindBudget2_two withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindFuelSim2 (ramTwoStageTotalTime_withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOp_le_cost wOp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded isGameKind
  isQueryBoundP_min restrictHonest)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (mem_supportWhere_bind supportWhere
  supportWhere_pure)
open Computational.Proofs.WordRAM.Native.DesCost (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK natCdPC_size_wide
  natFin2PC_size_wide natInitPC_size_wide pcCaps_of_init_wide pcCaps_of_step_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileRed2B_totalTime_le liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.WireTransport (eval1_transport eval2_transport)

local instance instBitCodecBhRangeLocal {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t


/-! ### §4a. `CompQBound1` (`.roQuery` `1689` `P1` Cap) & Per-Kind `MPrimG` Query Bounds (`2 * c_min`) -/

private theorem comp_eval_eq_pure_of_pureEval? {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) {x : t.denote},
      c.pureEval? ρ = some x → c.eval ρ = pure x
  | _, _, .ret e, ρ, _, h => by
    simp only [Comp.pureEval?, Option.some.injEq] at h
    subst h; rfl
  | _, _, .bind c k, ρ, _, h => by
    simp only [Comp.pureEval?, Option.bind_eq_some_iff] at h
    obtain ⟨y, hc, hk⟩ := h
    simp only [Comp.eval, comp_eval_eq_pure_of_pureEval? c ρ hc, pure_bind,
      comp_eval_eq_pure_of_pureEval? k (.cons y ρ) hk]
  | _, _, .ite b c d, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact comp_eval_eq_pure_of_pureEval? d ρ h
    · exact comp_eval_eq_pure_of_pureEval? c ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact comp_eval_eq_pure_of_pureEval? n ρ h
    · exact comp_eval_eq_pure_of_pureEval? s _ h
  | _, _, .caseSum e l r, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact comp_eval_eq_pure_of_pureEval? l _ h
    · exact comp_eval_eq_pure_of_pureEval? r _ h
  | _, _, .sample _ _, _, _, h | _, _, .query _ _, _, _, h | _, _, .iter _ _ _, _, _, h
  | _, _, .findM _ _ _, _, _, h | _, _, .anyM _ _ _, _, _, h | _, _, .mapM _ _ _, _, _, h
  | _, _, .consumeFirstM _ _ _ _, _, _, h | _, _, .foldM _ _ _ _, _, _, h => by
    simp [Comp.pureEval?] at h

private theorem comp_renameM_eval_env {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {u : Ty S₀}
    (c : Comp O I Γ₁ u) {ξ : ∀ ⦃v⦄, Var Γ₁ v → Var Γ₂ v} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃v⦄ (x : Var Γ₁ v), ρ₂.get (ξ x) = ρ₁.get x) :
    (c.renameM ξ).eval ρ₂ = c.eval ρ₁ := by
  induction c generalizing Γ₂ with
  | ret e => simp [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
  | bind c k ihc ihk =>
    simp only [Comp.renameM, Comp.eval, ihc hξ]
    congr 1; funext x
    exact ihk (_root_.ReductionDsl.get_liftRen hξ x)
  | ite b c d ihc ihd =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval b hξ]
    cases b.eval ρ₁
    · exact ihd hξ
    · exact ihc hξ
  | caseOpt e n s ihn ihs =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | none => exact ihn hξ
    | some x => exact ihs (_root_.ReductionDsl.get_liftRen hξ x)
  | caseSum e l r ihl ihr =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | inl x => exact ihl (_root_.ReductionDsl.get_liftRen hξ x)
    | inr y => exact ihr (_root_.ReductionDsl.get_liftRen hξ y)
  | sample s e => dsimp only [Comp.renameM, Comp.eval]; rw [Expr.renameM_eval e hξ]
  | query g e => dsimp only [Comp.renameM, Comp.eval]; rw [Expr.renameM_eval e hξ]
  | iter n e body ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    have hf : (fun a => (body.renameM (_root_.ReductionDsl.liftRen ξ)).eval (.cons a ρ₂)) =
        (fun a => body.eval (.cons a ρ₁)) := by
      funext a; exact ih (_root_.ReductionDsl.get_liftRen hξ a)
    rw [hf]
  | findM K l p ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    congr 1; funext x; exact ih (_root_.ReductionDsl.get_liftRen hξ x)
  | anyM K l p ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    congr 1; funext x; exact ih (_root_.ReductionDsl.get_liftRen hξ x)
  | mapM K l f ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    congr 1; funext x; exact ih (_root_.ReductionDsl.get_liftRen hξ x)
  | consumeFirstM K l p mk ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    have hp : (fun x => (p.renameM (_root_.ReductionDsl.liftRen ξ)).eval (.cons x ρ₂)) =
        (fun x => p.eval (.cons x ρ₁)) := by
      funext x; exact ih (_root_.ReductionDsl.get_liftRen hξ x)
    have hmk : (fun x => (mk.renameM (_root_.ReductionDsl.liftRen ξ)).eval (.cons x ρ₂)) =
        (fun x => mk.eval (.cons x ρ₁)) := by
      funext x; exact Expr.renameM_eval mk (_root_.ReductionDsl.get_liftRen hξ x)
    rw [hp, hmk]
  | foldM K l z f ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
    have hf : (fun x acc =>
        (f.renameM (_root_.ReductionDsl.liftRen (_root_.ReductionDsl.liftRen ξ))).eval
          (.cons x (.cons acc ρ₂))) =
        (fun x acc => f.eval (.cons x (.cons acc ρ₁))) := by
      funext x acc
      exact ih (_root_.ReductionDsl.get_liftRen (_root_.ReductionDsl.get_liftRen hξ acc) x)
    rw [hf]

private theorem get_liftRen_asb_local {S₀ : Sig} {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
    {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) (x : a.denote) :
    ∀ {u} (v : Var (a :: Γ₁) u),
      (Env.cons x ρ₂).get
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
        (Env.cons x ρ₁).get v
  | _, .zero => rfl
  | _, .succ v => hf v

private theorem renExpr_eval_env_local {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    (renExpr f e).eval ρ₂ = e.eval ρ₁ := by
  induction e generalizing Γ₂ with
  | var v => exact hf v
  | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | op _ a ih | len a ih | tconst a ih =>
    simp [renExpr, Expr.eval, ih hf]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    simp [renExpr, Expr.eval, iha hf, ihb hf]
  | tset m i a ihm ihi iha =>
    simp [renExpr, Expr.eval, ihm hf, ihi hf, iha hf]
  | ite c a b ihc iha ihb =>
    simp [renExpr, Expr.eval, ihc hf, iha hf, ihb hf]
  | letE x b ihx ihb =>
    simp [renExpr, Expr.eval, ihx hf, ihb (get_liftRen_asb_local hf (x.eval ρ₁))]
  | caseOpt e n s ihe ihn ihs =>
    simp only [renExpr, Expr.eval, ihe hf]
    cases e.eval ρ₁ with
    | none => exact ihn hf
    | some v => exact ihs (get_liftRen_asb_local hf v)
  | caseSum e l r ihe ihl ihr =>
    simp only [renExpr, Expr.eval, ihe hf]
    cases e.eval ρ₁ with
    | inl x => exact ihl (get_liftRen_asb_local hf x)
    | inr y => exact ihr (get_liftRen_asb_local hf y)
  | findB K l p ihl ihp =>
    simp only [renExpr, Expr.eval, ihl hf]; congr 1; funext x; exact ihp (get_liftRen_asb_local hf x)
  | anyB K l p ihl ihp =>
    simp only [renExpr, Expr.eval, ihl hf]; congr 1; funext x; exact ihp (get_liftRen_asb_local hf x)
  | mapB K l g ihl ihg =>
    simp only [renExpr, Expr.eval, ihl hf]; congr 1; funext x; exact ihg (get_liftRen_asb_local hf x)
  | foldrB K l z g ihl ihz ihg =>
    simp only [renExpr, Expr.eval, ihl hf, ihz hf]
    congr 1; funext x acc; exact ihg (get_liftRen_asb_local (get_liftRen_asb_local hf acc) x)

private theorem renExpr_noExecOpLoop_local {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)}
    {t : Ty S₀} {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    noExecOpLoop (renExpr f e) ρ₂ = noExecOpLoop e ρ₁ := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    simp [renExpr, noExecOpLoop, ih hf]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    simp [renExpr, noExecOpLoop, iha hf, ihb hf]
  | tset m i a ihm ihi iha =>
    simp [renExpr, noExecOpLoop, ihm hf, ihi hf, iha hf]
  | letE x b ihx ihb =>
    simp [renExpr, noExecOpLoop, renExpr_eval_env_local x hf, ihx hf,
      ihb (get_liftRen_asb_local hf (x.eval ρ₁))]
  | ite c a b ihc iha ihb =>
    simp [renExpr, noExecOpLoop, renExpr_eval_env_local c hf, ihc hf, iha hf, ihb hf]
  | caseOpt e n s ihe ihn ihs =>
    simp only [renExpr, noExecOpLoop, renExpr_eval_env_local e hf, ihe hf]
    cases e.eval ρ₁ with
    | none => simp [ihn hf]
    | some v => simp [ihs (get_liftRen_asb_local hf v)]
  | caseSum e l r ihe ihl ihr =>
    simp only [renExpr, noExecOpLoop, renExpr_eval_env_local e hf, ihe hf]
    cases e.eval ρ₁ with
    | inl x => simp [ihl (get_liftRen_asb_local hf x)]
    | inr y => simp [ihr (get_liftRen_asb_local hf y)]

/-- `1×`-cost compositional upper-bound derivation on an *unlifted* `Comp O I Γ u` bounding
tabled op-queries (`wOp` / `modelCls 1`) of `liftC (reSampI I fn) Emb tbl stbl (reSampC fn c)`. -/
inductive CompQBound1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} : ∀ {Γ : List (Ty S₀)} {u : Ty S₀}, Comp O I Γ u → Env Γ → Nat → Prop where
  | static {Γ : List (Ty S₀)} {u : Ty S₀} (c : Comp O I Γ u) (ρ : Env Γ) {D : Nat}
      (h : c.cost ≤ D) :
      CompQBound1 c ρ D
  | bind_ret {Γ : List (Ty S₀)} {t u : Ty S₀} {e : Expr O Γ t} {k : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {D : Nat}
      (hno : noExecOpLoop e ρ = true)
      (hk : CompQBound1 k (.cons (e.eval ρ) ρ) D) :
      CompQBound1 (.bind (.ret e) k) ρ D
  | bind_cost {Γ : List (Ty S₀)} {t u : Ty S₀} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {Dc D : Nat}
      (hc : CompQBound1 c ρ Dc)
      (hD : Dc + k.cost ≤ D) :
      CompQBound1 (.bind c k) ρ D
  | ite {Γ : List (Ty S₀)} {u : Ty S₀} {b : Expr O Γ .bool} {c₁ c₂ : Comp O I Γ u}
      {ρ : Env Γ} {D₁ D₂ D : Nat}
      (hno : noExecOpLoop b ρ = true)
      (h₁ : b.eval ρ = true → CompQBound1 c₁ ρ D₁)
      (h₂ : b.eval ρ = false → CompQBound1 c₂ ρ D₂)
      (hD : (if b.eval ρ then D₁ else D₂) ≤ D) :
      CompQBound1 (.ite b c₁ c₂) ρ D
  | caseSum_inl {Γ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {x : t₁.denote} {D : Nat}
      (hno : noExecOpLoop e ρ = true) (he : e.eval ρ = .inl x)
      (hl : CompQBound1 l (.cons x ρ) D) :
      CompQBound1 (.caseSum e l r) ρ D
  | caseSum_inr {Γ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {y : t₂.denote} {D : Nat}
      (hno : noExecOpLoop e ρ = true) (he : e.eval ρ = .inr y)
      (hr : CompQBound1 r (.cons y ρ) D) :
      CompQBound1 (.caseSum e l r) ρ D

private theorem CompQBound1.renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ₁ u} {ρ₁ : Env Γ₁} {D : Nat}
    (h : CompQBound1 c ρ₁ D) (f : ∀ {v}, Var Γ₁ v → Var Γ₂ v) {ρ₂ : Env Γ₂}
    (hf : ∀ {v} (x : Var Γ₁ v), ρ₂.get (f x) = ρ₁.get x) :
    CompQBound1 (renComp f c) ρ₂ D := by
  induction h generalizing Γ₂ with
  | static c _ hD => exact .static _ ρ₂ (by rw [renComp_cost]; exact hD)
  | bind_ret hno _ ihk =>
    refine .bind_ret (by rw [renExpr_noExecOpLoop_local _ hf]; exact hno) ?_
    rw [renExpr_eval_env_local _ hf]
    exact ihk _ (get_liftRen_asb_local hf _)
  | bind_cost _ hD ihc => exact .bind_cost (ihc f hf) (by rw [renComp_cost]; exact hD)
  | ite hno _ _ hD ih₁ ih₂ =>
    refine .ite (by rw [renExpr_noExecOpLoop_local _ hf]; exact hno)
      (fun hb => ih₁ (by rwa [renExpr_eval_env_local _ hf] at hb) f hf)
      (fun hb => ih₂ (by rwa [renExpr_eval_env_local _ hf] at hb) f hf) ?_
    rwa [renExpr_eval_env_local _ hf]
  | caseSum_inl hno he _ ihl =>
    exact .caseSum_inl (by rw [renExpr_noExecOpLoop_local _ hf]; exact hno)
      (by rw [renExpr_eval_env_local _ hf]; exact he)
      (ihl _ (get_liftRen_asb_local hf _))
  | caseSum_inr hno he _ ihr =>
    exact .caseSum_inr (by rw [renExpr_noExecOpLoop_local _ hf]; exact hno)
      (by rw [renExpr_eval_env_local _ hf]; exact he)
      (ihr _ (get_liftRen_asb_local hf _))

theorem isQueryBoundP_liftC_reSampC_of_compQBound1 {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (fn : SampFn I)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (reSampI I fn) T')
    (P_q : T'.Domain → Prop) [DecidablePred P_q]
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (hwTag : ∀ g z, P_q ((withOpQ (reSampI I fn) Emb tbl stbl).enc g z) →
      1 ≤ wOp (reSampI I fn) Emb tbl stbl g)
    (hU : ∀ m', ((withOpQ (reSampI I fn) Emb tbl stbl).fwdU m').IsQueryBoundP P_q 0)
    {Γ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ u} {ρ : Env Γ} {D : Nat}
    (h : CompQBound1 c ρ D) :
    IsQueryBoundP ((liftC (reSampI I fn) Emb tbl stbl (reSampC fn c)).eval ρ) P_q D := by
  have hStatic : ∀ {Γ' : List (Ty S₀)} {u' : Ty S₀} (c0 : Comp O I Γ' u') (ρ0 : Env Γ'),
      IsQueryBoundP ((liftC (reSampI I fn) Emb tbl stbl (reSampC fn c0)).eval ρ0) P_q c0.cost := by
    intro Γ' u' c0 ρ0
    exact (Comp.queryBound_eval P_q (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) hwTag hU
      (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c0)) ρ0).mono
      ((liftC_queries_wOp_le_cost hcost (reSampC fn c0)).trans (cost_reSampC fn c0).le)
  induction h with
  | static c ρ hD => exact (hStatic c ρ).mono hD
  | @bind_ret _ _ _ e k ρ0 _ hno _ ihk =>
    have hev := comp_eval_eq_pure_of_pureEval? _ ρ0
      (liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e ρ0 hno).1
    dsimp only [reSampC, liftC, Comp.eval]
    rw [hev, pure_bind]
    exact ihk
  | @bind_cost _ _ _ c0 k0 ρ0 _ _ _ hD ihc =>
    dsimp only [reSampC, liftC, Comp.eval]
    exact (isQueryBoundP_bind ihc (fun x _ => hStatic k0 (.cons x ρ0))).mono hD
  | @ite Γ0 _ b0 c₁ c₂ ρ0 D₁ D₂ D0 hno _ _ hD ih₁ ih₂ =>
    have hev := comp_eval_eq_pure_of_pureEval? _ ρ0
      (liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl b0 ρ0 hno).1
    dsimp only [reSampC, liftC]
    split_ifs with hqf
    · dsimp only [Comp.eval]
      cases hbv : b0.eval ρ0
      · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hD ⊢; exact (ih₂ hbv).mono hD
      · simp only [hbv, ↓reduceIte] at hD ⊢; exact (ih₁ hbv).mono hD
    · dsimp only [Comp.eval]
      rw [hev, pure_bind]
      cases hbv : b0.eval ρ0
      · simp only [hbv, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hD ⊢
        dsimp only [Comp.wk1]
        have hren : ∀ ⦃w0⦄ (v : Var Γ0 w0),
            (Env.cons (t := Ty.bool) false ρ0).get (Var.succ v) = ρ0.get v :=
          fun ⦃_⦄ _ => rfl
        rw [comp_renameM_eval_env _ hren]
        exact (ih₂ hbv).mono hD
      · simp only [hbv, Expr.eval, Env.get, ↓reduceIte] at hD ⊢
        dsimp only [Comp.wk1]
        have hren : ∀ ⦃w0⦄ (v : Var Γ0 w0),
            (Env.cons (t := Ty.bool) true ρ0).get (Var.succ v) = ρ0.get v :=
          fun ⦃_⦄ _ => rfl
        rw [comp_renameM_eval_env _ hren]
        exact (ih₁ hbv).mono hD
  | @caseSum_inl Γ0 t₁ t₂ _ e0 l0 r0 ρ0 x0 D0 hno he _ ihl =>
    have hev := comp_eval_eq_pure_of_pureEval? _ ρ0
      (liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno).1
    dsimp only [reSampC, liftC]
    split_ifs with hqf
    · dsimp only [Comp.eval]; rw [he]; exact ihl
    · dsimp only [Comp.eval]
      rw [hev, pure_bind, he]
      simp only [Expr.eval, Env.get]
      have hren : ∀ ⦃w0⦄ (v : Var (t₁ :: Γ0) w0),
          (Env.cons (t := t₁) x0 (Env.cons (t := Ty.sum t₁ t₂) (Sum.inl x0) ρ0)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : Var Γ0 _) => Var.succ z) v) =
          (Env.cons x0 ρ0).get v := by
        intro w0 v; cases v <;> rfl
      rw [comp_renameM_eval_env _ hren]
      exact ihl
  | @caseSum_inr Γ0 t₁ t₂ _ e0 l0 r0 ρ0 y0 D0 hno he _ ihr =>
    have hev := comp_eval_eq_pure_of_pureEval? _ ρ0
      (liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno).1
    dsimp only [reSampC, liftC]
    split_ifs with hqf
    · dsimp only [Comp.eval]; rw [he]; exact ihr
    · dsimp only [Comp.eval]
      rw [hev, pure_bind, he]
      simp only [Expr.eval, Env.get]
      have hren : ∀ ⦃w0⦄ (v : Var (t₂ :: Γ0) w0),
          (Env.cons (t := t₂) y0 (Env.cons (t := Ty.sum t₁ t₂) (Sum.inr y0) ρ0)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : Var Γ0 _) => Var.succ z) v) =
          (Env.cons y0 ρ0).get v := by
        intro w0 v; cases v <;> rfl
      rw [comp_renameM_eval_env _ hren]
      exact ihr

private theorem liftE2EExpr_kiQueryOkE_roQuery_noExecOpLoop_local
    {S : Setup} {Pt : Type} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins nInst : ℕ)
    (d : (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt).denote)
    (sec : _root_.SignalPqxdh.Bytes) :
    let τ0 : Ty (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
      .prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)
    let e := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (Γ := [τ0])
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE (S := S) (ℓ := ℓ) (P := P) (C := C)
        (K := K) (decT := decT) (encT := encT) nPrins nInst (Γ := [τ0])
        (.fst (.var .zero)) (.snd (.var .zero)))
    noExecOpLoop e (.cons (d, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil) =
      true := by
  dsimp only
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE
    Computational.Proofs.E2E.Dsl.E2EStateRepr.bhDrvKiQueryOkE
  simp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAcceptHdr?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsTestSession?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptNoOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsCorruptIK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR4,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR6,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR8,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR9, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR10,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isNoneE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, keyIndQenc, Expr.v0,
    Expr.eval, Env.get, noExecOpLoop, Bool.not_false, Bool.not_true, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]

private theorem pqxdh1KeyRealStepClampedC_roQuery_compQBound1 {S : Setup}
    {Pt : Type} {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qTot : ℕ)
    (σv : (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)).denote)
    (sec : _root_.SignalPqxdh.Bytes) :
    CompQBound1
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K
          decT encT
          (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ)
          qTot
          (Γ := [.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
            (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)])
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt (.fst .v0)) (.snd .v0)))
      (.cons (σv, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil :
        Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt)
          [.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
            (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)]))
      200 := by
  unfold Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedG
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG
  simp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt, Expr.v0,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine .bind_ret rfl (.bind_ret rfl ?_)
  refine .caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl ?_))
  refine .caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl ?_))
  refine .caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl ?_))
  refine .caseSum_inl rfl rfl (.static _ _ ?_)
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimBranches.ro1KeyRealB,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.rsE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.rDrKeyE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2eCryptoOp]
  rw [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp_cost]
  dsimp only [Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePrimOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eCryptoOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.cost, Ops.sum,
    Sum.elim, Comp.cost, Expr.cost]
  omega

private theorem kiStepHaltedClampedC_roQuery_compQBound1 {S : Setup} {Pt : Type} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart : ℕ) (b : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (sec : _root_.SignalPqxdh.Bytes)
    (hσ : noExecOpLoop σE ρ = true) (hkq0 : noExecOpLoop kqE ρ = true)
    (hkq : kqE.eval ρ = keyIndQenc (.roQuery sec)) :
    CompQBound1
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC
        (S := S) (Pt := Pt) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        qStart b σE kqE)
      ρ 1550 := by
  let nInst := min qStart (min b.q_total S.N_send_tot)
  let τ0 : Ty (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
    .prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)
  let τr : Ty (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
    .prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)
  let ρ_b : Env
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) [τ0]) :=
    .cons (σE.eval ρ, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil
  have hOkNo := liftE2EExpr_kiQueryOkE_roQuery_noExecOpLoop_local
    (S := S) (Pt := Pt) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    b.q_total nInst (σE.eval ρ) sec
  let kMir : Comp
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ)
      [τr, τ0]
      (.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)) :=
    .ret (.pair (.fst .v0)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE
        (Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetStE (.fst (.var (.succ .zero))) (.snd .v0))
        (.snd (.var (.succ .zero))) (.fst .v0)))
  have hset := Computational.Proofs.E2E.Dsl.M3Interfaces.cost_drvSetStE
    (O := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
    (S := S) (ℓ := ℓ) (Γ := [τr, τ0]) (.fst (.var (.succ .zero))) (.snd .v0)
  have hmir := Computational.Proofs.E2E.Dsl.E2EStateRepr.cost_bhE2EMirrorE
    (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := [τr, τ0])
    (Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetStE (.fst (.var (.succ .zero))) (.snd .v0))
    (.snd (.var (.succ .zero))) (.fst .v0)
  have hkMir : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
      kMir).cost ≤ 1250 := by
    rw [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp_cost]
    dsimp only [kMir, Comp.cost, Expr.cost, Expr.v0] at hset hmir ⊢
    omega
  have hBody : CompQBound1
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
          (P := P) (C := C) (K := K) (decT := decT) (encT := encT) qStart b))
      ρ_b 1500 := by
    change CompQBound1
      (Comp.ite
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE b.q_total nInst (.fst .v0)
            (.snd .v0)))
        (Comp.bind
          (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K
              decT encT
              (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ)
              b.q_total (Γ := [τ0])
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt (.fst .v0)) (.snd .v0)))
          (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) kMir))
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
          (Comp.ret
            (O := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
            (I := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ)
            (Γ := [τ0])
            (t := .prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))
            (.pair (.inl .unit) (.fst .v0)))))
      ρ_b 1500
    refine .ite hOkNo
      (fun _ => .bind_cost (pqxdh1KeyRealStepClampedC_roQuery_compQBound1 b.q_total (σE.eval ρ) sec)
        (D := 1460) (by omega))
      (fun _ => .static _ _ (D := 20) (by
        rw [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp_cost]
        simp only [Comp.cost, Expr.cost, Expr.v0]; omega))
      (by split_ifs <;> omega)
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp]
  refine .bind_cost (Dc := 1500)
    (.bind_ret (by simp [noExecOpLoop, hσ, hkq0]) ?_)
    (by simp only [Comp.cost, Expr.cost, Expr.v0]; omega)
  dsimp only [Expr.eval]
  rw [hkq]
  exact hBody.renComp wk1Ren (fun {v} x => by cases x with | zero => rfl | succ w => nomatch w)

private theorem redsHalted_prefixRed_roQuery_compQBound1 (S : Setup) (ℓ : ℕ) (Pt : Type)
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).σ.denote)
    (sec : _root_.SignalPqxdh.Bytes) :
    CompQBound1
        ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePre
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil))
        1689 ∧
      CompQBound1
        ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePost
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil))
        1689 := by
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted]
  constructor
  · dsimp only [Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted,
      Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC,
      Computational.Proofs.E2E.Dsl.CompositionHaltedReds.prefixSubprogramsHalted]
    refine .caseSum_inl rfl rfl (.caseSum_inl rfl rfl ?_)
    refine .bind_cost (Dc := 1600)
      (.bind_ret rfl
        (.bind_cost
          (kiStepHaltedClampedC_roQuery_compQBound1 qStart b_on (.fst (.fst .v0)) (.snd .v0) _
            sec rfl rfl rfl)
          (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega)))
      (by simp only [Comp.cost, Expr.cost, Expr.v0]; omega)
  · dsimp only [Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted,
      Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC,
      Computational.Proofs.E2E.Dsl.CompositionHaltedReds.prefixSubprogramsHalted]
    refine .caseSum_inl rfl rfl (.caseSum_inl rfl rfl ?_)
    exact .bind_ret rfl
      (.bind_cost
        (kiStepHaltedClampedC_roQuery_compQBound1 qStart b_on (.fst (.fst .v0)) (.snd .v0) _
          sec rfl rfl rfl)
        (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega))

theorem modelCls1_modelE_eq_false_local {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    (i : ℕ ⊕ ιW) : modelCls ℓ Pt ιW 1 ((modelE ℓ Pt W).emb i) = false := by
  cases i <;> rfl

theorem isQueryBoundP_false_zero_local {ι₀ : Type} {spec₀ : OracleSpec ι₀} {α : Type}
    (X : OracleComp spec₀ α) : X.IsQueryBoundP (fun _ => False) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl id, fun u => by simp [ih u]⟩

private theorem paused_qb_of_mem_support_run1_local {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src]
    {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ},
      oa.IsQueryBoundP P_src q →
      ∀ (fuel : ℕ) (s : R.σ.denote) (t : κ) (c : ch.denote) (p : R.π.denote)
        (s' : R.σ.denote) (cont : G t → OracleComp (unifSpec + G) α),
        Mid.paused t c p s' cont ∈ support (R.run1 dflt oa fuel s) →
        ∀ v, (cont v).IsQueryBoundP P_src q := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _ _ _ _ _ hmem
    simp [TwoStageCostedReduction.run1] at hmem
  | query_bind q_oa mx ih =>
    intro q hq fuel s t c p s' cont hmem
    rw [isQueryBoundP_query_bind_iff] at hq
    have hmx : ∀ u, (mx u).IsQueryBoundP P_src q := by
      intro u
      by_cases hp : P_src q_oa
      · simp only [hp, ↓reduceIte] at hq; exact (hq.2 u).mono (by omega)
      · simp only [hp, ↓reduceIte] at hq; exact hq.2 u
    rcases q_oa with _ | g
    · simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hmem
      obtain ⟨u, -, hmem⟩ := hmem
      exact ih u (hmx u) fuel s t c p s' cont hmem
    · cases fuel with
      | zero => simp [TwoStageCostedReduction.run1] at hmem
      | succ f =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hmem
        obtain ⟨res, -, hmem⟩ := hmem
        rcases res with ⟨v, s₁⟩ | ⟨c₁, p₁, s₁⟩
        · exact ih (Cd.rdec g v) (hmx _) f s₁ t c p s' cont hmem
        · simp only [support_pure, Set.mem_singleton_iff, Mid.paused.injEq] at hmem
          obtain ⟨rfl, -, -, -, hcont⟩ := hmem
          cases hcont
          exact hmx

private theorem paused_qb_of_mem_support_eval1_local {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src]
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) (q : ℕ)
    (hAdv : ∀ a, (Adv a).IsQueryBoundP P_src q)
    (c0 : ch.denote) (t : κ) (c : ch.denote) (p : R.π.denote)
    (s' : R.σ.denote) (cont : G t → OracleComp (unifSpec + G) aOut.denote)
    (hmem : (c0, Mid.paused t c p s' cont) ∈ support (R.eval1 Adv x fuel dflt)) :
    ∀ v, (cont v).IsQueryBoundP P_src q := by
  dsimp only [TwoStageCostedReduction.eval1] at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨a0, s0⟩, -, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨m0, hm0, hmem⟩ := hmem
  cases m0 with
  | done _ _ =>
    dsimp only at hmem
    rw [mem_support_bind_iff] at hmem
    obtain ⟨_, -, hmem⟩ := hmem
    rw [support_pure, Set.mem_singleton_iff] at hmem
    cases Prod.mk.inj hmem |>.2
  | paused _ _ _ _ _ =>
    dsimp only at hmem
    rw [support_pure, Set.mem_singleton_iff] at hmem
    have hInj := Prod.mk.inj hmem |>.2
    rw [← hInj] at hm0
    exact paused_qb_of_mem_support_run1_local R dflt (hAdv a0) fuel s0 t c p s' cont hm0

private theorem support_simulateQ_mem_local {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type}
    (mx : OracleComp spec₁ α) {a : α} (ha : a ∈ support (simulateQ impl mx)) :
    a ∈ support mx := by
  revert a
  induction mx using OracleComp.inductionOn with
  | pure x =>
    intro a ha
    rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ha
    subst ha; simp
  | query_bind q k ih =>
    intro a ha
    rw [simulateQ_query_bind, mem_support_bind_iff] at ha
    obtain ⟨u, -, hau⟩ := ha
    rw [mem_support_bind_iff]
    exact ⟨u, by simp; trivial, ih u hau⟩

private theorem run1_twoKind_qb {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} [BitCodec G.Domain]
    {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (game : GameWireCodec G) (hKind01 : ∀ t : G.Domain, game.kind t = 0 ∨ game.kind t = 1)
    (P_tgt : T.Domain → Prop) [DecidablePred P_tgt]
    (hU : ∀ m', (I.fwdU m').IsQueryBoundP P_tgt 0)
    (M₀ M₁ : ℕ)
    (hStep : ∀ (t : G.Domain) (s : R.σ.denote),
      IsQueryBoundP (R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil))) P_tgt
        (if game.kind t = 0 then M₀ else M₁))
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote) :
    ∀ {c₀ c₁ : ℕ},
      oa.IsQueryBoundP (fun q => isGameKind game 0 q = true) c₀ →
      oa.IsQueryBoundP (fun q => isGameKind game 1 q = true) c₁ →
      ∀ (fuel : ℕ) (s : R.σ.denote),
        IsQueryBoundP (R.run1 dflt oa fuel s) P_tgt (c₀ * M₀ + c₁ * M₁) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro c₀ c₁ _ _ fuel s
    simp only [TwoStageCostedReduction.run1, construct_pure]
    exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)
  | query_bind q mx ih =>
    intro c₀ c₁ h0 h1 fuel s
    rw [isQueryBoundP_query_bind_iff] at h0 h1
    rcases q with u | t
    · simp only [TwoStageCostedReduction.run1, construct_query_bind]
      simp only [isGameKind, Bool.false_eq_true, ↓reduceIte] at h0 h1
      exact (isQueryBoundP_bind (hU u) fun v _ => ih v (h0.2 v) (h1.2 v) fuel s).mono (by omega)
    · cases fuel with
      | zero =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind]
        exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)
      | succ f =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind]
        rcases hKind01 t with hk0 | hk1
        · have hg0 : isGameKind game 0 (.inr t) = true := by simp [isGameKind, hk0]
          have hg1 : isGameKind game 1 (.inr t) = false := by simp [isGameKind, hk0]
          have hc0_pos : 0 < c₀ := h0.1.resolve_left (not_not.mpr hg0)
          simp only [hg0, ↓reduceIte] at h0
          simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h1
          have hSt := hStep t s
          simp only [hk0, ↓reduceIte] at hSt
          have hmul : M₀ + ((c₀ - 1) * M₀ + c₁ * M₁) ≤ c₀ * M₀ + c₁ * M₁ := by
            have hsub : (c₀ - 1 + 1) * M₀ = (c₀ - 1) * M₀ + M₀ := Nat.succ_mul _ _
            rw [Nat.sub_add_cancel hc0_pos] at hsub
            omega
          refine (isQueryBoundP_bind hSt ?_).mono hmul
          rintro (⟨v, s₁⟩ | ⟨c_p, p_p, s₁⟩) _
          · exact ih (Cd.rdec t v) (h0.2 _) (h1.2 _) f s₁
          · exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)
        · have hg0 : isGameKind game 0 (.inr t) = false := by simp [isGameKind, hk1]
          have hg1 : isGameKind game 1 (.inr t) = true := by simp [isGameKind, hk1]
          have hc1_pos : 0 < c₁ := h1.1.resolve_left (not_not.mpr hg1)
          simp only [hg0, Bool.false_eq_true, ↓reduceIte] at h0
          simp only [hg1, ↓reduceIte] at h1
          have hSt := hStep t s
          simp only [hk1, Nat.one_ne_zero, ↓reduceIte] at hSt
          have hmul : M₁ + (c₀ * M₀ + (c₁ - 1) * M₁) ≤ c₀ * M₀ + c₁ * M₁ := by
            have hsub : (c₁ - 1 + 1) * M₁ = (c₁ - 1) * M₁ + M₁ := Nat.succ_mul _ _
            rw [Nat.sub_add_cancel hc1_pos] at hsub
            omega
          refine (isQueryBoundP_bind hSt ?_).mono hmul
          rintro (⟨v, s₁⟩ | ⟨c_p, p_p, s₁⟩) _
          · exact ih (Cd.rdec t v) (h0.2 _) (h1.2 _) f s₁
          · exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)

private theorem runFuel_twoKind_qb {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} [BitCodec G.Domain]
    {Cd : GameCodec S₀ G} {aOut σ : Ty S₀}
    (cPost : Comp O I [σ, Cd.Q] (.prod Cd.R σ))
    (game : GameWireCodec G) (hKind01 : ∀ t : G.Domain, game.kind t = 0 ∨ game.kind t = 1)
    (P_tgt : T.Domain → Prop) [DecidablePred P_tgt]
    (hU : ∀ m', (I.fwdU m').IsQueryBoundP P_tgt 0)
    (M₀ M₁ : ℕ)
    (hStep : ∀ (t : G.Domain) (s : σ.denote),
      IsQueryBoundP (cPost.eval (.cons s (.cons (Cd.qenc t) .nil))) P_tgt
        (if game.kind t = 0 then M₀ else M₁))
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote) :
    ∀ {c₀ c₁ : ℕ},
      oa.IsQueryBoundP (fun q => isGameKind game 0 q = true) c₀ →
      oa.IsQueryBoundP (fun q => isGameKind game 1 q = true) c₁ →
      ∀ (fuel : ℕ) (s : σ.denote),
        IsQueryBoundP (runFuel (C := Cd) cPost dflt oa fuel s) P_tgt (c₀ * M₀ + c₁ * M₁) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro c₀ c₁ _ _ fuel s
    cases fuel <;> exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)
  | query_bind q mx ih =>
    intro c₀ c₁ h0 h1 fuel s
    rw [isQueryBoundP_query_bind_iff] at h0 h1
    rcases q with u | t
    · simp only [runFuel, construct_query_bind]
      simp only [isGameKind, Bool.false_eq_true, ↓reduceIte] at h0 h1
      exact (isQueryBoundP_bind (hU u) fun v _ => ih v (h0.2 v) (h1.2 v) fuel s).mono (by omega)
    · cases fuel with
      | zero =>
        simp only [runFuel, construct_query_bind]
        exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)
      | succ f =>
        simp only [runFuel, construct_query_bind]
        rcases hKind01 t with hk0 | hk1
        · have hg0 : isGameKind game 0 (.inr t) = true := by simp [isGameKind, hk0]
          have hg1 : isGameKind game 1 (.inr t) = false := by simp [isGameKind, hk0]
          have hc0_pos : 0 < c₀ := h0.1.resolve_left (not_not.mpr hg0)
          simp only [hg0, ↓reduceIte] at h0
          simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h1
          have hSt := hStep t s
          simp only [hk0, ↓reduceIte] at hSt
          have hmul : M₀ + ((c₀ - 1) * M₀ + c₁ * M₁) ≤ c₀ * M₀ + c₁ * M₁ := by
            have hsub : (c₀ - 1 + 1) * M₀ = (c₀ - 1) * M₀ + M₀ := Nat.succ_mul _ _
            rw [Nat.sub_add_cancel hc0_pos] at hsub
            omega
          exact (isQueryBoundP_bind hSt fun pr _ =>
            ih (Cd.rdec t pr.1) (h0.2 _) (h1.2 _) f pr.2).mono hmul
        · have hg0 : isGameKind game 0 (.inr t) = false := by simp [isGameKind, hk1]
          have hg1 : isGameKind game 1 (.inr t) = true := by simp [isGameKind, hk1]
          have hc1_pos : 0 < c₁ := h1.1.resolve_left (not_not.mpr hg1)
          simp only [hg0, Bool.false_eq_true, ↓reduceIte] at h0
          simp only [hg1, ↓reduceIte] at h1
          have hSt := hStep t s
          simp only [hk1, Nat.one_ne_zero, ↓reduceIte] at hSt
          have hmul : M₁ + (c₀ * M₀ + (c₁ - 1) * M₁) ≤ c₀ * M₀ + c₁ * M₁ := by
            have hsub : (c₁ - 1 + 1) * M₁ = (c₁ - 1) * M₁ + M₁ := Nat.succ_mul _ _
            rw [Nat.sub_add_cancel hc1_pos] at hsub
            omega
          exact (isQueryBoundP_bind hSt fun pr _ =>
            ih (Cd.rdec t pr.1) (h0.2 _) (h1.2 _) f pr.2).mono hmul

private theorem pureifyRed2_phases_eval {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R) :
    (∀ ρ, (pureifyRed2 R h).init.eval ρ = R.init.eval ρ) ∧
    (∀ ρ, (pureifyRed2 R h).handlePre.eval ρ = R.handlePre.eval ρ) ∧
    (∀ ρ, (pureifyRed2 R h).chDone.eval ρ = R.chDone.eval ρ) ∧
    (∀ ρ, (pureifyRed2 R h).resume.eval ρ = R.resume.eval ρ) ∧
    (∀ ρ, (pureifyRed2 R h).handlePost.eval ρ = R.handlePost.eval ρ) ∧
    (∀ ρ, (pureifyRed2 R h).finish.eval ρ = R.finish.eval ρ) :=
  ⟨fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ),
   fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ),
   fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ),
   fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ),
   fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ),
   fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)⟩

theorem guardPure_liftPure_phases_eval {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    let fn := e2eSessionReSampFn ℓ Pt w hw0
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 MP (withCodec2Sat w (reSampR2 fn R)))
    (∀ ρ : Env [.unit],
      RpG.init.eval ρ = (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
          (reSampC fn R.init))).eval ρ) ∧
    (∀ ρ : Env [R.σ, .bool],
      RpG.chDone.eval ρ = (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
          (reSampC fn R.chDone))).eval ρ) ∧
    (∀ ρ : Env [R.σ, R.π, .bool],
      RpG.resume.eval ρ = (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
          (reSampC fn R.resume))).eval ρ) ∧
    (∀ ρ : Env [R.σ, .bool, .bool],
      RpG.finish.eval ρ = (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
          (reSampC fn R.finish))).eval ρ) ∧
    (∀ (s : R.σ.denote) (q : ((e2eTargetGameCodecSat S ℓ Pt w).Q).denote),
      RpG.handlePre.eval (.cons s (.cons q .nil)) =
        if (qEncBundle32OkPureE S ℓ Pt).eval (.cons s (.cons q .nil)) = true then
          (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
            (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
              (reSampC fn R.handlePre))).eval (.cons s (.cons q .nil))
        else
          pure (Expr.eval (O := atomicPureOps ℓ Pt)
            (Expr.inl (Expr.pair (Expr.inl (Expr.inl (Expr.inl Expr.unit))) (Expr.var Var.zero)))
            (.cons s (.cons q .nil)))) ∧
    (∀ (s : R.σ.denote) (q : ((e2eTargetGameCodecSat S ℓ Pt w).Q).denote),
      RpG.handlePost.eval (.cons s (.cons q .nil)) =
        if (qEncBundle32OkPureE S ℓ Pt).eval (.cons s (.cons q .nil)) = true then
          (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
            (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
              (reSampC fn R.handlePost))).eval (.cons s (.cons q .nil))
        else
          pure (Expr.eval (O := atomicPureOps ℓ Pt)
            (Expr.pair (Expr.inl (Expr.inl (Expr.inl Expr.unit))) (Expr.var Var.zero))
            (.cons s (.cons q .nil)))) := by
  intro fn I RpG
  have hPur := pureifyRed2_phases_eval
    (liftRestRed2 I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) (e2eRest ℓ Pt (SessG ℓ)) (withCodec2Sat w (reSampR2 fn R)))
    (red2Ops_isPure_liftRestRed2 MP (withCodec2Sat w (reSampR2 fn R)))
  refine ⟨fun ρ => hPur.1 ρ, fun ρ => hPur.2.2.1 ρ, fun ρ => hPur.2.2.2.1 ρ,
    fun ρ => hPur.2.2.2.2.2 ρ, fun s q => ?_, fun s q => ?_⟩
  · dsimp only [RpG, guardPurePrefixRed2, Comp.eval]
    exact ite_congr rfl (fun _ => hPur.2.1 (.cons s (.cons q .nil))) (fun _ => rfl)
  · dsimp only [RpG, guardPurePrefixRed2, Comp.eval]
    exact ite_congr rfl (fun _ => hPur.2.2.2.2.1 (.cons s (.cons q .nil))) (fun _ => rfl)

private theorem eval_costs_le_2cK_scalar {ci cc cr cf c0 MO c1 cK : ℕ}
    (h : (ci + cc + cr + cf) + c0 * MO + c1 * 1689 ≤ 2 * cK) :
    ci + ((c0 * MO + c1 * 1689) + cc) ≤ 2 * cK ∧
    cf ≤ 2 * cK ∧
    cr + ((c0 * MO + c1 * 1689) + cf) ≤ 2 * cK := by
  exact ⟨by omega, by omega, by omega⟩

theorem roQuery_compQBound1_for_orig (S : Setup) (ℓ : ℕ) (Pt : Type)
    (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (R_orig : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hR_orig : R_orig = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k)
    (s : R_orig.σ.denote) (sec : _root_.SignalPqxdh.Bytes) :
    CompQBound1 R_orig.handlePre
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil))
        1689 ∧
      CompQBound1 R_orig.handlePost
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil))
        1689 := by
  subst hR_orig
  exact redsHalted_prefixRed_roQuery_compQBound1 S ℓ Pt MP.P MP.sp.C MP.sp.K
    MP.sp.decT MP.sp.encT qep b qStart qDR qInst k s sec

theorem unlifted_costs_le_for_orig (S : Setup) (ℓ : ℕ) (Pt : Type)
    (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (R_orig : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hR_orig : R_orig = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).prefixRed k) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let cnt := bhKindCounts b qStart qDR
    (R_orig.init.cost + R_orig.chDone.cost + R_orig.resume.cost + R_orig.finish.cost) +
      cnt 0 * max R_orig.handlePre.cost R_orig.handlePost.cost + cnt 1 * 1689 ≤
      2 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  subst hR_orig
  exact redsHalted_prefixRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
    MP.sp.decT MP.sp.encT b qStart qs hk

/-- Per-kind `modelCls 1` (`MPrimG`) query bound `2 * bhE2ECostBudgetByKindN` on both
`Rp'.eval1` and `Rp'.eval2` under `AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa`. -/
private theorem haltedPurePrefixRed2Guarded_modelCls1_byKind {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hAGB : AdvGameBounded (prefixWire S ℓ Pt).game
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)) nIO oa) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let P1 := fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
    IsQueryBoundP (Rp'.eval1 (fun _ => oa) () qTot false) P1 (2 * c_K) ∧
      ∀ p ∈ support (Rp'.eval1 (fun _ => oa) () qTot false),
        ∀ flip : Bool, IsQueryBoundP (Rp'.eval2 p.2 flip qTot false) P1 (2 * c_K) := by
  subst hRp'
  intro qDR qInst qTot c_K P1
  let fn := e2eSessionReSampFn ℓ Pt w hw0
  let I := e2eSessionTargetIfaceR ℓ Pt w hw0
  obtain ⟨R_orig, hR_orig⟩ : ∃ R_orig,
      R_orig = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k := ⟨_, rfl⟩
  let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 MP (withCodec2Sat w (reSampR2 fn R_orig)))
  have hRpG_eq : haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k = RpG := by
    subst hR_orig; rfl
  rw [hRpG_eq]
  obtain ⟨hEvI, hEvC, hEvR, hEvF, hEvP, hEvO⟩ :=
    guardPure_liftPure_phases_eval (S := S) MP hw0 R_orig
  let MO := max R_orig.handlePre.cost R_orig.handlePost.cost
  let counts := bhKindCounts b qStart qDR
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have hcost : ∀ o io, modelRawTbl ℓ Pt (SessG ℓ) MP o = some io →
      1 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost o :=
    fun o io hio => (htbl o io hio).1
  have hwTag_op : ∀ g z,
      P1 ((withOpQ I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).enc g z) →
      1 ≤ wOp I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) g := by
    rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
    · exact le_rfl
    · cases hs
    · change modelCls ℓ Pt (SessG ℓ).Domain 1 ((modelE ℓ Pt (SessG ℓ)).emb (I.enc g z)) = true at hp
      exact absurd hp (by simp [modelCls1_modelE_eq_false_local])
  have hU_op : ∀ m', ((withOpQ I (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).fwdU m').IsQueryBoundP P1 0 :=
    fwdU_withOpQ_isQueryBoundP_zero P1
      (fun m'' => by
        dsimp only [P1]
        simp only [modelCls1_modelE_eq_false_local, Bool.false_eq_true]
        exact isQueryBoundP_false_zero_local (I.fwdU m''))
  have hU_lift : ∀ m', ((prefixLiftIface ℓ Pt MP w hw0).fwdU m').IsQueryBoundP P1 0 := hU_op
  have hLiftedStatic : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (c0 : Comp _ (e2eSessionTargetIface ℓ Pt) Γ u) (ρ : Env Γ),
      IsQueryBoundP
        ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
          (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
            (reSampC fn c0))).eval ρ)
        P1 c0.cost := by
    intro Γ u c0 ρ
    rw [Comp.inlR_eval]
    exact isQueryBoundP_liftC_reSampC_of_compQBound1 fn (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) P1 hcost hwTag_op hU_op (.static c0 ρ le_rfl)
  have hInit_qb : ∀ ρ, IsQueryBoundP (RpG.init.eval ρ) P1 R_orig.init.cost := by
    intro ρ; rw [hEvI ρ]; exact hLiftedStatic R_orig.init ρ
  have hCd_qb : ∀ ρ, IsQueryBoundP (RpG.chDone.eval ρ) P1 R_orig.chDone.cost := by
    intro ρ; rw [hEvC ρ]; exact hLiftedStatic R_orig.chDone ρ
  have hRes_qb : ∀ ρ, IsQueryBoundP (RpG.resume.eval ρ) P1 R_orig.resume.cost := by
    intro ρ; rw [hEvR ρ]; exact hLiftedStatic R_orig.resume ρ
  have hFin_qb : ∀ ρ, IsQueryBoundP (RpG.finish.eval ρ) P1 R_orig.finish.cost := by
    intro ρ; rw [hEvF ρ]; exact hLiftedStatic R_orig.finish ρ
  have hKind01_t : ∀ t : (BhG S ℓ).Domain,
      (prefixWire S ℓ Pt).game.kind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
    rintro ((kq | _) | _)
    · cases kq with
      | roQuery sec => exact Or.inr ⟨sec, rfl⟩
      | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  have hKind01_game : ∀ t : (BhG S ℓ).Domain,
      (prefixWire S ℓ Pt).game.kind t = 0 ∨ (prefixWire S ℓ Pt).game.kind t = 1 := by
    intro t
    rcases hKind01_t t with hk0 | ⟨sec, rfl⟩
    · exact Or.inl hk0
    · exact Or.inr rfl
  have hPre_qb : ∀ (t : (BhG S ℓ).Domain) (s : R_orig.σ.denote),
      IsQueryBoundP (RpG.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if (prefixWire S ℓ Pt).game.kind t = 0 then MO else 1689) := by
    intro t s
    rw [hEvP s ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)]
    by_cases hb : (qEncBundle32OkPureE S ℓ Pt).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) = true
    · simp only [hb, ↓reduceIte]
      rcases hKind01_t t with hk0 | ⟨sec, rfl⟩
      · simp only [hk0, ↓reduceIte]
        exact (hLiftedStatic R_orig.handlePre _).mono (le_max_left _ _)
      · have hk1 : (prefixWire S ℓ Pt).game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
        simp only [hk1, Nat.one_ne_zero, ↓reduceIte]
        rw [e2eTargetGameCodecSat_qenc_inl, Comp.inlR_eval]
        exact isQueryBoundP_liftC_reSampC_of_compQBound1 fn (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) P1 hcost hwTag_op hU_op
          (roQuery_compQBound1_for_orig S ℓ Pt MP qep b qStart qDR qInst k R_orig hR_orig s sec).1
    · simp only [hb]
      exact (isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _)
  have hPost_qb : ∀ (t : (BhG S ℓ).Domain) (s : R_orig.σ.denote),
      IsQueryBoundP (RpG.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if (prefixWire S ℓ Pt).game.kind t = 0 then MO else 1689) := by
    intro t s
    rw [hEvO s ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)]
    by_cases hb : (qEncBundle32OkPureE S ℓ Pt).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) = true
    · simp only [hb, ↓reduceIte]
      rcases hKind01_t t with hk0 | ⟨sec, rfl⟩
      · simp only [hk0, ↓reduceIte]
        exact (hLiftedStatic R_orig.handlePost _).mono (le_max_right _ _)
      · have hk1 : (prefixWire S ℓ Pt).game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
        simp only [hk1, Nat.one_ne_zero, ↓reduceIte]
        rw [e2eTargetGameCodecSat_qenc_inl, Comp.inlR_eval]
        exact isQueryBoundP_liftC_reSampC_of_compQBound1 fn (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) P1 hcost hwTag_op hU_op
          (roQuery_compQBound1_for_orig S ℓ Pt MP qep b qStart qDR qInst k R_orig hR_orig s sec).2
    · simp only [hb]
      exact (isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _)
  obtain ⟨hBnd1, hBnd2d, hBnd2p⟩ := eval_costs_le_2cK_scalar
    (unlifted_costs_le_for_orig S ℓ Pt MP qep b qStart qs hk R_orig hR_orig)
  refine ⟨?_, fun p hp flip => ?_⟩
  · dsimp only [TwoStageCostedReduction.eval1]
    refine (isQueryBoundP_bind (hInit_qb (.cons () .nil)) fun initOut _ => ?_).mono hBnd1
    refine isQueryBoundP_bind
      (run1_twoKind_qb RpG (prefixWire S ℓ Pt).game hKind01_game P1 hU_lift MO 1689 hPre_qb
        false oa (hAGB.2.1 0) (hAGB.2.1 1) qTot initOut.2)
      (fun m0 _ => ?_)
    cases m0 with
    | done b_out s_out =>
      exact (isQueryBoundP_bind (hCd_qb (.cons s_out (.cons b_out .nil)))
        (fun c_done _ => isQueryBoundP_pure P1 _ 0)).mono (Nat.add_zero _).le
    | paused _ _ _ _ _ =>
      exact (isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _)
  · rcases p with ⟨c0, m⟩
    cases m with
    | done b_out s_out =>
      dsimp only [TwoStageCostedReduction.eval2]
      rw [pure_bind]
      exact (hFin_qb (.cons s_out (.cons b_out (.cons flip .nil)))).mono hBnd2d
    | paused t c_ctx pv s_p cont =>
      have hcont0 := paused_qb_of_mem_support_eval1_local RpG (fun _ => oa) () qTot false
        (counts 0) (fun _ => hAGB.2.1 0) c0 t c_ctx pv s_p cont hp
      have hcont1 := paused_qb_of_mem_support_eval1_local RpG (fun _ => oa) () qTot false
        (counts 1) (fun _ => hAGB.2.1 1) c0 t c_ctx pv s_p cont hp
      dsimp only [TwoStageCostedReduction.eval2]
      refine (isQueryBoundP_bind (hRes_qb (.cons s_p (.cons pv (.cons flip .nil))))
        fun rs _ => ?_).mono hBnd2p
      exact isQueryBoundP_bind
        (runFuel_twoKind_qb RpG.handlePost (prefixWire S ℓ Pt).game hKind01_game P1 hU_lift
          MO 1689 hPost_qb false (cont ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1))
          (hcont0 _) (hcont1 _) qTot rs.2)
        (fun pOut _ => hFin_qb (.cons pOut.2 (.cons pOut.1 (.cons flip .nil))))

private theorem run'_lift_stateless_local {ι : Type} {spec₀ : OracleSpec ι}
    {ιx : Type} {specX : OracleSpec ιx}
    (implX : QueryImpl spec₀ (OracleComp specX))
    {α : Type} (X : OracleComp spec₀ α) :
    (simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run' () = simulateQ implX X := by
  have hrun : (simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run () =
      (fun a => (a, ())) <$> simulateQ implX X := by
    induction X using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q kX ih =>
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, StateT.run_lift, bind_assoc,
        pure_bind, ih, map_bind]
  rw [StateT.run'_eq, hrun, Functor.map_map]
  exact id_map _

private theorem answersInSInv_stateless_local {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {J : Iface S₀ T} {A : AnsPred J} {ιx : Type} {specX : OracleSpec ιx}
    (implX : QueryImpl T (OracleComp specX))
    (himplX : ∀ g z u, u ∈ support (implX (J.enc g z)) → A g z (J.dec g z u)) :
    AnswersInSInv ((fun q => StateT.lift (implX q) :
        QueryImpl T (StateT Unit (OracleComp specX))) ∘ₛ wireBridge J)
      A (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => trivial, fun g z _ _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl T (StateT Unit (OracleComp specX)))
    (J.dec g z <$> (liftM (T.query (J.enc g z)) : OracleComp T _))).run ()) at hp
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at hp
  obtain ⟨⟨u, ⟨⟩⟩, hu, rfl⟩ := hp
  change (u, ()) ∈ support ((StateT.lift (implX (J.enc g z)) :
    StateT Unit (OracleComp specX) _).run ()) at hu
  rw [StateT.run_lift, mem_support_bind_iff] at hu
  obtain ⟨u', hu', hPure⟩ := hu
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hPure
  obtain ⟨rfl, -⟩ := hPure
  exact himplX g z u hu'

/-- Transports `haltedPurePrefixRed2Guarded_modelCls1_byKind` (`2 * c_K`) across `hK1` / `hK2` and
combines it with `hQB` (`c`) via `isQueryBoundP_min` to obtain `![0, min (2 * c_min) c]` and
`![qs k, min (2 * c_min) c]`. -/
theorem kernel_qb_min_of_coup {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt)
    (qep w n : ℕ) (hw : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (R : TwoStageRAMTransducer)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hw))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hw) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (s_dflt : Rp'.σ.denote)
    (A : AnsPred (prefixLiftIface ℓ Pt MP_args w (hwPos hw)))
    (RelM : RAMTransducerMid (BhG S ℓ) Bool R.r →
      Mid (BhG S ℓ) Bool Rp'.π.denote Rp'.σ.denote PrefixCtx → Prop)
    (hHonest : ∀ g z u,
      u ∈ support (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)
        ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).enc g z)) →
        A g z ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).dec g z u))
    (hK1 :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let J := prefixLiftIface ℓ Pt MP_args w (hwPos hw)
      ∀ oa : OracleComp (unifSpec + BhG S ℓ) Bool,
        AllGameQueriesFit (sessionIOBound ℓ qep n) oa →
        Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
          (simulateQ (liftImpl (implA J A))
            (R.eval1Kernel w RAMMacros.none
              ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J))
              (fun _ => oa) () qTot))
          (simulateQ (liftImpl (implA J A)) (wireEval1 Rp' (fun _ => oa) () qTot false)))
    (hK2 :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let J := prefixLiftIface ℓ Pt MP_args w (hwPos hw)
      ∀ mid m, RelM mid m → ∀ flip : Bool,
        simulateQ (implA J A)
            (R.eval2Kernel w RAMMacros.none
              ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid flip qTot) =
          simulateQ (implA J A) (wireEval2 Rp' m flip qTot false))
    (hQB :
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let counts := bhKindCounts b qStart qDR
      let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
      ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
        BhTargetAdvPerInstanceBounded S oa b qStart qs →
        AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
        (∀ j : Fin 2,
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![0, c] j)) ∧
        (∀ p ∈ support
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
          ∀ (flip : Bool) (j : Fin 2),
            IsQueryBoundP
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
              (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
              (![qs k, c] j))) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S oa b qStart qs →
      AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
      (∀ j : Fin 2,
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (![0, min (2 * c_min) c] j)) ∧
      (∀ p ∈ support
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
        ∀ (flip : Bool) (j : Fin 2),
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![qs k, min (2 * c_min) c] j)) := by
  intro nIO qDR qInst qTot counts c c_min oa hBh hAGB
  let hw0 := hwPos hw
  let J := prefixLiftIface ℓ Pt MP_args w hw0
  let ws' := (prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)
  let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  have hMinEq : min (2 * c_min) c = min (2 * c_K) c := by
    dsimp only [c_min, modelStepCostMin, c, c_K, qDR, qInst]
    omega
  obtain ⟨hQB1, hQB2⟩ := hQB oa hBh hAGB
  obtain ⟨hByK1, hByK2⟩ := haltedPurePrefixRed2Guarded_modelCls1_byKind S ℓ MP_args qep w nIO hw0
    b qStart qs hk Rp' hRp' oa hAGB
  have hFitOa : AllGameQueriesFit nIO oa := hAGB.2.2
  have hTr1 : R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot =
      simulateQ ws'.bridge₁.toQueryImpl (R.eval1Kernel w RAMMacros.none ws' (fun _ => oa) () qTot) := by
    rw [← eval1_prefixWire_eq_eval1Kernel S ℓ R]
    rw [eval1_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0))
      (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := R) (wd := w) (M := RAMMacros.none)
      (w := prefixWire S ℓ Pt)
      (fun q => by rw [bridgeCompatJ_prefixLift₁ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl])
      (fun _ => oa) () qTot]
    rfl
  have hTr2 : ∀ mid flip, R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) mid flip qTot =
      simulateQ ws'.bridge₂.toQueryImpl (R.eval2Kernel w RAMMacros.none ws' mid flip qTot) := by
    intro mid flip
    rw [← eval2_prefixWire_eq_eval2Kernel S ℓ R]
    rw [eval2_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0))
      (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := R) (wd := w) (M := RAMMacros.none)
      (w := prefixWire S ℓ Pt)
      (fun q => by rw [bridgeCompatJ_prefixLift₂ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl])
      mid flip qTot]
    rfl
  let dfltCtx : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
  let dfltA : PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r :=
    (dfltCtx, .done false (RAMSnapshot.empty R.r))
  let dfltB : PrefixCtx × Mid (BhG S ℓ) Bool Rp'.π.denote Rp'.σ.denote PrefixCtx :=
    (dfltCtx, .done false s_dflt)
  let implH := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)
  let chalH : QueryImpl _ (StateT Unit _) := fun q => StateT.lift (implH q)
  obtain ⟨Jp, hJp1, hJp2, hJpRel⟩ := exists_joint_run'_of_coup_implA A
    (chalH ∘ₛ wireBridge J) (fun _ => True) (answersInSInv_stateless_local implH hHonest)
    dfltA dfltB (hK1 oa hFitOa) () trivial
  rw [QueryImpl.simulateQ_compose, run'_lift_stateless_local,
    show wireBridge J = ws'.bridge₁.toQueryImpl from (wireBridgeT_toQueryImpl J).symm,
    ← hTr1] at hJp1
  rw [QueryImpl.simulateQ_compose, run'_lift_stateless_local, simulateQ_wireEval1] at hJp2
  have hImplH_pres1 : ∀ {α : Type}
      (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) {m : ℕ},
      IsQueryBoundP X (fun q => modelCls ℓ Pt (SessG ℓ).Domain 1 q = true) m →
      IsQueryBoundP (simulateQ implH X)
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 1 t) = true)
        m := by
    intro α X m hX
    refine isQueryBoundP_simulateQ_of_imp implH
      (fun q => modelCls ℓ Pt (SessG ℓ).Domain 1 q = true)
      (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 1 t) = true)
      (fun q hqf => ?_) (fun q hqt => ?_) X hX
    · rcases q with u | (pq | sq)
      · simp only [implH, restrictAnsPred]
        exact isQueryBoundP_single_query
          (fun q : (unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)).Domain =>
            (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 1 t) = true)
          (.inl u) 0 (by simp)
      · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
        exact isQueryBoundP_single_query
          (fun q : (unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)).Domain =>
            (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 1 t) = true)
          (.inr (.inl pq)) 0 (by simp [modelCls] at hqf)
      · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
        exact isQueryBoundP_single_query
          (fun q : (unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)).Domain =>
            (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 1 t) = true)
          (.inr (.inr sq)) 0 (by simp [modelSessChalPreds])
    · rcases q with u | (pq | sq)
      · simp [modelCls] at hqt
      · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
        exact isQueryBoundP_single_query
          (fun q : (unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)).Domain =>
            (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 1 t) = true)
          (.inr (.inl pq)) 1 (fun _ => Nat.zero_lt_one)
      · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
        exact isQueryBoundP_single_query
          (fun q : (unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)).Domain =>
            (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 1 t) = true)
          (.inr (.inr sq)) 1 (fun _ => Nat.zero_lt_one)
  refine ⟨fun j => ?_, fun p hp flip j => ?_⟩
  · fin_cases j
    · simpa only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] using hQB1 0
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hMinEq]
      refine isQueryBoundP_min _ ?_ (by simpa using hQB1 1)
      have hMapEq := congrArg (Prod.fst <$> ·) hJp1
      have hMapEq2 := congrArg (Prod.fst <$> ·) hJp2
      simp only [Functor.map_map] at hMapEq hMapEq2
      have hUnitEq : Prod.fst <$> simulateQ implH
          (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot) =
        Prod.fst <$> simulateQ implH (Rp'.eval1 (fun _ => oa) () qTot false) := by
        rw [← hMapEq, ← hMapEq2, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
        refine OracleComp.bind_congr_of_forall_mem_support Jp fun pair hpair => ?_
        exact congrArg pure (hJpRel pair hpair).1
      have hBnd := hImplH_pres1 _ hByK1
      rw [← isQueryBoundP_map_iff (f := Prod.fst), ← hUnitEq, isQueryBoundP_map_iff] at hBnd
      dsimp only [implH, c_K, qDR, qInst] at hBnd
      exact hBnd
  · fin_cases j
    · simpa only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] using hQB2 p hp flip 0
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hMinEq]
      refine isQueryBoundP_min _ ?_ (by simpa using hQB2 p hp flip 1)
      have hp' := hp
      rw [← hJp1, support_map, Set.mem_image] at hp'
      obtain ⟨pair, hpair, rfl⟩ := hp'
      have hRel := hJpRel pair hpair
      have hPair2Mem : pair.2 ∈ support (Rp'.eval1 (fun _ => oa) () qTot false) := by
        refine support_simulateQ_mem_local implH _ ?_
        rw [← hJp2, support_map, Set.mem_image]
        exact ⟨pair, hpair, rfl⟩
      have hK2Eq := hK2 pair.1.2 pair.2.2 hRel.2 flip
      have hRun2 := run_eq_of_implA A (chalH ∘ₛ wireBridge J) (fun _ => True)
        (answersInSInv_stateless_local implH hHonest) false hK2Eq () trivial
      have hRun2' := congrArg (Prod.fst <$> ·) hRun2
      change (simulateQ (chalH ∘ₛ wireBridge J) _).run' () =
        (simulateQ (chalH ∘ₛ wireBridge J) _).run' () at hRun2'
      rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, run'_lift_stateless_local,
        run'_lift_stateless_local, simulateQ_wireEval2,
        show wireBridge J = ws'.bridge₂.toQueryImpl from (wireBridgeT_toQueryImpl J).symm,
        ← hTr2 pair.1.2 flip] at hRun2'
      rw [hRun2']
      have hBnd2 := hImplH_pres1 _ (hByK2 pair.2 hPair2Mem flip)
      dsimp only [implH, c_K, qDR, qInst] at hBnd2
      exact hBnd2


end SlackCloserAndWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsBase
