/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (adapterBaseMP / X25519Pt in closed witness statements)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
-- proof-setup: allow-public-import (RAMPhaseMPrimCountAt in PrefixCountChainWithin)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
-- proof-setup: allow-public-import (PrefixTrackAObligations / PrefixGuardedStaticClosedCert in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
-- proof-setup: allow-public-import (sessLeafMPrimBoundB_of_words_and_sessFamSlack in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
-- proof-setup: allow-public-import (CompiledHaltedPrefixWordsForNative / PrefixChainWithin in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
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
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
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
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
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
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
import Mathlib.Tactic.Linarith

/-!
# Additive `#67 COMP-SESS-1` Word-Slack Closer (`HaltedPrefixWordsClose`)

Untrusted, proofs only (`Computational/Proofs/`, standard Lean kernel foundations, zero option
raises). Extends `HaltedPrefixGuardedClose.compiledHaltedPrefixForNative_of_trackA` on the **exact
same** 2-stage transducer `R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]`
(`Rp' := haltedPurePrefixRed2Guarded`) with `PrefixSessExecSlack.PrefixChainWithin` and tightened
`(T_unif_tight, T_split_tight, c_R1, c_R2, W_R_exec)`, discharging
`PrefixSessExecSlack.CompiledHaltedPrefixWordsForNative modelAdviceBudget S ℓ` with zero changes to
`PrefixTrackAObligations` at `(B_orig := 22000, cXF := 2000)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose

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
private theorem prefixPhase_mprimWordsAt {ℓ w nAns nIO : ℕ} {Pt : Type}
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
private theorem prefixPhase_mprimCountAt {ℓ w nAns nIO : ℕ} {Pt : Type}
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

private theorem prefixLiftExactBuf_imp_flat1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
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

private theorem prefixLiftExactBuf_imp_flat2 {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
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

private theorem wireQDom_of_queriesIn_w {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) {U : I.Tag → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} (hUQ : ∀ g x, U g → Q g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ)
    (h : QueriesIn U cm) : WireQDom I A Q (wireEval cm ρ) :=
  wireQDom_mono I hUQ (wireQDom_of_compQFit I cm ρ (compQFit_of_queriesIn I cm ρ h))

private theorem isPow8Tag_imp_noSess {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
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

private theorem isPow8Tag_imp_stage2 {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (h : Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.isPow8Tag g) :
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.prefixStage2QDom
      ℓ Pt MP w nIO hw0 g x :=
  fun sq hq => (isPow8Tag_imp_noSess g x h sq hq).elim

private theorem prefixPhase_flatQBufOK {ℓ w nAns nIO : ℕ} {Pt : Type}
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
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight
  deqOnAnsPred isBhDlOrIj restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
  (SessionPrefixChainInLeafClassesSlack)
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
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose (PrefixGuardedStaticClosedCert
  guardedRC2Of guardedTDS guardedTSO guardedTSP guardedTSR guarded_XS1_XS2_roQuery_le
  guarded_handlePost_ser_time_le guarded_roQuery_compCostAtL_le
  haltedPurePrefixRed2Guarded_init_cd_res_cost_le
  haltedPurePrefixRed2Guarded_tight_size_and_nodes_le prefixGuardedStaticClosedCert)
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
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (sessLeafMPrimBoundB_of_words_and_sessFamSlack)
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
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack (CompiledHaltedPrefixWordsForNative
  CompiledHaltedPrefixWordsForNativeLinear PrefixChainWithin)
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
private inductive CompQBound1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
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

private theorem isQueryBoundP_liftC_reSampC_of_compQBound1 {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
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

private theorem modelCls1_modelE_eq_false_local {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    (i : ℕ ⊕ ιW) : modelCls ℓ Pt ιW 1 ((modelE ℓ Pt W).emb i) = false := by
  cases i <;> rfl

private theorem isQueryBoundP_false_zero_local {ι₀ : Type} {spec₀ : OracleSpec ι₀} {α : Type}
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

private theorem guardPure_liftPure_phases_eval {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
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

private theorem roQuery_compQBound1_for_orig (S : Setup) (ℓ : ℕ) (Pt : Type)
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

private theorem unlifted_costs_le_for_orig (S : Setup) (ℓ : ℕ) (Pt : Type)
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
private theorem kernel_qb_min_of_coup {Pt : Type} [DecidableEq Pt] [Zero Pt]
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

/-! ### §4b. Local Compiler/Phase Helpers, `PrefixChainWithin`, & `compiledHaltedPrefixWordsForNative_of_trackA` -/

private theorem fits_mono_w {w a b : ℕ} (hf : Fits w b) (h : a ≤ b) : Fits w a :=
  lt_of_le_of_lt h hf

private theorem desSerOK_mono_w {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {pc : PhaseCode}
    {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (hImp : ∀ pr b, Rel₁ pr b → Rel₂ pr b)
    (h : DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel₁) :
    DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6,
    fun tm htm v c' hpc hfd =>
      let ⟨p1, p2, p3, p4⟩ := h7 tm htm v c' hpc hfd
      ⟨p1, p2, p3, hImp _ _ p4⟩⟩

private theorem post_of_stepAt_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hSt : RAMPhaseHaltsStepAt spec w p T Q S ansW memOK post snap bs)
    {pr : List Bool × RAMSnapshot r}
    (hpr : pr ∈ supportAnsAt (spec := spec) ansW
      (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)) :
    memOK pr.2.touched ∧ post pr.1 pr.2 := by
  have hAt := ramPhaseHaltsAt_of_stepAt hSt
  rw [supportAnsAt_eq_supportWhere] at hpr
  unfold evalRAMPhase at hpr
  obtain ⟨o, ho, hpr_o⟩ := (mem_supportWhere_bind _).1 hpr
  rw [← supportAnsAt_eq_supportWhere] at ho
  obtain ⟨out, c, rfl, -, -, -, hpost⟩ := hAt o ho
  simp only [supportWhere_pure, Set.mem_singleton_iff] at hpr_o
  subst hpr_o
  exact hpost

private theorem upd4_apply_w (m : ℕ → ℕ) (a b c d hp : ℕ) :
    let m' := Function.update
      (Function.update (Function.update (Function.update m hp a) (hp + 1) b) (hp + 2) c) (hp + 3) d
    m' hp = a ∧ m' (hp + 1) = b ∧ m' (hp + 2) = c ∧ m' (hp + 3) = d ∧
    ∀ z, z < hp → m' z = m z := by
  refine ⟨?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem encode_prefixCtx_length_w (ctx : PrefixCtx) :
    (BitCodec.encode ctx).length = 768 := by
  have hBV : ∀ {m : ℕ} (v : BitVec m), (BitCodec.encode v).length = m := fun v => by
    simp [BitCodec.encode]
  have hIK : ∀ (ik : _root_.CryptoGames.LibsignalSession.IdentityKey),
      (BitCodec.encode ik).length = 256 := fun ik => by
    have hL : (ik.1.1.toList.flatMap BitCodec.encode).length = 8 * ik.1.1.toList.length := by
      have go : ∀ (xs : List (BitVec 8)), (xs.flatMap BitCodec.encode).length = 8 * xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih => rw [List.flatMap_cons, List.length_append, hBV x, ih, List.length_cons]; omega
      exact go ik.1.1.toList
    change (ik.1.1.toList.flatMap BitCodec.encode).length = 256
    rw [hL]; exact congrArg (8 * ·) ik.1.1.2
  rcases ctx with ⟨idA, idB, s⟩
  change (BitCodec.encode idA ++ (BitCodec.encode idB ++ BitCodec.encode s)).length = 768
  rw [List.length_append, List.length_append, hIK idA, hIK idB, hBV s]

private theorem compPreSaveQ_dsPre_tight_strong_w {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {m : ℕ} (hm : m < q₁) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hInl : ∀ r s',
      .inl (r, s') ∈ gsupp I A (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ tS ∧
        respOK t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r))
    (hInr : ∀ ctx pv s',
      .inr (ctx, pv, s') ∈ gsupp I A (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      PausedT₀ t)
    (htSR : 37250 ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst3 : 3 ≤ dst)
    (hΔ : tD + tB ≤ Δ)
    (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (m + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTightTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (@sEnc (atomicSig ℓ Pt) _) A
      (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) R.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : ((e2eTargetGameCodecSat S ℓ Pt w).R.denote × R.σ.denote) ⊕
                (PrefixCtx × R.π.denote × R.σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧
              resp = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
                ((bhGame S ℓ).decR t resp) ∧
              (bhGame S ℓ).decR t resp = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v ∧
              respOK t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v) ∧
              Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ m p.2 s'
        | .inr (c, pv, s') =>
            PausedT₀ t ∧ ∃ chBits, p.1 = true :: chBits ∧
              chBits.length = 768 ∧
              (prefixWire S ℓ Pt).cCh.decode chBits = some (c, []) ∧
              (prefixWire S ℓ Pt).cCh.decodeOut chBits = c ∧
              InvPQT S ℓ w FB HB Δ q₁ q₂ Pt R.π R.σ t p.2 pv s') := by
  rw [sEnc_eq_aEnc ℓ Pt]
  have hw0 : 0 < w := by omega
  set pc := compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨-, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1) with hHm
  have hk1 : (q₁ + q₂ + 1 - (m + 1 + q₂ + 1) + 1) * Δ + Δ ≤
      (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hkP : (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 - (q₂ + 1) + 1) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono_w hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono_w hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono_w hWH (by omega)
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (preQLoadSaveCode dst ++
        (natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 25) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compPreSaveQPC, List.append_assoc]
    exact blockAt_whole _
  let InSingle : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop :=
    fun bs' q' => bs' = bs ∧ q' = (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  have hDes := bhQueryDes_desOK_tight (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0
    HB tD InSingle (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  have hIn : InSingle bs ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := ⟨rfl, rfl⟩
  let SumT := Ty.sum
    (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R)
    (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
  let PserS : SumT.denote → Prop := fun u =>
    match u with
    | .inl (q, r) => q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
        4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl (q, r)) + 5) ≤ tS
    | .inr _ => True
  have htS_all : ∀ u, PserS u → 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time u + 5) ≤ tS := by
    rintro (⟨q, r⟩ | ⟨q, ctx⟩) hu
    · exact hu.2
    · exact le_trans (compPreSumSer_inr_tS_le S ℓ w Pt q ctx) htSR
  refine desSerOKG_of_V (natDesSerOK_haltVS hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen 4 3 HB Hm
    tD tS (bhQueryDesCode S ℓ w Pt hw4 0) (compPreSumSer S ℓ w Pt) (stStoreCode FB)
    (preQLoadSaveCode dst) HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, compPreSaveQPC, stStoreCode])
    (by simp [hpcDef, compPreSaveQPC, preQLoadSaveCode]) _ hDes PserS
    (fun bs' u => bs' = (compPreSumSer S ℓ w Pt).bits u) htS_all (fun _ _ => rfl) snap bs _
    hload _ hIn hDpre _
    (t := .sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R.σ)
               (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod R.π R.σ)))
    id _ _ ?_)
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8
  rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD with hc1
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem R.σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) R.σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (fits_mono_w hFm (by omega)), ?_, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    rw [e1, e2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono_w hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ R.σ s _ hs,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ _ _ _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [e1, e2, hpcDef, compPreSaveQPC] at d1 d2 d3 d4 d5
    obtain ⟨g1, g2, g3, -, g5⟩ := preQLoadSaveCode_exec dst c'
    rw [d1] at g2 g5
    set m1 := Function.update c'.data.mem (FB + 2) (c'.data.mem (FB + 1)) with hm1Def
    have hm1_ge : ∀ a, HB ≤ a → m1 a = c'.data.mem a := by
      intro a _; rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_dst : m1 (FB + dst) = c'.data.mem (FB + dst) := by
      rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_1 : m1 (FB + 1) = c'.data.mem (FB + 1) := by
      rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_2 : m1 (FB + 2) = c'.data.mem (FB + 1) := by
      rw [hm1Def, Function.update_self]
    set cL := execs (preQLoadSaveCode dst) c' with hcL
    obtain ⟨u0, u1, u2, u3, u4⟩ := upd4_apply_w m1 (m1 (FB + 1))
      (m1 (m1 (m1 (FB + dst) + 1))) (m1 (m1 (FB + dst)))
      (c'.data.regs regHp) (c'.data.regs regHp)
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hFB1 : c'.data.mem (FB + 1) = c1.data.mem (FB + 1) :=
      d5 (FB + 1) (by omega) (Or.inl (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 1)) := by
      rw [hFB1]; exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a ha1 ha2 => by rw [g5, u4 a ha2, hm1_ge a ha1]
    have hmL2_slot : cL.data.mem (FB + 2) = c'.data.mem (FB + 1) := by
      rw [g5, u4 (FB + 2) (by omega), hm1_2]
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 1) := by
      rw [g5, u0, hm1_1]
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) = m1 (m1 (m1 (FB + dst) + 1)) := by
      rw [g5, u1]
    have hmL2 : cL.data.mem (c'.data.regs regHp + 2) = m1 (m1 (FB + dst)) := by
      rw [g5, u2]
    have hmL3 : cL.data.mem (c'.data.regs regHp + 3) = c'.data.regs regHp := by
      rw [g5, u3]
    rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hrR, hsR⟩ := d4
      obtain ⟨hPr, hROK⟩ := hInl r s' hG
      have hq_m1 : m1 (m1 (FB + dst) + 1) = c'.data.mem (c'.data.mem (FB + dst) + 1) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hpay_m1 : m1 (m1 (m1 (FB + dst) + 1)) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      have htag_m1 : m1 (m1 (FB + dst)) = c'.data.mem (c'.data.mem (FB + dst)) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hst_m1 : m1 (m1 (m1 (FB + dst) + 1) + 1) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      refine ⟨preQLoadSaveCode_safe w dst c' (fits_mono_w hFm (by omega)) hdst3
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; omega)
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (fits_mono_w hWH (by omega)),
        .inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r), ⟨rfl, hPr⟩,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1, hpay_m1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hrR
      · intro c'' o1 o3 _ o5 o6
        have hDec := bhGame_decR_bhRespPairSer S ℓ w Pt [true] t r
        have hBits := bhRespPairSer_bits S ℓ w Pt [true] t r
        refine ⟨(bhRespPairSer S ℓ w Pt [true]).bits
          ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r), o1,
          hBits.trans (congrArg BitCodec.encode hDec.symm), hDec, hDec ▸ hROK, ?_⟩
        simp only [Inv1N, InvN, haltSnap]
        rw [o3, g3, o5, g2, hst_m1]
        refine ⟨by omega, by omega, ?_⟩
        exact Repr_stable w (aEnc ℓ Pt)
          (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
          R.σ s' _ hsR
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hcR, hpsR⟩ := d4
      have hPt_pause := hInr ctx pv s' hG
      have hq_m1 : m1 (m1 (FB + dst) + 1) = c'.data.mem (c'.data.mem (FB + dst) + 1) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hpay_m1 : m1 (m1 (m1 (FB + dst) + 1)) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      have htag_m1 : m1 (m1 (FB + dst)) = c'.data.mem (c'.data.mem (FB + dst)) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hst_m1 : m1 (m1 (m1 (FB + dst) + 1) + 1) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      refine ⟨preQLoadSaveCode_safe w dst c' (fits_mono_w hFm (by omega)) hdst3
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; omega)
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (fits_mono_w hWH (by omega)),
        .inr ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, ctx), trivial,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1, hpay_m1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hcR
      · intro c'' o1 o3 _ o5 o6
        refine ⟨hPt_pause, BitCodec.encode ctx, o1, encode_prefixCtx_length_w ctx,
          by simpa [prefixWire, nativeWire] using lawful_prefixCtx ctx [],
          nativeWire_decodeOut_encode lawful_prefixCtx _ ctx, ?_, ?_⟩
        · simp only [InvPN, InvN, haltSnap]
          rw [o3, g3, o5, g2, hst_m1]
          refine ⟨by omega, by omega, ?_⟩
          exact Repr_stable w (aEnc ℓ Pt)
            (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
            (.prod R.π R.σ) (pv, s') _ hpsR
        · simp only [haltSnap]
          rw [o3, g3, o6 (FB + 2) (by rw [g3]; omega), hmL2_slot]
          exact Repr_stable w (aEnc ℓ Pt)
            (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
            _ _ _ hqR'

private def PrefixRed2SimHyp {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO qTot : ℕ) (hw0 : 0 < w)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0))
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (fP fO : (BhG S ℓ).Domain → ℕ)
    (XS₁ XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ) : Prop :=
      let J := prefixLiftIface ℓ Pt MP w hw0
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let ws := prefixWire S ℓ Pt
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
        fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
      (∃ XI, CompXB A E EC Rp.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
      (∃ XC, CompXB A E EC Rp.chDone XC ∧
        ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
          XC (.cons s (.cons bOut .nil)) ≤ rc.cd.xMax) ∧
      (∃ XR, CompXB A E EC Rp.resume XR ∧
        ∀ t snap pv s (y : Bool), PausedT₀ t → Q_in t → InvP t snap pv s → ReachP t pv s →
          XR (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax) ∧
      (∃ XF0, CompXB A E EC Rp.finish XF0 ∧
        ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
          XF0 (.cons s (.cons bOut (.cons y .nil))) ≤ rc.fin.xMax) ∧
      (compReq E EC Rp.init ≤ rc.init.room ∧
        compReq E EC Rp.handlePre ≤ rc.pre.room ∧
        compReq E EC Rp.chDone ≤ rc.cd.room ∧
        compReq E EC Rp.resume ≤ rc.res.room ∧
        compReq E EC Rp.handlePost ≤ rc.post.room ∧
        compReq E EC Rp.finish ≤ rc.fin.room) ∧
      (compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.init (.cons () .nil) ∧
        (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.chDone (.cons s (.cons bOut .nil))) ∧
        (∀ t snap pv s (y : Bool), PausedT₀ t → Q_in t → InvP t snap pv s → ReachP t pv s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
        (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.finish
            (.cons s (.cons bOut (.cons y .nil))))) ∧
      (∀ t, Q_in t → fP t ≤ stepFuel w (phaseFuel 35 rc.pre Rp.handlePre) [a₁, b₁] ws.game t) ∧
      (∀ t, Q_in t → fO t ≤ stepFuel w (phaseFuel 35 rc.post Rp.handlePost) [a₂, b₂] ws.game t) ∧
      DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init
        (compilePhase w E EC rc.init Rp.init) (compLen E EC Rp.init)
        (35 * Rp.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ())
        (.prod .unit Rp.σ) (.cons () .nil : Env [.unit]) id
        (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        rc.pre.tPre + (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
          DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.pre
            (compilePhase w E EC rc.pre Rp.handlePre) (compLen E EC Rp.handlePre)
            (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
              XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
            snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
            (PreRelCanon Rp t ws.game ws.cCh PausedT₀ respOK (Inv1 m) (InvP t))) ∧
      (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.cd
          (compilePhase w E EC rc.cd Rp.chDone) (compLen E EC Rp.chDone)
          (35 * Rp.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp.chDone
          (.cons s (.cons bOut .nil)) id
          (fun p c => ws.cCh.decodeOut p.1 = c ∧ Inv2 qTot p.2 s)) ∧
      (∀ snap pv s t (y : Bool), PausedT₀ t → Q_in t → InvP t snap pv s → ReachP t pv s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.res
          (compilePhase w E EC rc.res Rp.resume) (compLen E EC Rp.resume)
          (35 * Rp.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) Rp.resume
          (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
          (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
            ws.game.decR t p.1 = q.1 ∧ respOK t q.1 ∧ Inv2 qTot p.2 q.2)) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        rc.post.tPre + (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t ∧
          DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.post
            (compilePhase w E EC rc.post Rp.handlePost) (compLen E EC Rp.handlePost)
            (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
              XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
            snap (ws.game.encQ t) Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))
            (fun p => (Cd.rdec t p.1, p.2))
            (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
              ws.game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2)) ∧
      (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.fin
          (compilePhase w E EC rc.fin Rp.finish) (compLen E EC Rp.finish)
          (35 * Rp.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
          Rp.finish (.cons s (.cons bOut (.cons y .nil))) id
          (fun p o => ws.cOut.decodeOut p.1 = o))

private def PrefixRed2HaltHyp {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nAns nIO qTot : ℕ) (hw0 : 0 < w)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (S_R qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop) : Prop :=
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
      let ws := prefixWire S ℓ Pt
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
      let qBufOK₁ : ℕ → List Bool → Prop := fun _ bs => bs.head? = some false
      let qBufOK₂ : ℕ → List Bool → Prop := fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq
      (∀ x₁ : Unit, (ws.cIn₁.encode x₁).length ≤ nIO →
        RAMPhaseHaltsStepAt W_chal w R.initP R.tInit qInit S_R ansChal memOK
          (fun outBits snap₀ =>
            (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
            ∃ s₀, Inv1 qTot snap₀ s₀ ∧ Reach1 qTot s₀)
          (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.initP R.tInit ansChal
          (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)) ∧
      (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2),
        m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t)
          (qPreK ki) S_R ansChal memOK
          (fun outBits snap' =>
            match outBits with
            | true :: chBits =>
                PausedT₀ t ∧
                (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧
                ∃ pv s', InvP t snap' pv s' ∧ ReachP t pv s'
            | false :: respBits =>
                respBits = BitCodec.encode (ws.game.decR t respBits) ∧
                respBits.length ≤ bhAnsBudgetTight S ℓ t ∧
                ∃ s', Inv1 m snap' s' ∧ Reach1 m s'
            | [] => True)
          snap (ws.game.encQ t) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game t) ansChal snap (ws.game.encQ t)) ∧
      (∀ m snap s (bOut : Bool),
        m ≤ qTot → Inv1 m snap s → Reach1 m s → (ws.cAOut.encode bOut).length ≤ nIO →
        memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.chDoneP R.tCD qCD S_R ansChal memOK
          (fun chBits snap' =>
            (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧
            ∃ s₂, Inv2 qTot snap' s₂ ∧ Reach2 qTot s₂)
          snap (ws.cAOut.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.chDoneP R.tCD ansChal
          snap (ws.cAOut.encode bOut)) ∧
      (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
        PausedT₀ t → (ws.game.encQ t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
        (ws.cIn₂.encode x₂).length ≤ nIO → memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.resumeP R.tRes qRes S_R ansChal memOK
          (fun respBits snap₁ =>
            respBits = [] ∨
              (respBits = BitCodec.encode (ws.game.decR t respBits) ∧
                respBits.length ≤ bhAnsBudgetTight S ℓ t ∧
                ∃ s₁, Inv2 qTot snap₁ s₁ ∧ Reach2 qTot s₁))
          snap (ws.cIn₂.encode x₂) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.resumeP R.tRes ansChal
          snap (ws.cIn₂.encode x₂)) ∧
      (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2),
        m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t)
          (qPostK ki) S_R ansChal memOK
          (fun outBits snap' =>
            outBits = [] ∨
              (outBits = BitCodec.encode (ws.game.decR t outBits) ∧
                (isBhDlOrIj t → outBits.length ≤ 8 * ℓ + 1024) ∧
                ∃ s', Inv2 m snap' s' ∧ Reach2 m s'))
          snap (ws.game.encQ t) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game t) ansChal snap (ws.game.encQ t)) ∧
      (∀ m snap s (bOut x₂ : Bool),
        m ≤ qTot → Inv2 m snap s → Reach2 m s →
        (ws.cAOut.encode bOut).length ≤ nIO → (ws.cIn₂.encode x₂).length ≤ nIO →
        memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.finishP R.tFin qFin S_R ansChal memOK
          (fun outBits _ => ∃ out tail, ws.cOut.decode outBits = some (out, tail))
          snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.finishP R.tFin ansChal
          snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))

private theorem bhQueryKind_eq_zero_or_roQuery {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
  rcases t with ((kq | _) | _)
  · cases kq with
    | roQuery sec => exact Or.inr ⟨sec, rfl⟩
    | _ => exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

private theorem ramStage1ChainHalts_of_haltHyp_and_canon {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w nAns nIO qTot : ℕ}
    {counts : Fin 2 → ℕ} {hw0 : 0 < w}
    {Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool}
    {extraTbl : InlineTbl (atomicPureOps ℓ Pt)}
    {qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0)}
    {rc : RedCode2} {a₁ b₁ a₂ b₂ S_R qInit qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    {PausedT₀ : (BhG S ℓ).Domain → Prop}
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop}
    {InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop}
    {Reach1 Reach2 : ℕ → Rp.σ.denote → Prop}
    {ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop}
    {qBufOK₁ qBufOK₂ : ℕ → List Bool → Prop}
    (hHalt : PrefixRed2HaltHyp S ℓ MP w nAns nIO qTot hw0 Rp extraTbl qc rc a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP)
    (hCanInit : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ (x₁ : Unit), ((prefixWire S ℓ Pt).cIn₁.encode x₁).length ≤ nIO →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₁ R.initP R.tInit ansChal
          (RAMSnapshot.empty numRegs) ((prefixWire S ℓ Pt).cIn₁.encode x₁))
    (hCanPre : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv1 (m + 1) snap s →
        Reach1 (m + 1) s → (prefixWire S ℓ Pt).game.kind t = ki.val →
        ((prefixWire S ℓ Pt).game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₁ R.handlePreP
          (stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game t) ansChal snap ((prefixWire S ℓ Pt).game.encQ t))
    (hCanCD : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
        ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₁ R.chDoneP R.tCD ansChal
          snap ((prefixWire S ℓ Pt).cAOut.encode bOut))
    (hCanRes : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool), PausedT₀ t →
        ((prefixWire S ℓ Pt).game.encQ t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
        ((prefixWire S ℓ Pt).cIn₂.encode x₂).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₂ R.resumeP R.tRes ansChal
          snap ((prefixWire S ℓ Pt).cIn₂.encode x₂))
    (hCanPost : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv2 (m + 1) snap s →
        Reach2 (m + 1) s → (prefixWire S ℓ Pt).game.kind t = ki.val →
        ((prefixWire S ℓ Pt).game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₂ R.handlePostP
          (stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game t) ansChal snap ((prefixWire S ℓ Pt).game.encQ t))
    (hCanFin : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO →
        ((prefixWire S ℓ Pt).cIn₂.encode x₂).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₂ R.finishP R.tFin ansChal
          snap ((prefixWire S ℓ Pt).cAOut.encode bOut ++ (prefixWire S ℓ Pt).cIn₂.encode x₂)) :
    let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
      qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True) qBufOK₁ qBufOK₂ := by
  intro R ansChal
  have ⟨hHInit, hHPre, hHCD, hHRes, hHPost, hHFin⟩ := hHalt
  have hPostLoop : ∀ (x₂ : Bool), ((prefixWire S ℓ Pt).cIn₂.encode x₂).length ≤ nIO →
      ∀ (fuel₂ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : Rp.σ.denote),
        fuel₂ ≤ qTot → (∀ a ∈ snap.touched, a < S_R) → Inv2 fuel₂ snap s → Reach2 fuel₂ s →
        RAMStage2PostLoopHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2
          qPostK qFin nIO S_R ansChal x₂ qBufOK₂ fuel₂ rem snap := by
    intro x₂ hx₂ fuel₂; induction fuel₂ with
    | zero =>
        intro rem snap s hle hm hI hR bOut hbOut
        exact ⟨ramPhaseHaltsAt_of_stepAt (hHFin 0 snap s bOut x₂ hle hI hR hbOut hx₂ hm).1,
          fun _ => hCanFin 0 snap s bOut x₂ hle hI hR hbOut hx₂ hm⟩
    | succ m ih =>
        intro rem snap s hle hm hI hR
        refine ⟨fun bOut hbOut =>
            ⟨ramPhaseHaltsAt_of_stepAt (hHFin (m + 1) snap s bOut x₂ hle hI hR hbOut hx₂ hm).1,
              fun _ => hCanFin (m + 1) snap s bOut x₂ hle hI hR hbOut hx₂ hm⟩,
          fun t ki hki _ ht => ?_⟩
        obtain ⟨hSt, _⟩ := hHPost m snap s t ki (by omega) hI hR hki ht hm
        refine ⟨ramPhaseHaltsAt_mono le_rfl le_rfl (fun outBits snap' ⟨hm', hp⟩ => ⟨hm', ?_⟩)
          (ramPhaseHaltsAt_of_stepAt hSt), fun _ => hCanPost m snap s t ki (by omega) hI hR hki ht hm⟩
        rcases hp with rfl | ⟨hEnc, _, s', hI', hR'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hEnc, ih _ snap' s' (by omega) hm' hI' hR'⟩
  have hPreLoop : ∀ (fuel₁ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : Rp.σ.denote),
      fuel₁ ≤ qTot → (∀ a ∈ snap.touched, a < S_R) → Inv1 fuel₁ snap s → Reach1 fuel₁ s →
      RAMStage1LoopHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot
        qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True) qBufOK₁ qBufOK₂
        fuel₁ rem snap := by
    have mkCD : ∀ (m : ℕ) (snap : RAMSnapshot numRegs) (s : Rp.σ.denote),
        m ≤ qTot → (∀ a ∈ snap.touched, a < S_R) → Inv1 m snap s → Reach1 m s →
        RAMStage1LoopHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot
          qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True) qBufOK₁ qBufOK₂
          0 (fun _ => 0) snap := by
      intro m snap s hle hm hI hR bOut hbOut
      obtain ⟨hSt, _⟩ := hHCD m snap s bOut hle hI hR hbOut hm
      exact ⟨ramPhaseHaltsAt_mono le_rfl le_rfl
        (fun chBits snap' ⟨hm', ⟨ch, tl, hdec⟩, s₂, hI₂, hR₂⟩ =>
          ⟨hm', ⟨ch, tl, hdec, trivial⟩,
            fun x₂ hx₂ => ramPhaseHaltsAt_of_stepAt (hHFin qTot snap' s₂ bOut x₂ le_rfl hI₂ hR₂ hbOut hx₂ hm').1,
            fun _ x₂ hx₂ => hCanFin qTot snap' s₂ bOut x₂ le_rfl hI₂ hR₂ hbOut hx₂ hm'⟩)
        (ramPhaseHaltsAt_of_stepAt hSt), fun _ => hCanCD m snap s bOut hle hI hR hbOut hm⟩
    intro fuel₁; induction fuel₁ with
    | zero => intro _ snap s hle hm hI hR; exact mkCD 0 snap s hle hm hI hR
    | succ m ih =>
        intro rem snap s hle hm hI hR
        refine ⟨mkCD (m + 1) snap s hle hm hI hR, fun t ki hki _ ht => ?_⟩
        obtain ⟨hSt, _⟩ := hHPre m snap s t ki (by omega) hI hR hki ht hm
        refine ⟨ramPhaseHaltsAt_mono le_rfl le_rfl (fun outBits snap' ⟨hm', hp⟩ => ⟨hm', ?_⟩)
          (ramPhaseHaltsAt_of_stepAt hSt), fun _ => hCanPre m snap s t ki (by omega) hI hR hki ht hm⟩
        cases outBits with
        | nil => trivial
        | cons hd tl =>
            cases hd with
            | false =>
                obtain ⟨hEnc, _, s', hI', hR'⟩ := hp
                exact ⟨hEnc, ih _ snap' s' (by omega) hm' hI' hR'⟩
            | true =>
                obtain ⟨hPau, ⟨ch, tail, hdec⟩, pv, s', hIP, hRP⟩ := hp
                refine ⟨⟨ch, tail, hdec, trivial⟩, fun x₂ hx₂ => ?_⟩
                obtain ⟨hStR, _⟩ := hHRes snap' pv s' t x₂ hPau ht hIP hRP hx₂ hm'
                refine ⟨ramPhaseHaltsAt_mono le_rfl le_rfl
                  (fun respBits snap₁ ⟨hm₁, hp₁⟩ => ⟨hm₁, ?_⟩)
                  (ramPhaseHaltsAt_of_stepAt hStR), fun _ => hCanRes snap' pv s' t x₂ hPau ht hIP hRP hx₂ hm'⟩
                rcases hp₁ with rfl | ⟨hEncR, _, s₁, hI₁, hR₁⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hEncR, hPostLoop x₂ hx₂ qTot _ snap₁ s₁ le_rfl hm₁ hI₁ hR₁⟩
  intro x₁ hx₁
  obtain ⟨hSt, _⟩ := hHInit x₁ hx₁
  exact ⟨ramPhaseHaltsAt_mono le_rfl le_rfl
    (fun outBits snap₀ ⟨hm₀, hdec₀, s₀, hI₀, hR₀⟩ =>
      ⟨hm₀, hdec₀, hPreLoop qTot counts snap₀ s₀ le_rfl hm₀ hI₀ hR₀⟩)
    (ramPhaseHaltsAt_of_stepAt hSt), fun _ => hCanInit x₁ hx₁⟩

private theorem guarded_chain_honest_kernels_of_red2_memOK_w {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nAns nIO qTot : ℕ)
    (counts : Fin 2 → ℕ) (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp)
    (hU : RedQueriesIn2 e2eActiveTag Rp)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (extraTbl_ok : ExtraPureMFTblOK ℓ w extraTbl)
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0))
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
      A 35 e2eActiveTag qc)
    (honest_to_A :
      let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
      ∀ g z a, MPrimSessHonest ℓ (e.toQ ⟨g, z⟩) a → A g z (e.ansBack ⟨g, z⟩ a))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (S_R qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (fP fO : (BhG S ℓ).Domain → ℕ)
    (XS₁ XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (xb_pre : CompXB A (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp.handlePre XS₁)
    (xb_post : CompXB A (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp.handlePost XS₂)
    (hReach :
      let J := prefixLiftIface ℓ Pt MP w hw0
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      (∀ v ∈ gsupp J A (wireEval Rp.init (.cons () .nil)), Reach1 qTot v.2) ∧
      (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, Q_in t →
        ∀ v ∈ gsupp J A (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
      (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
      (∀ t pv s, PausedT₀ t → Q_in t → ReachP t pv s → ∀ y : Bool,
        ∀ v ∈ gsupp J A (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
      (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, Q_in t →
        ∀ v ∈ gsupp J A (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2))
    (hPostResp :
      let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
        fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
      ∀ m t s, Q_in t → m < qTot → Reach2 (m + 1) s →
        ∀ v ∈ support (simulateQ
            (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl)
            (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)))),
          respOK t (Cd.rdec t v.1))
    (hSim : PrefixRed2SimHyp S ℓ MP w nIO qTot hw0 Rp extraTbl qc A rc a₁ b₁ a₂ b₂
      PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂)
    (hHalt : PrefixRed2HaltHyp S ℓ MP w nAns nIO qTot hw0 Rp extraTbl qc rc a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP) :
    let J := prefixLiftIface ℓ Pt MP w hw0
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    let RelM := MidRelQPausedT Rp Q_in PausedT₀
      (fun snap s => Inv2 qTot snap s ∧ Reach2 qTot s)
      (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s)
    RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
      qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True)
      (fun _ bs => bs.head? = some false)
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq) ∧
    RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
      (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
      (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
    (∀ (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool),
      (∀ a, AllGameQueries Q_in (Adv a)) →
      Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
        (simulateQ (liftImpl (implA J A))
          (R.eval1Kernel w RAMMacros.none
            ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) Adv () qTot))
        (simulateQ (liftImpl (implA J A)) (wireEval1 Rp Adv () qTot false))) ∧
    (∀ mid m, RelM mid m → ∀ y : Bool,
      simulateQ (implA J A)
          (R.eval2Kernel w RAMMacros.none
            ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid y qTot) =
        simulateQ (implA J A) (wireEval2 Rp m y qTot false)) := by
  intro J E EC R ansChal Q_in RelM
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  let sc := prefixSampCode ℓ Pt MP w hw0
  have hChainHalt := ramStage1ChainHalts_of_haltHyp_and_canon (counts := counts) hHalt
    (fun x₁ hx₁ => (hHalt.1 x₁ hx₁).2)
    (fun m snap s t ki hm hI hR hki ht hmem => (hHalt.2.1 m snap s t ki hm hI hR hki ht hmem).2)
    (fun m snap s bOut hm hI hR hbOut hmem => (hHalt.2.2.1 m snap s bOut hm hI hR hbOut hmem).2)
    (fun snap pv s t x₂ hPau ht hIP hRP hx₂ hmem => (hHalt.2.2.2.1 snap pv s t x₂ hPau ht hIP hRP hx₂ hmem).2)
    (fun m snap s t ki hm hI hR hki ht hmem => (hHalt.2.2.2.2.1 m snap s t ki hm hI hR hki ht hmem).2)
    (fun m snap s bOut x₂ hm hI hR hbOut hx₂ hmem => (hHalt.2.2.2.2.2 m snap s bOut x₂ hm hI hR hbOut hx₂ hmem).2)
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
    extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) A hw64 rfl
  have hGen := gen2_of_concreteOn_ops E sc qc e2eActiveTag Rp hExtOn hSampOK qc_ok hOps hU
    (le_refl 35) hwB
  have genPreL := concreteCompileComp_okAtL_on E sc qc e2eActiveTag hExtOn hSampOK qc_ok
    (le_refl 35) hwB xb_pre hOps.2.1 hU.handlePre
  have genPostL := concreteCompileComp_okAtL_on E sc qc e2eActiveTag hExtOn hSampOK qc_ok
    (le_refl 35) hwB xb_post hOps.2.2.2.2.1 hU.handlePost
  obtain ⟨hRinit, hRpre, hRcd, hRres, hRpost⟩ := hReach
  obtain ⟨⟨XI, hXI, bXI⟩, ⟨XC, hXC, bXC⟩, ⟨XR, hXR, bXR⟩, ⟨XF0, hXF0, bXF0⟩,
    ⟨reqI, reqP, reqC, reqR, reqO, reqF⟩,
    ⟨fitsI, fitsP, fitsC, fitsR, fitsO, fitsF⟩,
    hfP, hfO, dsInit, dsPre, dsCD, dsRes, dsPost, dsFin⟩ := hSim
  have hInitOK : PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.initP R.tInit
      (RAMSnapshot.empty numRegs) ((prefixWire S ℓ Pt).cIn₁.encode ()) Rp.init (.cons () .nil) id
      (fun p q => (prefixWire S ℓ Pt).cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) :=
    phaseOK_of_genOKC (hGen.init hXI) rc.init reqI _ _ _ bXI _ _ dsInit fitsI
  have hPreOK_canon : ∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s →
      Reach1 (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePreP (fP t)
        snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (PreRelCanon Rp t (prefixWire S ℓ Pt).game (prefixWire S ℓ Pt).cCh PausedT₀
          (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧ BhAnsWordWFSat w S ℓ t' a)
          (Inv1 m) (InvP t)) := by
    intro m t snap s ht hm hI hR
    obtain ⟨hfle, hds⟩ := dsPre m t snap s ht hm hI hR
    exact phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A _ hfle _ _ _ _ _ _
      (phaseOKG_of_genOKCF genPreL rc.pre reqP snap ((prefixWire S ℓ Pt).game.encQ t) _ _ le_rfl
        id _ hds (fitsP m t snap s ht hm hI hR))
  have hPreOK : ∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePreP (fP t)
        snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (PreRelPaused Rp t (prefixWire S ℓ Pt).game (prefixWire S ℓ Pt).cCh PausedT₀
          (Inv1 m) (InvP t)) :=
    fun m t snap s ht hm hI hR =>
      phaseOKG_mono_rel (fun _ _ h => h.toPaused) (hPreOK_canon m t snap s ht hm hI hR)
  have hCDOK : ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.chDoneP R.tCD snap
        ((prefixWire S ℓ Pt).cAOut.encode bOut) Rp.chDone (.cons s (.cons bOut .nil)) id
        (fun p c => (prefixWire S ℓ Pt).cCh.decodeOut p.1 = c ∧ Inv2 qTot p.2 s) :=
    fun m snap s bOut hm hI hR =>
      phaseOKG_of_genOKC (hGen.chDone hXC) rc.cd reqC _ _ _ (bXC m snap s bOut hm hI hR) _ _
        (dsCD m snap s bOut hm hI hR) (fitsC m snap s bOut hm hI hR)
  have hResOK_canon : ∀ snap pv s t (y : Bool), PausedT₀ t → Q_in t → InvP t snap pv s →
      ReachP t pv s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.resumeP R.tRes snap
        ((prefixWire S ℓ Pt).cIn₂.encode y) Rp.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode ((prefixWire S ℓ Pt).game.decR t p.1) ∧
          (prefixWire S ℓ Pt).game.decR t p.1 = q.1 ∧
          (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t q.1 ∧ BhAnsWordWFSat w S ℓ t q.1) ∧
          Inv2 qTot p.2 q.2) :=
    fun snap pv s t y hPau ht hI hR =>
      phaseOKG_of_genOKC (hGen.resume hXR) rc.res reqR _ _ _ (bXR t snap pv s y hPau ht hI hR) _ _
        (dsRes snap pv s t y hPau ht hI hR) (fitsR t snap pv s y hPau ht hI hR)
  have hResOK : ∀ snap pv s t (y : Bool), PausedT₀ t → Q_in t → True → InvP t snap pv s →
      ReachP t pv s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.resumeP R.tRes snap
        ((prefixWire S ℓ Pt).cIn₂.encode y) Rp.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
        (fun p q => (prefixWire S ℓ Pt).game.decR t p.1 = q.1 ∧ Inv2 qTot p.2 q.2) :=
    fun snap pv s t y hPau ht _ hI hR =>
      phaseOKG_mono_rel (fun _ _ h => ⟨h.2.1, h.2.2.2⟩) (hResOK_canon snap pv s t y hPau ht hI hR)
  have hPostOK_enc : ∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s →
      Reach2 (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePostP (fO t)
        snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
        (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode ((prefixWire S ℓ Pt).game.decR t p.1) ∧
          (prefixWire S ℓ Pt).game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2) := by
    intro m t snap s ht hm hI hR
    obtain ⟨hfle, hds⟩ := dsPost m t snap s ht hm hI hR
    exact phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A _ hfle _ _ _ _ _ _
      (phaseOKG_of_genOKCF genPostL rc.post reqO snap ((prefixWire S ℓ Pt).game.encQ t) _ _ le_rfl
        _ _ hds (fitsO m t snap s ht hm hI hR))
  have hPostOK : ∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePostP (fO t)
        snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
        (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
        (fun p q => (prefixWire S ℓ Pt).game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2) :=
    fun m t snap s ht hm hI hR =>
      phaseOKG_mono_rel (fun _ _ h => ⟨h.2.1, h.2.2⟩) (hPostOK_enc m t snap s ht hm hI hR)
  have hFinOK : ∀ m snap s bOut (y : Bool), True → m ≤ qTot → Inv2 m snap s → Reach2 m s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.finishP R.tFin snap
        ((prefixWire S ℓ Pt).cAOut.encode bOut ++ (prefixWire S ℓ Pt).cIn₂.encode y)
        Rp.finish (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => (prefixWire S ℓ Pt).cOut.decodeOut p.1 = o) :=
    fun m snap s bOut y _ hm hI hR =>
      phaseOKG_of_genOKC (hGen.finish hXF0) rc.fin reqF _ _ _ (bXF0 m snap s bOut y hm hI hR) _ _
        (dsFin m snap s bOut y hm hI hR) (fitsF m snap s bOut y hm hI hR)
  let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  have hAnsHonest : AnswersIn
      (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl) A :=
    answersIn_restrictHonest_comp eW (MPrimSessHonest ℓ) A honest_to_A
  have hPostLoopHonest : ∀ (fuel₂ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : Rp.σ.denote), fuel₂ ≤ qTot → Inv2 fuel₂ snap s → Reach2 fuel₂ s →
      RAMStage2PostLoopHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 nIO
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        (MPrimSessHonest ℓ) fuel₂ rem snap := by
    intro fuel₂
    induction fuel₂ with
    | zero => intro _ _ _ _ _ _; trivial
    | succ m ih =>
        intro rem snap s hle hI hR t ki _ _ ht pair hpair
        have hPM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePostP
          (hfO t ht) snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) _ _
          (hPostOK_enc m t snap s ht (by omega) hI hR)
        obtain ⟨v, hv, hvHon, hEnc, hDec, hI'⟩ :=
          phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
            R.handlePostP _ snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePost _ _ _ hPM
            (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest pair hpair
        have hResp := hPostResp m t s ht (by omega) hR v hvHon
        exact ⟨hEnc, hDec.symm ▸ hResp,
          ih _ pair.2 v.2 (by omega) hI' (hRpost m s (by omega) hR t ht v hv)⟩
  have hPreLoopHonest : ∀ (fuel₁ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : Rp.σ.denote), fuel₁ ≤ qTot → Inv1 fuel₁ snap s → Reach1 fuel₁ s →
      RAMStage1LoopHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot nIO
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) fuel₁ rem snap := by
    intro fuel₁
    induction fuel₁ with
    | zero => intro _ _ _ _ _ _ _ _ _ _; trivial
    | succ m ih =>
        intro rem snap s hle hI hR
        refine ⟨fun _ _ _ _ => trivial, fun t ki _ _ ht pair hpair => ?_⟩
        have hPM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePreP
          (hfP t ht) snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id _
          (hPreOK_canon m t snap s ht (by omega) hI hR)
        obtain ⟨v, hv, -, hRel⟩ :=
          phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
            R.handlePreP _ snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePre _ id _ hPM
            (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest pair hpair
        have hRv := hRpre m s (by omega) hR t ht v hv
        rcases v with ⟨vr, s'⟩ | ⟨vc, pv, s'⟩
        · obtain ⟨resp, hp1, hEnc, hDec, hResp, hI'⟩ := hRel
          rw [hp1]; dsimp only
          exact ⟨hEnc, hDec.symm ▸ hResp, ih _ pair.2 s' (by omega) hI' hRv⟩
        · obtain ⟨hPau, chBits, hp1, _, hIP⟩ := hRel
          rw [hp1]; dsimp only
          refine ⟨trivial, fun x₂ _ p₁ hp₁ => ?_⟩
          obtain ⟨vr2, hv2, -, hEnc2, hDec2, hResp2, hI2⟩ :=
            phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
              R.resumeP R.tRes pair.2 ((prefixWire S ℓ Pt).cIn₂.encode x₂) Rp.resume _ _ _
              (hResOK_canon pair.2 pv s' t x₂ hPau ht hIP hRv)
              (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest p₁ hp₁
          exact ⟨hEnc2, hDec2.symm ▸ hResp2, hPostLoopHonest qTot _ p₁.2 vr2.2 le_rfl hI2
            (hRres t pv s' hPau ht hRv x₂ vr2 hv2)⟩
  have hChainHonest : RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2
      qTot qTot counts nIO
      (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
      (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) := by
    intro x₁ _ p₀ hp₀
    cases x₁
    obtain ⟨v₀, hv₀, -, _, hI₀⟩ :=
      phaseOK_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.initP
        R.tInit (RAMSnapshot.empty numRegs) ((prefixWire S ℓ Pt).cIn₁.encode ()) Rp.init
        (.cons () .nil) id _ hInitOK (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest p₀ hp₀
    exact hPreLoopHonest qTot counts p₀.2 v₀.2 le_rfl hI₀ (hRinit v₀ hv₀)
  have hK1 : ∀ (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool),
      (∀ a, AllGameQueries Q_in (Adv a)) →
      Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
        (simulateQ (liftImpl (implA J A))
          (R.eval1Kernel w RAMMacros.none
            ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) Adv () qTot))
        (simulateQ (liftImpl (implA J A)) (wireEval1 Rp Adv () qTot false)) :=
    fun Adv hAdv =>
      eval1Kernel_coup_phases_kind_pausedT Rp _ _ _ _ _ _ _ _ _ _ _ _ [a₁, b₁] [a₂, b₂]
        ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J))
        Inv1 Inv2 InvP Reach1 Reach2 ReachP qTot qTot () fP hfP
        hRinit hRpre hRcd hInitOK hPreOK hCDOK
        (liftImpl (implA J A)) (answersInOpt_liftImpl _ A (answersIn_implA A)) Adv hAdv
  have hK2 : ∀ mid m, RelM mid m → ∀ y : Bool,
      simulateQ (implA J A)
          (R.eval2Kernel w RAMMacros.none
            ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid y qTot) =
        simulateQ (implA J A) (wireEval2 Rp m y qTot false) :=
    fun mid m hm y =>
      eval2Kernel_eq_phases_kind_pausedT (YOK := fun _ => True) Rp _ _ _ _ _ _ _ _ _ _ _ _
        [a₁, b₁] [a₂, b₂]
        ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J))
        Inv2 InvP Reach2 ReachP qTot fO hfO
        (fun t pv s hpau ht hr y' _ => hRres t pv s hpau ht hr y')
        hRpost hResOK hPostOK hFinOK mid m hm y trivial
  exact ⟨hChainHalt, hChainHonest, hK1, hK2⟩

private theorem packBits_len_add_one_le_sR_w {w nIO S_R : ℕ} (hw0 : 0 < w)
    (hHB_le : compNatHB nIO ≤ S_R) {bs : List Bool} (hlen : bs.length ≤ nIO) :
    (packBits w bs).length + 1 ≤ S_R := by
  rw [packBits_length hw0]
  have hwle := wordsFor_le_self w bs.length
  dsimp only [compNatHB] at hHB_le
  omega

private theorem allGameQueries_of_fit_w {S : Setup} {ℓ n : ℕ} {α : Type}
    (oa : OracleComp (unifSpec + BhG S ℓ) α) (h : AllGameQueriesFit n oa) :
    AllGameQueries (fun t => (BitCodec.encode t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rcases q with _ | _
      · simp only [AllGameQueriesFit, construct_query_bind] at h
        simp only [AllGameQueries, construct_query_bind]
        exact fun v => ih v (h v)
      · simp only [AllGameQueriesFit, construct_query_bind] at h
        simp only [AllGameQueries, construct_query_bind]
        exact ⟨h.1, fun v => ih v (h.2 v)⟩

private theorem wireBij_impl_to_ans_w {S₀ : Sig} {ιW ιX : Type} {W : OracleSpec ιW}
    {X : OracleSpec ιX} {J : Iface S₀ (unifSpec + W)} (B : WireBij W J)
    (implX : QueryImpl (unifSpec + W) (OracleComp X)) (A : AnsPred J)
    (h : ∀ g z a, a ∈ support (implX (.inr (B.toQ g z))) → A g z (B.ansBack g z a))
    (g : J.Tag) (z : (J.dom g).denote) (u : (unifSpec + W).Range (J.enc g z))
    (hu : u ∈ support (implX (J.enc g z))) :
    A g z (J.dec g z u) := by
  have go : ∀ (q0 : (unifSpec + W).Domain) (hq : q0 = .inr (B.toQ g z))
      (f : (unifSpec + W).Range q0 → (J.cod g).denote) (hf : HEq f (B.ansBack g z))
      (v : (unifSpec + W).Range q0),
      v ∈ support (implX q0) → A g z (f v) := by
    rintro _ rfl f hf v hv
    cases eq_of_heq hf
    exact h g z v hv
  exact go (J.enc g z) (B.enc_eq g z) (J.dec g z) (B.dec_heq g z) u hu

private theorem boolSerA_len_eq_w (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl

private theorem unitSerA_len_eq_w (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []).len = 0 := rfl

private theorem compInitPC_pccaps_193_w {ℓ w FB HB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natInitPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB HB room xMax lB tD tS (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, unitSerA_len_eq_w]; omega)
  rw [unitLayA_phaseDesLen, unitSerA_len_eq_w] at hsz
  have hlen := hsz.1
  exact pcCaps_of_init_wide hHB hFB (by dsimp only [compInitPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compCdPC_pccaps_193_w {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsL := prefixCtxSerA_len_le (ℓ := ℓ) (w := w) (Pt := Pt) (π := []) (by simp)
  have hsz := natCdPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_prefixCtxSerA [] o ho)
    (by rw [boolLayA_phaseDesLen]; omega)
  rw [boolLayA_phaseDesLen] at hsz
  have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compCdPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compFin2PC_pccaps_193_w {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natFin2PC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩
    boolPairLayA_noList (by rw [boolPairLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolPairLayA_phaseDesLen, boolSerA_len_eq_w]; omega)
  rw [boolPairLayA_phaseDesLen, boolSerA_len_eq_w] at hsz
  have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compFin2PC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compHandlePC_pccaps_193_w (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compHandlePC_size_wide S ℓ w (2 ^ 193) Pt hw4 h512 hwN FB room xMax lB tD tS hdst
    (by rw [hbhLen]; omega)
  exact pcCaps_of_bhPhase_wide h15 hFB h8ℓ hsz.1 hsz.2.1 hsz.2.2.1

private theorem compPreSaveQPC_pccaps_193_w (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := compPreSumSer_len_le S ℓ w Pt
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compPreSaveQPC_size_wide S ℓ w (2 ^ 193) Pt hw4 h512 hwN FB room xMax lB tD tS hdst
    (by rw [hbhLen]; omega)
  exact pcCaps_of_bhPhase_wide h15 hFB h8ℓ hsz.1 hsz.2.1 hsz.2.2.1

private theorem compResPairPC_pccaps_193_w (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hsz := compResPairPC_size_wide S ℓ w (2 ^ 193) Pt hw h15 hwN FB room xMax lB tD tS hdst
    (by omega)
  exact pcCaps_of_resPair_wide h15 hFB (by omega) hsz.2.1 hsz.2.2.1

private theorem fb_hb_le_193_w {w nIO : ℕ} (hWin : RAMWordWindow w) (hFits : Fits w nIO) :
    compNatFB nIO ≤ 2 ^ 193 ∧ compNatHB nIO ≤ 2 ^ 193 := by
  have hw192 : w ≤ 192 := hWin.2
  have hpow : 2 ^ w ≤ (2 : ℕ) ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hn192 : nIO < 2 ^ 192 := lt_of_lt_of_le hFits hpow
  have hc1 : (8 : ℕ) < 2 ^ 192 := by norm_num
  have hc2 : (756000016 : ℕ) < 2 ^ 192 := by norm_num
  have htwo : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
  refine ⟨?_, ?_⟩
  · dsimp only [compNatFB]
    calc nIO + 8 ≤ 2 ^ 192 + 2 ^ 192 := Nat.add_le_add (Nat.le_of_lt hn192) (Nat.le_of_lt hc1)
      _ = 2 ^ 193 := htwo
  · dsimp only [compNatHB]
    calc nIO + 756000016 ≤ 2 ^ 192 + 2 ^ 192 :=
          Nat.add_le_add (Nat.le_of_lt hn192) (Nat.le_of_lt hc2)
      _ = 2 ^ 193 := htwo

private theorem compNatRC2SaveQ_pccaps_room_layout_w {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {P : I.Tag → Prop}
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hEL : ExtLSize 16384 E) (hscL : SampL 16384 sc) (hqcL : QueryLOn 16384 P qc)
    (hReq : ∀ {Γ u} (c : Comp O I Γ u), compReq E (concreteExtCodeC sc qc) c ≤ 7 * compNodes c)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hU : RedQueriesIn2 P R)
    (hSz : R.size ≤ 108000000)
    (hNodes : compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
      compNodes R.resume + compNodes R.handlePost + compNodes R.finish ≤ 108000000)
    {nIO : ℕ} (hFB : compNatFB nIO ≤ 2 ^ 193) (hHB : compNatHB nIO ≤ 2 ^ 193)
    (xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : ℕ)
    (EC : ExtCodeC O I) (hEC : EC = concreteExtCodeC sc qc)
    (rc : RedCode2)
    (hrc : rc = compNatRC2SaveQ hw4 E EC R (compNatFB nIO) (compNatHB nIO)
      xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF) :
    (PCCaps (2 ^ 193) 16000 rc.init ∧ PCCaps (2 ^ 193) 16000 rc.pre ∧
      PCCaps (2 ^ 193) 16000 rc.cd ∧ PCCaps (2 ^ 193) 16000 rc.res ∧
      PCCaps (2 ^ 193) 16000 rc.post ∧ PCCaps (2 ^ 193) 16000 rc.fin) ∧
    (rc.init.dst ≤ 2 ^ 192 ∧ rc.pre.dst ≤ 2 ^ 192 ∧ rc.cd.dst ≤ 2 ^ 192 ∧
      rc.res.dst ≤ 2 ^ 192 ∧ rc.post.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192) ∧
    (compReq E EC R.init ≤ rc.init.room ∧ compReq E EC R.handlePre ≤ rc.pre.room ∧
      compReq E EC R.chDone ≤ rc.cd.room ∧ compReq E EC R.resume ≤ rc.res.room ∧
      compReq E EC R.handlePost ≤ rc.post.room ∧ compReq E EC R.finish ≤ rc.fin.room) ∧
    (LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.init) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.handlePre) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.chDone) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 4 (compReq E EC R.resume) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.handlePost) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.finish)) := by
  subst hEC hrc
  have hszEq : R.init.size + R.handlePre.size + R.chDone.size +
      R.resume.size + R.handlePost.size + R.finish.size = R.size := rfl
  have l1 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.init hU.init
  have l2 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.handlePre hU.handlePre
  have l3 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.chDone hU.chDone
  have l4 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.resume hU.resume
  have l5 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.handlePost hU.handlePost
  have l6 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.finish hU.finish
  have m1 : 16384 * compNodes R.init ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m2 : 16384 * compNodes R.handlePre ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m3 : 16384 * compNodes R.chDone ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m4 : 16384 * compNodes R.resume ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m5 : 16384 * compNodes R.handlePost ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m6 : 16384 * compNodes R.finish ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have hReq7 : ∀ k0, k0 ≤ compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
      compNodes R.resume + compNodes R.handlePost + compNodes R.finish →
      7 * k0 ≤ 7 * 108000000 := fun k0 hk0 => Nat.mul_le_mul_left 7 (hk0.trans hNodes)
  have hdst3 : (3 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hdst4 : (4 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hdst3_193 : (3 : ℕ) ≤ 2 ^ 193 := by norm_num
  have hdst4_193 : (4 : ℕ) ≤ 2 ^ 193 := by norm_num
  exact ⟨⟨compInitPC_pccaps_193_w Pt (by omega) hw192 hFB hHB hdst3_193 (le_trans l1 (by omega)),
      compPreSaveQPC_pccaps_193_w S Pt hw4 hw192 hFB h8ℓ hdst3_193 (le_trans l2 (by omega)),
      compCdPC_pccaps_193_w Pt (by omega) hw192 hFB hdst3_193 (le_trans l3 (by omega)),
      compResPairPC_pccaps_193_w S Pt (by omega) hw192 hFB hdst4_193 (le_trans l4 (by omega)),
      compHandlePC_pccaps_193_w S Pt hw4 hw192 hFB h8ℓ hdst3_193 (le_trans l5 (by omega)),
      compFin2PC_pccaps_193_w Pt (by omega) hw192 hFB hdst3_193 (le_trans l6 (by omega))⟩,
    ⟨hdst3, hdst3, hdst3, hdst4, hdst3, hdst3⟩,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    ⟨compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.init).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.handlePre).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.chDone).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 4 _ (by decide) (by decide)
        ((hReq R.resume).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.handlePost).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.finish).trans (hReq7 _ (by omega)))⟩⟩

private theorem guardedRC2Of_tPre_tSuf_xMax_w {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xP xO xF nIO : ℕ) (hnIO : nIO = sessionIOBound ℓ qep n)
    (rc : RedCode2) (hrc : rc = guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xP xO xF) :
    rc.pre.tPre = guardedTDS w nIO + 5 ∧
      rc.pre.tSuf = 25 + (3 + 2 * guardedTSP nIO) ∧
      rc.pre.xMax = xP ∧
      rc.post.tPre = guardedTDS w nIO + 5 ∧
      rc.post.tSuf = 14 + (3 + 2 * guardedTSO nIO) ∧
      rc.post.xMax = xO := by
  subst hnIO hrc
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem guardedRC2Of_phaseOverhead_bounds_w {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xP xO xF nIO : ℕ) (hnIO : nIO = sessionIOBound ℓ qep n)
    (rc : RedCode2) (hrc : rc = guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xP xO xF) :
    phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤
        xF + (nIO + 1) ∧
      phaseOverhead rc.pre ≤ xP + 165 * (nIO + 1) ∧
      phaseOverhead rc.post ≤ xO + 165 * (nIO + 1) ∧
      max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤ max xP xO + 165 * (nIO + 1) := by
  subst hnIO hrc
  let nIO := sessionIOBound ℓ qep n
  let rc := guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xP xO xF
  have hn268 : 268435456 ≤ nIO :=
    (by norm_num : 268435456 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n)
  have hw192 : w ≤ 192 := hWin.2
  have hi : phaseOverhead rc.init =
      (1 + (compNatTDI w + 5)) + (7 + (2 + 2 * compNatTSI)) + 0 + 1 := rfl
  have hc : phaseOverhead rc.cd =
      (compNatTDC w + 5) + (4 + (2 + 2 * compNatTSC)) + 250000 + 1 := rfl
  have hr : phaseOverhead rc.res =
      (compNatTDR w + 18) + (14 + (3 + 2 * guardedTSR)) + 0 + 1 := rfl
  have hf : phaseOverhead rc.fin =
      (compNatTDF w + 11) + (3 + (2 + 2 * compNatTSF)) + xF + 1 := rfl
  have hp : phaseOverhead rc.pre =
      (guardedTDS w nIO + 5) + (25 + (3 + 2 * guardedTSP nIO)) + xP + 1 := rfl
  have ho : phaseOverhead rc.post =
      (guardedTDS w nIO + 5) + (14 + (3 + 2 * guardedTSO nIO)) + xO + 1 := rfl
  have hPreLe : phaseOverhead rc.pre ≤ xP + 165 * (nIO + 1) := by
    rw [hp]; clear hi hc hr hf hp ho; clear_value nIO rc
    dsimp only [guardedTDS, bhQueryTightTD, guardedTSP]; omega
  have hPostLe : phaseOverhead rc.post ≤ xO + 165 * (nIO + 1) := by
    rw [ho]; clear hi hc hr hf hp ho hPreLe; clear_value nIO rc
    dsimp only [guardedTDS, bhQueryTightTD, guardedTSO]; omega
  have hEndLe : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin ≤ xF + (nIO + 1) := by
    rw [hi, hc, hr, hf]; clear hi hc hr hf hp ho hPreLe hPostLe; clear_value nIO rc
    dsimp only [compNatTDI, compNatTSI, compNatTDC, compNatTSC, compNatTDR, guardedTSR,
      compNatTDF, compNatTSF]; omega
  exact ⟨hEndLe, hPreLe, hPostLe,
    max_le (hPreLe.trans (Nat.add_le_add_right (le_max_left xP xO) _))
      (hPostLe.trans (Nat.add_le_add_right (le_max_right xP xO) _))⟩

private theorem red2_totalCost_bounds_w {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (qTot : ℕ) :
    qTot * max R.handlePre.cost R.handlePost.cost + R.finish.cost ≤ R.totalCost qTot ∧
      R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost +
        2 * (qTot * max R.handlePre.cost R.handlePost.cost) ≤ 2 * R.totalCost qTot := by
  have hm : max R.handlePre.cost R.handlePost.cost ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) :=
    (Nat.le_add_right _ _).trans (Nat.le_max_right _ _)
  have hmul := Nat.mul_le_mul_left qTot hm
  have hcd1 : R.chDone.cost ≤ max R.chDone.cost R.resume.cost := le_max_left _ _
  have hcd2 : R.resume.cost ≤ max R.chDone.cost R.resume.cost := le_max_right _ _
  dsimp only [TwoStageCostedReduction.totalCost]
  change qTot * max R.handlePre.cost R.handlePost.cost + R.finish.cost ≤
      R.init.cost + qTot * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) +
        max R.chDone.cost R.resume.cost + R.finish.cost ∧
    R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost +
      2 * (qTot * max R.handlePre.cost R.handlePost.cost) ≤
      2 * (R.init.cost + qTot * max I.uCost (max R.handlePre.cost R.handlePost.cost +
        Cd.codecCost) + max R.chDone.cost R.resume.cost + R.finish.cost)
  exact ⟨by linarith, by linarith⟩

private theorem compileRed2B_fixed_le_w {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (Rp' : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) {K : ℕ}
    (hOver : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin ≤ K) :
    (compileRed2B B w E EC Rp' rc).tInit + (compileRed2B B w E EC Rp' rc).tCD +
      (compileRed2B B w E EC Rp' rc).tRes + (compileRed2B B w E EC Rp' rc).tFin ≤
      B * Rp'.init.cost + B * Rp'.chDone.cost + B * Rp'.resume.cost + B * Rp'.finish.cost + K := by
  simp only [compileRed2B_tInit, compileRed2B_tCD, compileRed2B_tRes, compileRed2B_tFin]
  unfold phaseOverhead at hOver
  omega

private theorem budget_tight_of_22k {B_orig cXF : ℕ}
    (hB : B_orig ≤ 22000) (hcXF : cXF ≤ 2000) :
    2 * 35 * 123 + (B_orig + cXF) ≤ 54610 ∧
      35 * 245 + 2 * B_orig + cXF ≤ 54610 ∧
      35 * 245 + 2 * B_orig + cXF ≤ 65536 := by
  exact ⟨by omega, by omega, by omega⟩

private theorem phaseFuel35_eq_add_overhead_w {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (pc : PhaseCode) (c : Comp O I Γ t) :
    phaseFuel 35 pc c = 35 * c.cost + phaseOverhead pc := by
  dsimp only [phaseFuel, phaseOverhead]; linarith

private theorem hover_unif_scalar_w {ovEnd ovMax qTot xF xPO B_orig cXF MO c nIO : ℕ}
    (hovEnd : ovEnd ≤ xF + (nIO + 1))
    (hovMax : ovMax ≤ max xPO xPO + 165 * (nIO + 1))
    (hxFc : xF ≤ cXF * c)
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1))
    (hqMO : qTot * MO ≤ c) :
    ovEnd + qTot * ovMax ≤ (B_orig + cXF) * c + 652 * ((qTot + 1) * (nIO + 1)) := by
  have hm1 : ovMax ≤ B_orig * MO + 651 * (nIO + 1) := by
    rw [max_self, hxPO] at hovMax; linarith
  have hqMax : qTot * ovMax ≤ B_orig * c + 651 * (qTot * (nIO + 1)) := by
    calc qTot * ovMax
        ≤ qTot * (B_orig * MO + 651 * (nIO + 1)) := Nat.mul_le_mul_left qTot hm1
      _ = B_orig * (qTot * MO) + 651 * (qTot * (nIO + 1)) := by ring
      _ ≤ B_orig * c + 651 * (qTot * (nIO + 1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left B_orig hqMO) _
  have h652 : (nIO + 1) + 651 * (qTot * (nIO + 1)) ≤ 652 * ((qTot + 1) * (nIO + 1)) := by
    calc (nIO + 1) + 651 * (qTot * (nIO + 1))
        = (651 * qTot + 1) * (nIO + 1) := by ring
      _ ≤ (652 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 652 * ((qTot + 1) * (nIO + 1)) := by ring
  have hcx : B_orig * c + cXF * c = (B_orig + cXF) * c := by ring
  linarith

private theorem withKindFuels2_totalTime_tight_w {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (Rp' : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (f₁ f₂ : List ℕ) {qTot c B_orig cXF nIO T_u : ℕ}
    (hCost : Rp'.totalCost qTot ≤ 123 * c)
    (hover : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin + qTot * max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤
      (B_orig + cXF) * c + 652 * ((qTot + 1) * (nIO + 1)))
    (hB : 2 * 35 * 123 + (B_orig + cXF) ≤ 54610)
    (hTU : T_u = 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024) :
    RAMTwoStageTotalTime (withKindFuels2 (compileRed2B 35 w E EC Rp' rc) f₁ f₂) qTot T_u := by
  rw [ramTwoStageTotalTime_withKindFuels2]
  refine compileRed2B_totalTime_le 35 w E EC Rp' rc hCost hover ?_
  subst hTU
  have hBc : (2 * 35 * 123 + (B_orig + cXF)) * c ≤ 54610 * c := Nat.mul_le_mul_right c hB
  have hio : 652 * ((qTot + 1) * (nIO + 1)) ≤ 1024 * ((qTot + 1) * (nIO + 1)) :=
    Nat.mul_le_mul_right _ (by decide)
  have hring : 2 * 35 * (123 * c) + (B_orig + cXF) * c =
      (2 * 35 * 123 + (B_orig + cXF)) * c := by ring
  linarith

private theorem hb_ro_scalar_w {w nIO B_orig tPreP tSufP tPreO tSufO b₁ b₂ : ℕ}
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (htPreP : tPreP = guardedTDS w nIO + 5)
    (htSufP : tSufP = 25 + (3 + 2 * guardedTSP nIO))
    (htPreO : tPreO = guardedTDS w nIO + 5)
    (htSufO : tSufO = 14 + (3 + 2 * guardedTSO nIO))
    (hb1 : b₁ = tPreP + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + tSufP + 1)
    (hb2 : b₂ = tPreO + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + tSufO + 1) :
    max b₁ b₂ ≤ 35 * (122 * 1690) + B_orig * 1689 + 267 * (nIO + 1) := by
  subst htPreP htSufP htPreO htSufO hb1 hb2
  dsimp only [guardedTDS, bhQueryTightTD, guardedTSP, guardedTSO]
  exact max_le (by linarith) (by linarith)

private theorem ha_on_scalar_w {a₁ a₂ cP cO ovP ovO xPO B_orig MO nIO : ℕ}
    (ha1 : a₁ = 35 * cP + ovP) (ha2 : a₂ = 35 * cO + ovO)
    (hovP : ovP ≤ xPO + 165 * (nIO + 1)) (hovO : ovO ≤ xPO + 165 * (nIO + 1))
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1)) :
    max a₁ a₂ ≤ 35 * max cP cO + B_orig * MO + 651 * (nIO + 1) := by
  subst ha1 ha2 hxPO
  have hmP := le_max_left cP cO
  have hmO := le_max_right cP cO
  exact max_le (by linarith) (by linarith)

private theorem hXF_k_scalar_w {ovEnd xF cXF cK nIO : ℕ}
    (hovEnd : ovEnd ≤ xF + (nIO + 1)) (hxFk : xF ≤ cXF * cK) :
    ovEnd ≤ cXF * cK + (nIO + 1) := by linarith

private theorem hXF_sc_scalar_w (qTot nIO : ℕ) :
    nIO + 1 ≤ 1 * ((qTot + 1) * (nIO + 1)) + 0 := by
  calc nIO + 1 = 1 * (1 * (nIO + 1)) := by ring
    _ ≤ 1 * ((qTot + 1) * (nIO + 1)) + 0 :=
        Nat.le_add_right_of_le
          (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le qTot))))

private theorem ramKindBudget2_tight_of_costs {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (B_orig cXF qep w n : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (M_orig : ℕ)
    (hCostL :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let cnt := bhKindCounts b qStart qDR
      (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
        cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690) ≤
        245 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
    (hCostO :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let cnt := bhKindCounts b qStart qDR
      cnt 0 * M_orig + cnt 1 * 1689 ≤ 2 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ) {XF Xa Xb kF kF0 kA kB T_s : ℕ}
    (hB : 35 * 245 + 2 * B_orig + cXF ≤ 54610)
    (hXF :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤
        cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF)
    (ha : max a₁ a₂ ≤ 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig + Xa)
    (hb : max b₁ b₂ ≤ 35 * (122 * 1690) + B_orig * 1689 + Xb)
    (hXF_sc :
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0)
    (hXa_sc : Xa ≤ kA * (sessionIOBound ℓ qep n + 1))
    (hXb_sc : Xb ≤ kB * (sessionIOBound ℓ qep n + 1))
    (hk_sum : kF + kA + kB + 36 ≤ 1024) (hk0 : kF0 ≤ 1024)
    (hTS :
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      T_s = 54610 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ +
        1024 * ((qTot + 1) * (nIO + 1)) + 1024) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let cnt := bhKindCounts b qStart qDR
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    RAMKindBudget2 R w nIO 2 cnt T_s := by
  intro nIO qDR cnt R
  let qInst := Finset.sup (Finset.range qStart) qs
  let CB := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let qTot := b.q_total + qStart + qDR
  have hn512 : 512 ≤ nIO := five12_le_sessionIOBound ℓ qep n
  have hcnt0 : cnt 0 ≤ qTot := by
    dsimp only [cnt, bhKindCounts, qTot]; clear_value nIO qDR qInst R CB; omega
  have hcnt1 : cnt 1 ≤ qTot := by
    dsimp only [cnt, bhKindCounts, qTot]; clear_value nIO qDR qInst R CB; omega
  have hCostL' : (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690) ≤ 245 * CB :=
    hCostL
  have hCostO' : cnt 0 * M_orig + cnt 1 * 1689 ≤ 2 * CB := hCostO
  have hXF' : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin ≤ cXF * CB + XF := hXF
  have hfix := compileRed2B_fixed_le_w 35 w E EC Rp' rc hXF'
  have hio := hio_of_scaled w nIO qTot cnt hWin.1 hn512 hcnt0 hcnt1 hXF_sc hXa_sc hXb_sc hk_sum hk0
  have hTS' : T_s = 54610 * CB + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := hTS
  rw [hTS']
  refine ramKindBudget2_two (compileRed2B 35 w E EC Rp' rc) a₁ b₁ a₂ b₂ w nIO cnt _ ?_
  clear_value nIO qDR qInst cnt R CB qTot
  have hL35 : 35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
      35 * Rp'.finish.cost + cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost) +
      cnt 1 * (35 * (122 * 1690)) ≤ 35 * (245 * CB) := by
    have hring : 35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
        35 * Rp'.finish.cost + cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost) +
        cnt 1 * (35 * (122 * 1690)) =
        35 * ((Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
          cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690)) := by ring
    rw [hring]; exact Nat.mul_le_mul_left 35 hCostL'
  have hO_B : cnt 0 * (B_orig * M_orig) + cnt 1 * (B_orig * 1689) ≤ 2 * B_orig * CB := by
    calc cnt 0 * (B_orig * M_orig) + cnt 1 * (B_orig * 1689)
        = B_orig * (cnt 0 * M_orig + cnt 1 * 1689) := by ring
      _ ≤ B_orig * (2 * CB) := Nat.mul_le_mul_left B_orig hCostO'
      _ = 2 * B_orig * CB := by ring
  have hsum : 35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
      35 * Rp'.finish.cost +
      cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig) +
      cnt 1 * (35 * (122 * 1690) + B_orig * 1689) + cXF * CB ≤ 54610 * CB := by
    calc 35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
          35 * Rp'.finish.cost +
          cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig) +
          cnt 1 * (35 * (122 * 1690) + B_orig * 1689) + cXF * CB
        = (35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
            35 * Rp'.finish.cost +
            cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost) +
            cnt 1 * (35 * (122 * 1690))) +
          (cnt 0 * (B_orig * M_orig) + cnt 1 * (B_orig * 1689)) + cXF * CB := by ring
      _ ≤ 35 * (245 * CB) + 2 * B_orig * CB + cXF * CB :=
          Nat.add_le_add_right (Nat.add_le_add hL35 hO_B) _
      _ = (35 * 245 + 2 * B_orig + cXF) * CB := by ring
      _ ≤ 54610 * CB := Nat.mul_le_mul_right CB hB
  have ha1 : a₁ ≤ max a₁ a₂ := le_max_left _ _
  have ha2 : a₂ ≤ max a₁ a₂ := le_max_right _ _
  have hb1 : b₁ ≤ max b₁ b₂ := le_max_left _ _
  have hb2 : b₂ ≤ max b₁ b₂ := le_max_right _ _
  have h0 : cnt 0 * (max a₁ a₂ + ramKindIO w nIO) ≤
      cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig) +
        cnt 0 * (Xa + ramKindIO w nIO) := by
    calc cnt 0 * (max a₁ a₂ + ramKindIO w nIO)
        ≤ cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig +
            Xa + ramKindIO w nIO) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right ha _)
      _ = cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig) +
          cnt 0 * (Xa + ramKindIO w nIO) := by ring
  have h1 : cnt 1 * (max b₁ b₂ + ramKindIO w nIO) ≤
      cnt 1 * (35 * (122 * 1690) + B_orig * 1689) + cnt 1 * (Xb + ramKindIO w nIO) := by
    calc cnt 1 * (max b₁ b₂ + ramKindIO w nIO)
        ≤ cnt 1 * (35 * (122 * 1690) + B_orig * 1689 + Xb + ramKindIO w nIO) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hb _)
      _ = cnt 1 * (35 * (122 * 1690) + B_orig * 1689) + cnt 1 * (Xb + ramKindIO w nIO) := by ring
  have hm0 : cnt 0 * (a₁ + ramKindIO w nIO) ≤ cnt 0 * (max a₁ a₂ + ramKindIO w nIO) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right ha1 _)
  have hn0 : cnt 0 * (a₂ + ramKindIO w nIO) ≤ cnt 0 * (max a₁ a₂ + ramKindIO w nIO) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right ha2 _)
  have hm1 : cnt 1 * (b₁ + ramKindIO w nIO) ≤ cnt 1 * (max b₁ b₂ + ramKindIO w nIO) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hb1 _)
  have hn1 : cnt 1 * (b₂ + ramKindIO w nIO) ≤ cnt 1 * (max b₁ b₂ + ramKindIO w nIO) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hb2 _)
  omega

private theorem hQu_hQs_h3_scalar_w
    {T_u T_s M_u M_s c cK qTot nIO qI qCD qRes qFin cnt0 cnt1 mP mO m0 m1 maxPO totR : ℕ}
    (hTU : T_u = 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hTS : T_s = 54610 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hMU : M_u = 65536 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hMS : M_s = 65536 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hCost : totR ≤ 123 * c)
    (hPhase : qI + qCD + qRes + qFin + 2 * (qTot * maxPO) ≤ 2 * totR)
    (hm1 : qTot * mP ≤ qTot * maxPO)
    (hm2 : qTot * mO ≤ qTot * maxPO)
    (hCostK : (qI + qCD + qRes + qFin) + cnt0 * maxPO + cnt1 * (122 * 1690) ≤ 245 * cK)
    (hmul0 : cnt0 * m0 ≤ cnt0 * maxPO)
    (hmul1 : cnt1 * m1 ≤ cnt1 * (122 * 1690)) :
    (qI + qTot * mP + qCD + qRes + qTot * mO + qFin ≤ 246 * c) ∧
    (qI + cnt0 * m0 + cnt1 * m1 + qCD + qRes + qFin ≤ 245 * cK) ∧
    (2 * T_u + 16 * (qI + qTot * mP + qCD + qRes + qTot * mO + qFin) + 64 ≤
      3 * M_u + 2 ^ 17 * c) ∧
    (2 * T_s + 16 * (qI + cnt0 * m0 + cnt1 * m1 + qCD + qRes + qFin) + 64 ≤
      3 * M_s + 2 ^ 17 * cK) := by
  subst hTU hTS hMU hMS
  have hQu : qI + qTot * mP + qCD + qRes + qTot * mO + qFin ≤ 246 * c := by linarith
  have hQs : qI + cnt0 * m0 + cnt1 * m1 + qCD + qRes + qFin ≤ 245 * cK := by linarith
  have hpow17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  have h0 : 0 ≤ (qTot + 1) * (nIO + 1) := Nat.zero_le _
  exact ⟨hQu, hQs, by rw [hpow17]; linarith, by rw [hpow17]; linarith⟩

private theorem guardedRC2_sR_bounds_scalar_w
    (B_orig cXF w nIO qTot cnt0 cU cK ML finL MO : ℕ)
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hqTot1 : 1 ≤ qTot) (hcnt0_pos : 1 ≤ cnt0)
    (hB : 35 * 245 + 2 * B_orig + cXF ≤ 65536)
    (hML_tot : qTot * ML + finL ≤ 123 * cU)
    (hMO_q : qTot * MO ≤ cU)
    (hMO_k : cnt0 * MO ≤ 2 * cK)
    {xPO xF Δ Δ_tch S_R : ℕ}
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1))
    (hxF : xF ≤ cXF * cK)
    (hDeltaEq : Δ = bhQueryTightTD w nIO + 35 * ML + xPO + 1000000)
    (hDeltaTchEq : Δ_tch = bhQueryTD w nIO + 35 * ML + xPO + 1000000)
    (hSR : 2 * ((65536 * cU + 1024 * ((qTot + 1) * (nIO + 1)) + 1024) +
      (65536 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)) + nIO + 2 ≤ S_R) :
    Δ ≤ Δ_tch ∧
      Hmax (compNatHB nIO) Δ_tch (2 * qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤
        S_R ∧
      compNatHB nIO + (qTot + qTot + 2) * Δ +
        (compNatTDF w + (35 * finL + xF)) + compNatTSF ≤ S_R := by
  subst hxPO hDeltaEq hDeltaTchEq
  have hML_q : qTot * ML ≤ 123 * cU := (Nat.le_add_right _ _).trans hML_tot
  have hFinL : finL ≤ 123 * cU := (Nat.le_add_left _ _).trans hML_tot
  have hMO_1 : MO ≤ 2 * cK := by
    have h1 : 1 * MO ≤ cnt0 * MO := Nat.mul_le_mul_right MO hcnt0_pos
    linarith
  have h35ML : (2 * qTot + 3) * (35 * ML) ≤ 21525 * cU := by
    have h5 : (2 * qTot + 3) * ML ≤ 5 * (qTot * ML) := by
      have h1 : 1 * ML ≤ qTot * ML := Nat.mul_le_mul_right ML hqTot1
      calc (2 * qTot + 3) * ML = 2 * (qTot * ML) + 3 * (1 * ML) := by ring
        _ ≤ 2 * (qTot * ML) + 3 * (qTot * ML) := Nat.add_le_add_left (Nat.mul_le_mul_left 3 h1) _
        _ = 5 * (qTot * ML) := by ring
    calc (2 * qTot + 3) * (35 * ML) = 35 * ((2 * qTot + 3) * ML) := by ring
      _ ≤ 35 * (5 * (qTot * ML)) := Nat.mul_le_mul_left 35 h5
      _ ≤ 35 * (5 * (123 * cU)) := Nat.mul_le_mul_left 35 (Nat.mul_le_mul_left 5 hML_q)
      _ = 21525 * cU := by ring
  have hBMO : (2 * qTot + 3) * (B_orig * MO) ≤ 3 * B_orig * cU + 4 * B_orig * cK := by
    have h1MO : 1 * MO ≤ qTot * MO := Nat.mul_le_mul_right MO hqTot1
    have h21 : (2 * qTot + 1) * MO ≤ 3 * (qTot * MO) := by
      calc (2 * qTot + 1) * MO = 2 * (qTot * MO) + 1 * MO := by ring
        _ ≤ 2 * (qTot * MO) + qTot * MO := Nat.add_le_add_left h1MO _
        _ = 3 * (qTot * MO) := by ring
    have hsplit : (2 * qTot + 3) * (B_orig * MO) =
        B_orig * ((2 * qTot + 1) * MO) + 2 * B_orig * MO := by ring
    have hA : B_orig * ((2 * qTot + 1) * MO) ≤ 3 * B_orig * cU := by
      calc B_orig * ((2 * qTot + 1) * MO) ≤ B_orig * (3 * (qTot * MO)) :=
            Nat.mul_le_mul_left B_orig h21
        _ ≤ B_orig * (3 * cU) := Nat.mul_le_mul_left B_orig (Nat.mul_le_mul_left 3 hMO_q)
        _ = 3 * B_orig * cU := by ring
    have hC : 2 * B_orig * MO ≤ 4 * B_orig * cK := by
      calc 2 * B_orig * MO ≤ 2 * B_orig * (2 * cK) := Nat.mul_le_mul_left (2 * B_orig) hMO_1
        _ = 4 * B_orig * cK := by ring
    rw [hsplit]; exact Nat.add_le_add hA hC
  have hCoeffU : 21525 + 3 * B_orig + 35 * 123 ≤ 131072 := by linarith
  have hCoeffK : 4 * B_orig + cXF ≤ 131072 := by linarith
  have hCombU : 21525 * cU + 3 * B_orig * cU + 35 * (123 * cU) ≤ 131072 * cU := by
    calc 21525 * cU + 3 * B_orig * cU + 35 * (123 * cU)
        = (21525 + 3 * B_orig + 35 * 123) * cU := by ring
      _ ≤ 131072 * cU := Nat.mul_le_mul_right cU hCoeffU
  have hCombK : 4 * B_orig * cK + cXF * cK ≤ 131072 * cK := by
    calc 4 * B_orig * cK + cXF * cK = (4 * B_orig + cXF) * cK := by ring
      _ ≤ 131072 * cK := Nat.mul_le_mul_right cK hCoeffK
  have hMaxTS : max compNatTSI (max compNatTSC
      (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) = 48 * nIO + 9000000 := by
    dsimp only [compNatTSI, compNatTSC, guardedTSR, guardedTSP, guardedTSO]
    rw [max_self, max_eq_right (Nat.le_add_left _ _),
      max_eq_right ((by decide : 37210 ≤ 9000000).trans (Nat.le_add_left _ _)),
      max_eq_right ((by decide : 10 ≤ 9000000).trans (Nat.le_add_left _ _))]
  have hDeltaLe :
      bhQueryTightTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000 ≤
        bhQueryTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000 := by
    dsimp only [bhQueryTightTD, bhQueryTD]; linarith
  have hMR : 131072 * cU + 2048 * ((qTot + 1) * (nIO + 1)) + 131072 * cK ≤ S_R := by
    have := Nat.zero_le ((qTot + 1) * (nIO + 1)); linarith
  let Dt := bhQueryTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000
  have hexp : (2 * qTot + 3) * Dt =
      (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
      (2 * qTot + 3) * (35 * ML) + (2 * qTot + 3) * (B_orig * MO) := by
    dsimp only [Dt]; ring
  have hbht : bhQueryTD w nIO + 486 * (nIO + 1) + 1000000 ≤ 702 * (nIO + 1) := by
    dsimp only [bhQueryTD]; linarith
  have hmul1 : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) ≤
      (1404 * qTot + 2106) * (nIO + 1) := by
    calc (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000)
        ≤ (2 * qTot + 3) * (702 * (nIO + 1)) := Nat.mul_le_mul_left _ hbht
      _ = (1404 * qTot + 2106) * (nIO + 1) := by ring
  refine ⟨hDeltaLe, ?_, ?_⟩
  · rw [hMaxTS]
    have hHmax : Hmax (compNatHB nIO) Dt (2 * qTot + 1) = compNatHB nIO + (2 * qTot + 3) * Dt := rfl
    change Hmax (compNatHB nIO) Dt (2 * qTot + 1) + (48 * nIO + 9000000) ≤ S_R
    rw [hHmax, hexp]
    have hconst : compNatHB nIO + (48 * nIO + 9000000) ≤ 55 * (nIO + 1) := by
      dsimp only [compNatHB]; linarith
    have hcoef : (1404 * qTot + 2106) + 55 ≤ 2048 * (qTot + 1) := by linarith
    have hio_tight : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
        (compNatHB nIO + (48 * nIO + 9000000)) ≤ 2048 * ((qTot + 1) * (nIO + 1)) := by
      calc (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
            (compNatHB nIO + (48 * nIO + 9000000))
          ≤ (1404 * qTot + 2106) * (nIO + 1) + 55 * (nIO + 1) := Nat.add_le_add hmul1 hconst
        _ = ((1404 * qTot + 2106) + 55) * (nIO + 1) := by ring
        _ ≤ (2048 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ hcoef
        _ = 2048 * ((qTot + 1) * (nIO + 1)) := by ring
    linarith
  · have h2q : qTot + qTot + 2 ≤ 2 * qTot + 3 := by linarith
    have hMulD : (qTot + qTot + 2) *
        (bhQueryTightTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000) ≤
        (2 * qTot + 3) * Dt := Nat.mul_le_mul h2q hDeltaLe
    have hconst : compNatHB nIO + compNatTDF w + compNatTSF ≤ 5 * (nIO + 1) := by
      dsimp only [compNatHB, compNatTDF, compNatTSF]; linarith
    have hcoef : (1404 * qTot + 2106) + 5 ≤ 2048 * (qTot + 1) := by linarith
    have hio_tight : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
        (compNatHB nIO + compNatTDF w + compNatTSF) ≤ 2048 * ((qTot + 1) * (nIO + 1)) := by
      calc (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
            (compNatHB nIO + compNatTDF w + compNatTSF)
          ≤ (1404 * qTot + 2106) * (nIO + 1) + 5 * (nIO + 1) := Nat.add_le_add hmul1 hconst
        _ = ((1404 * qTot + 2106) + 5) * (nIO + 1) := by ring
        _ ≤ (2048 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ hcoef
        _ = 2048 * ((qTot + 1) * (nIO + 1)) := by ring
    have h35Fin : 35 * finL ≤ 35 * (123 * cU) := Nat.mul_le_mul_left 35 hFinL
    rw [hexp] at hMulD
    linarith

private theorem roQuery_exactX_le_xPO_w {x qlen nIO w B_orig MO xPO : ℕ}
    (hRo : x ≤ 98 * qlen + 10 * w + 1600000)
    (hq : qlen ≤ nIO) (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1)) :
    x ≤ xPO := by
  subst hxPO; have := Nat.zero_le (B_orig * MO); linarith

private theorem online_fuel_le_a_w {tPre cL cCost XS xMax xPO tSuf aFuel : ℕ}
    (hcL : cL ≤ cCost) (hXS : XS ≤ xPO) (hxMax : xMax = xPO)
    (ha : aFuel = tPre + (35 * cCost + xMax) + tSuf + 1) :
    tPre + (35 * cL + XS) + tSuf + 1 ≤ aFuel := by
  subst hxMax ha; linarith

private theorem roQuery_fuel_le_b_w {tPre cL XS tSuf qlen nIO w bFuel : ℕ}
    (hcL : cL ≤ 122 * 1690)
    (hXS : XS ≤ 98 * qlen + 10 * w + 1600000)
    (hq : qlen ≤ nIO)
    (hb : bFuel = tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + tSuf + 1) :
    tPre + (35 * cL + XS) + tSuf + 1 ≤ bFuel := by
  subst hb; linarith

private theorem delta_init_le_w {w cI xI td maxPO xPO D : ℕ}
    (hw192 : w ≤ 192) (hcI : cI ≤ 7500) (hxI : xI ≤ 0)
    (hD : D = td + 35 * maxPO + xPO + 1000000) :
    compNatTDI w + (35 * cI + xI) ≤ D := by
  subst hD; dsimp only [compNatTDI]; linarith

private theorem delta_cd_le_w {w cC td maxPO xPO D : ℕ}
    (hw192 : w ≤ 192) (hcC : cC ≤ 20000)
    (hD : D = td + 35 * maxPO + xPO + 1000000) :
    compNatTDC w + (35 * cC + 250000) ≤ D := by
  subst hD; dsimp only [compNatTDC]; linarith

private theorem delta_res_le_w {w cR td maxPO xPO D : ℕ}
    (hw192 : w ≤ 192) (hcR : cR ≤ 13000)
    (hD : D = td + 35 * maxPO + xPO + 1000000) :
    compNatTDR w + (35 * cR + 0) ≤ D := by
  subst hD; dsimp only [compNatTDR]; linarith

private theorem tsp_ge_37250_w (nIO : ℕ) : 37250 ≤ guardedTSP nIO := by
  dsimp only [guardedTSP]; linarith

private theorem guardedTDS_mono_w {w a b : ℕ} (h : a ≤ b) :
    bhQueryTightTD w a ≤ guardedTDS w b := by
  dsimp only [guardedTDS, bhQueryTightTD]; linarith

private theorem bhQueryTD_mono_w {w a b : ℕ} (h : a ≤ b) :
    bhQueryTD w a ≤ bhQueryTD w b := by
  dsimp only [bhQueryTD]; linarith

private theorem delta_handler_le_w {td cL cH maxPO XS xPO D : ℕ}
    (hcL : cL ≤ cH) (hcH : cH ≤ maxPO) (hXS : XS ≤ xPO)
    (hD : D = td + 35 * maxPO + xPO + 1000000) :
    td + (35 * cL + XS) ≤ D := by
  subst hD; linarith

private theorem len_le_sessionIOBound_w {m : ℕ} (hm : m ≤ 2) (ℓ qep n : ℕ) :
    m ≤ sessionIOBound ℓ qep n :=
  hm.trans ((by decide : 2 ≤ 512).trans (five12_le_sessionIOBound ℓ qep n))

private theorem fin_sR_le_of_xF_w {HB qTot Δ w cFin XF xF S_R : ℕ}
    (hxf : XF ≤ xF)
    (hFin : HB + (qTot + qTot + 2) * Δ + (compNatTDF w + (35 * cFin + xF)) + compNatTSF ≤ S_R) :
    HB + (qTot + qTot + 2) * Δ + (compNatTDF w + (35 * cFin + XF)) + compNatTSF ≤ S_R := by
  linarith

private theorem haltedPurePrefixRed2Guarded_tight_size_and_nodes_le_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    Rp'.size ≤ 108000000 ∧
      compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108000000 := by
  subst hRp'
  exact haltedPurePrefixRed2Guarded_tight_size_and_nodes_le S ℓ MP qep w nIO hWin b qStart qs hk hW

private theorem haltedPurePrefixRed2Guarded_perKind_cost_le_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let cnt := bhKindCounts b qStart qDR
    (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690) ≤
      245 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  subst hRp'
  exact haltedPurePrefixRed2Guarded_perKind_cost_le S ℓ MP qep w hw0 b qStart qs hk

private theorem preSum_inl_time_le_guardedTSP_w {S : Setup} {ℓ qep w n : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
      (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤
      guardedTSP (sessionIOBound ℓ qep n) := by
  have hEnc := encode_bhG_range_le_of_shortAnsAt t _ hSh
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have h17 : bhAnsBudgetTight S ℓ (.inl (.inl kq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht := compPreSumSer_inl_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht; dsimp only [guardedTSP]; omega
  · have h17 : bhAnsBudgetTight S ℓ (.inl (.inr cq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht := compPreSumSer_inl_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht; dsimp only [guardedTSP]; omega
  · have hIO := hEnc.trans (bhAnsBudgetTight_le_sessionIOBound S ℓ qep n (.inr ⟨i, sq⟩))
    have ht := bhRespPairSer_time_tight48_sm S ℓ w Pt (π := [true]) (by decide) i sq r
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    have hrdec : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).rdec =
        (e2eTargetGameCodecSat S ℓ Pt w).rdec := rfl
    rw [hq, hrdec] at ht
    have hmul := Nat.mul_le_mul_left 48 hIO
    have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
    generalize (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) = qt at ht ⊢
    dsimp only [compPreSumSer, nsersBranch, nsersPrefixed, List.length_singleton, guardedTSP]
    rw [hn0]; omega

private theorem respPair_time_le_of_shortAnsAt_inl_w {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (ht : ∃ x, t = .inl x)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ 9000000 := by
  obtain ⟨kq | cq, rfl⟩ := ht
  · have hEnc := encode_bhG_range_le_of_shortAnsAt (.inl (.inl kq)) _ hSh
    have h17 : bhAnsBudgetTight S ℓ (.inl (.inl kq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht1
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; omega
  · have hEnc := encode_bhG_range_le_of_shortAnsAt (.inl (.inr cq)) _ hSh
    have h17 : bhAnsBudgetTight S ℓ (.inl (.inr cq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht1
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; omega

private theorem guardPurePrefixRed2_sigma_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).σ = Rp.σ := rfl

private theorem guardPurePrefixRed2_pi_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).π = Rp.π := rfl

private theorem liftPureRed2_pi_w {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    (liftPureRed2 MP R).π = R.π := rfl

private theorem haltedPurePrefixRed2Guarded_sigma_eq_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ =
      PrefixExecSigmaTy S ℓ Pt :=
  (guardPurePrefixRed2_sigma_w S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)).trans
    (haltedPurePrefixRed2Sat_sigma_eq S ℓ MP qep w hw0 b qStart qDR qInst k)

private theorem haltedPurePrefixRed2Guarded_pi_eq_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π = .opt .nat :=
  (guardPurePrefixRed2_pi_w S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)).trans
    (liftPureRed2_pi_w MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k))))

private theorem qTot_le_of_two_mul_add_two_w {qTot cap : ℕ} (h : 2 * qTot + 2 ≤ cap) :
    qTot ≤ cap := by linarith

private theorem heq_of_eq_proj_w {α : Type} {x y : α} (h : x = y)
    {β : α → Type} (f : (a : α) → β a) : HEq (f x) (f y) := by
  subst h; exact HEq.rfl

private theorem uPre_eq_of_sigma_pi_w {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
    {σ π : Ty (atomicSig ℓ Pt)} (hσ : σ = PrefixExecSigmaTy S ℓ Pt) (hπ : π = .opt .nat) :
    Ty.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ)) =
    .sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))) := by
  subst hσ; subst hπ; rfl

private theorem uPost_eq_of_sigma_w {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (hσ : σ = PrefixExecSigmaTy S ℓ Pt) :
    Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ =
      .prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt) := by
  subst hσ; rfl

private theorem rpG_init_cd_res_exactX_of_guard_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I)
    (E E₀ : ExtCode (atomicPureOps ℓ Pt)) (hE : E = E₀)
    (EC EC₀ : ExtCodeC (atomicPureOps ℓ Pt) I) (hEC : EC = EC₀)
    (Rp' Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h : Rp' = guardPurePrefixRed2 S ℓ w Rp)
    (hXI : exactX A E₀ EC₀ Rp.init (.cons () .nil) = 0)
    (hXC : ∀ s bOut, exactX A E₀ EC₀ Rp.chDone (.cons s (.cons bOut .nil)) ≤ 250000)
    (hXR : ∀ s pv y, exactX A E₀ EC₀ Rp.resume (.cons s (.cons pv (.cons y .nil))) = 0) :
    exactX A E EC Rp'.init (.cons () .nil) ≤ 0 ∧
      (∀ s bOut, exactX A E EC Rp'.chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
      (∀ s pv y, exactX A E EC Rp'.resume (.cons s (.cons pv (.cons y .nil))) ≤ 0) := by
  subst h; subst hE; subst hEC
  exact ⟨hXI.le, hXC, fun s pv y => (hXR s pv y).le⟩

private theorem guarded_init_cd_res_exactX_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP_args w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
    exactX qcs.A E EC Rp'.init (.cons () .nil) ≤ 0 ∧
      (∀ s bOut, exactX qcs.A E EC Rp'.chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
      (∀ s pv y, exactX qcs.A E EC Rp'.resume (.cons s (.cons pv (.cons y .nil))) ≤ 0) :=
  rpG_init_cd_res_exactX_of_guard_w S ℓ w _ E _ hE EC _ hEC Rp'
    (haltedPurePrefixRed2Sat S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k) hRp'
    (prefix_XI_eq_zero S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qDR qInst k)
    (prefix_XC_le S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qDR qInst k)
    (prefix_XR_eq_zero S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qDR qInst k)

private theorem haltedPurePrefixRed2Guarded_init_cd_res_cost_le_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) :
    Rp'.init.cost ≤ 7500 ∧ Rp'.chDone.cost ≤ 20000 ∧ Rp'.resume.cost ≤ 13000 := by
  subst hRp'
  exact haltedPurePrefixRed2Guarded_init_cd_res_cost_le S ℓ MP qep w hw0 b qStart qDR qInst k

private theorem rpG_roQuery_of_eq_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I)
    (E E₀ : ExtCode (atomicPureOps ℓ Pt)) (hE : E = E₀)
    (EC EC₀ : ExtCodeC (atomicPureOps ℓ Pt) I) (hEC : EC = EC₀)
    (Rp' RpG : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (hRp : Rp' = RpG)
    (hCost : ∀ s sec,
      compCostAtL RpG.handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))))
            .nil)) ≤ 122 * 1690 ∧
        compCostAtL RpG.handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))))
            .nil)) ≤ 122 * 1690)
    (hX : ∀ s sec,
      let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
      exactX A E₀ EC₀ RpG.handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))))
            .nil)) ≤ 98 * qlen + 10 * w + 1600000 ∧
        exactX A E₀ EC₀ RpG.handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))))
            .nil)) ≤ 98 * qlen + 10 * w + 1600000) :
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    (∀ s sec,
      compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          122 * 1690 ∧
        compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          122 * 1690) ∧
    (∀ s sec,
      let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
      exactX A E EC Rp'.handlePre
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          98 * qlen + 10 * w + 1600000 ∧
        exactX A E EC Rp'.handlePost
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          98 * qlen + 10 * w + 1600000) := by
  subst hRp; subst hE; subst hEC
  exact ⟨hCost, hX⟩

private theorem guarded_roQuery_cost_and_x_for_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    (∀ s sec,
      compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          122 * 1690 ∧
        compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          122 * 1690) ∧
    (∀ s sec,
      let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
      exactX qcs.A E EC Rp'.handlePre
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          98 * qlen + 10 * w + 1600000 ∧
        exactX qcs.A E EC Rp'.handlePost
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          98 * qlen + 10 * w + 1600000) :=
  rpG_roQuery_of_eq_w S ℓ w _ E _ hE EC _ hEC Rp' _ hRp'
    (guarded_roQuery_compCostAtL_le S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
    (guarded_XS1_XS2_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qDR qInst k)

private theorem guarded_qfit12_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let nIO := sessionIOBound ℓ qep n
    (∀ t s, compQFit A (prefixNoSessQDom ℓ Pt MP w (hwPos hWin))
      Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ t s, (BitCodec.encode t).length ≤ nIO →
      compQFit A (prefixStage2QDom ℓ Pt MP w nIO (hwPos hWin))
        Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))) := by
  subst hRp'
  exact ⟨(haltedPrefixGuarded_stage1_compQFit S ℓ MP qep w hWin b qStart qDR qInst k A).2.1,
    (haltedPrefixGuarded_stage2_compQFit S ℓ MP qep w n hWin b qStart qDR qInst k A).2.1⟩

/-- **Opaque `For`-style 5-conjunct reachability invariant** over arbitrary `m`-indexed
`(Reach1, ReachP, Reach2)` (matching `GuardedPrefixReachOKFor` / `GuardedPrefixReachTightOKFor`
without unfolding `haltedPurePrefixRed2Guarded`). -/
@[expose] def PrefixReachTightGenFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (qTot : ℕ)
    (Reach1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)))
    (cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  (∀ v ∈ gsupp J A (wireEval cInit (.cons () .nil)), Reach1 qTot v.2) ∧
  (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
  (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
  (∀ t pv s, PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s → ∀ y : Bool,
    ∀ v ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
  (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2)

/-- **Opaque `For`-style 6-phase `compFitsW` bundle** over arbitrary `m`-indexed
`(Reach1, ReachP, Reach2)` (matching `PrefixFits6For` / `PrefixPhasesCompFitsWFor` without
unfolding `haltedPurePrefixRed2Guarded`). -/
@[expose] def PrefixFits6TightFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (qTot : ℕ)
    (Reach1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)))
    (cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
    (cCd : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cFin : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool) : Prop :=
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cInit (.cons () .nil) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cPre (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ m s (bOut : Bool), m ≤ qTot → Reach1 m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cCd (.cons s (.cons bOut .nil))) ∧
  (∀ t pv s (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cRes (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cPost (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ m s (bOut y : Bool), m ≤ qTot → Reach2 m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cFin (.cons s (.cons bOut (.cons y .nil))))

/-- **Generalized `m`-indexed Track-A obligation bundle on `Rp' := haltedPurePrefixRed2Guarded`**
supporting `m`-indexed reachability invariants `(Reach1, ReachP, Reach2)` (such as `hop2Prf-C`'s
unconditional zero-`h8Q` `PrefixReach{1,P,2}Tight ∧ PrefixKeyKiAndShortInv` across all
`64 ≤ w ≤ 192`). -/
structure PrefixTrackATightProps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (Reach1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ) : Prop where
  hR1_canon :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ m s, Reach1 m s →
      PrefixReach1Inv S ℓ nIO b qStart qTot
        (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) m s
  hRP_canon :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ t pv s, ReachP t pv s →
      PrefixReachPInv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) t pv s
  hR2_canon :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ m s, Reach2 m s →
      PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) m s
  hBudget : 2 * 35 * 123 + 2 * B_orig + cXF ≤ 65536
  reach_ok :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    PrefixReachTightGenFor S ℓ MP w nIO hw0 qcs.A qTot Reach1 ReachP Reach2
      Rp'.init Rp'.handlePre Rp'.resume Rp'.handlePost
  fits :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    PrefixFits6TightFor S ℓ MP w nIO hw0 qcs.A qTot Reach1 ReachP Reach2
      Rp'.init Rp'.handlePre Rp'.chDone Rp'.resume Rp'.handlePost Rp'.finish
  exactX_fin_le :
    let hw0 := hwPos hWin
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    ∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
      exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
        cXF * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
          (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
  exactX_pre_online_le :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach1 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1)
  exactX_post_online_le :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach2 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1)

/-- **Modular `m`-indexed Track-A obligation bundle on `Rp' := haltedPurePrefixRed2Guarded`**
generalizing `PrefixTrackAObligations` to arbitrary `m`-indexed reachability invariants
`(Reach1, ReachP, Reach2)`. -/
structure PrefixTrackATightObligations {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : Type where
  Reach1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop
  ReachP : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop
  Reach2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop
  B_orig : ℕ
  cXF : ℕ
  props : PrefixTrackATightProps S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    Reach1 ReachP Reach2 B_orig cXF

private abbrev RpGAllProps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w n : ℕ) (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt) (hπ : Rp'.π = .opt .nat) : Prop :=
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach1 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach1B m (cast (congrArg Ty.denote hσ) s)
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    let ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop := fun t pv s =>
      ReachPB t (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s)
    let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    ((∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A (wireEval Rp'.init (.cons () .nil)),
        Reach1 qTot v.2) ∧
      (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
        ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
          (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
      (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
      (∀ t pv s, PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s → ∀ y : Bool,
        ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
          (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
      (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
        ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
          (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2)) ∧
    (compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.init (.cons () .nil) ∧
      (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePre
          (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m s bOut, m ≤ qTot → Reach1 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.chDone (.cons s (.cons bOut .nil))) ∧
      (∀ t pv s (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.resume
          (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePost
          (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.finish
          (.cons s (.cons bOut (.cons y .nil))))) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      ∀ ctx pv s', .inr (ctx, pv, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
        (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → PausedT t) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      ∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
        (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t r) ∧
        BhAnsWordWFSat w S ℓ t (Cd.rdec t r)) ∧
    (∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
        (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
        BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1)) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
        (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (Cd.qenc t, v.1) + 5) ≤ guardedTSO nIO) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ support (simulateQ
          (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl)
          (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)))),
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
          BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1))

private theorem rpG_all_props_of_heq_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (hR1_canon :
      let nIO := sessionIOBound ℓ qep n
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      ∀ m s, Reach1B m s →
        PrefixReach1Inv S ℓ nIO b qStart qTot
          (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) m s)
    (hRP_canon :
      let nIO := sessionIOBound ℓ qep n
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      ∀ t pv s, ReachPB t pv s →
        PrefixReachPInv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) t pv s)
    (hR2_canon :
      let nIO := sessionIOBound ℓ qep n
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      ∀ m s, Reach2B m s →
        PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) m s)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hπ : Rp'.π = .opt .nat)
    {cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))}
    {cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))))}
    {cCd : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt))}
    {cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cFin : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool}
    (hcInit : HEq Rp'.init cInit)
    (hcPre : HEq Rp'.handlePre cPre)
    (hcCd : HEq Rp'.chDone cCd)
    (hcRes : HEq Rp'.resume cRes)
    (hcPost : HEq Rp'.handlePost cPost)
    (hcFin : HEq Rp'.finish cFin)
    (hReach : PrefixReachTightGenFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      Reach1B ReachPB Reach2B cInit cPre cRes cPost)
    (hFits : PrefixFits6TightFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      Reach1B ReachPB Reach2B cInit cPre cCd cRes cPost cFin)
    (hPreAns : GuardedPreAnsFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      b qStart (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) cPre)
    (hResInv : PrefixResumeInvOKFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      b qStart (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (PrefixCanonicalInv S ℓ b qStart) cRes)
    (hPostSer : ∀ {m : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain},
      m < prefixQTot b qStart qs →
      PrefixReach2Inv S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs)
        (PrefixCanonicalInv S ℓ b qStart) (m + 1) s →
      (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n →
      ∀ (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote),
        rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
          (prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
          (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
        2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
          ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, rs.1) + 5) ≤
          guardedTSO (sessionIOBound ℓ qep n))
    (hPostHon : GuardedPostBhAnsFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      (prefixHonestAnsPred ℓ Pt MP w (hwPos hWin))
      b qStart (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (PrefixCanonicalInv S ℓ b qStart) cPost) :
    RpGAllProps S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs Reach1B ReachPB Reach2B Rp' hσ hπ := by
  cases Rp'
  dsimp only at hσ hπ hcInit hcPre hcCd hcRes hcPost hcFin ⊢
  subst hσ; subst hπ
  have eI := eq_of_heq hcInit; subst eI
  have eP := eq_of_heq hcPre; subst eP
  have eC := eq_of_heq hcCd; subst eC
  have eR := eq_of_heq hcRes; subst eR
  have eO := eq_of_heq hcPost; subst eO
  have eF := eq_of_heq hcFin; subst eF
  dsimp only [RpGAllProps]
  simp only [cast_eq]
  have huW := two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK hWin hW
  have huW' : 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 4 < 2 ^ (w - 32) := huW
  refine ⟨hReach, hFits, ?_, ?_, ?_, ?_, ?_⟩
  · intro m t s ht hm hR1 ctx pv s' hInr
    exact ((prefixReachP_iff S ℓ (sessionIOBound ℓ qep n) b qStart
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) t pv s').1
      (hRP_canon t pv s' (hReach.2.1 m s hm hR1 t ht (.inr (ctx, pv, s')) hInr)).1).2.1
  · intro m t s ht hm hR1 r s' hr
    have hPost := hPreAns m s t hm (hR1_canon (m + 1) s hR1) ht (.inl (r, s')) hr (r, s') rfl
    exact bhAns_of_prefixHandleAnsPost S ℓ w _ hWin (by omega) t r hPost
  · intro t pv s y _ hRP v hv
    have hRes := hResInv _ t pv s y (hRP_canon t pv s hRP) v hv
    exact bhAns_of_prefixHandleAnsPost S ℓ w _ hWin (by omega) t v.1 hRes.2
  · intro m t s ht hm hR2 v hv
    exact hPostSer hm (hR2_canon (m + 1) s hR2) ht v hv
  · intro m t s ht hm hR2 v hv
    exact hPostHon m s t hm (hR2_canon (m + 1) s hR2) ht v
      (mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest ℓ Pt MP w (hwPos hWin) _ hv)

private theorem rpG_exactX_fin_of_heq_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop) (cXF : ℕ)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    {cFin : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool}
    (hcFin : HEq Rp'.finish cFin)
    (hFinX :
      let hw0 := hwPos hWin
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
      ∀ m s bOut (y : Bool), m ≤ qTot → Reach2B m s →
        exactX qcs.A (compFullEMFInst ℓ Pt w hWin)
          (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc)
          cFin (.cons s (.cons bOut (.cons y .nil))) ≤
          cXF * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
            (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    ∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
      exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
        cXF * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
          (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) := by
  cases Rp'; dsimp only at hσ hcFin ⊢
  subst hσ; subst hE; subst hEC
  have eF := eq_of_heq hcFin; subst eF
  simp only [cast_eq]; exact hFinX

private theorem rpG_exactX_pre_of_heq_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop) (B_orig MO MO₀ : ℕ) (hMO : MO = MO₀)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hπ : Rp'.π = .opt .nat)
    {uPre : Ty (atomicSig ℓ Pt)}
    (huPre : uPre = .sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))))
    {cPreX : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] uPre}
    (hcPreX : HEq Rp'.handlePre cPreX)
    (hPreOn :
      let hw0 := hwPos hWin
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
        Reach1B (m + 1) s →
        exactX qcs.A (compFullEMFInst ℓ Pt w hWin)
          (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc)
          cPreX (.cons s (.cons (Cd.qenc t) .nil)) ≤
          B_orig * MO₀ + 486 * (nIO + 1)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach1 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach1B m (cast (congrArg Ty.denote hσ) s)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach1 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * MO + 486 * (nIO + 1) := by
  cases Rp'; dsimp only at hσ hπ hcPreX ⊢
  subst hσ; subst hπ; subst huPre; subst hE; subst hEC; subst hMO
  have eP := eq_of_heq hcPreX; subst eP
  simp only [cast_eq]; exact hPreOn

private theorem rpG_exactX_post_of_heq_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop) (B_orig MO MO₀ : ℕ) (hMO : MO = MO₀)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    {uPost : Ty (atomicSig ℓ Pt)}
    (huPost : uPost = .prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
    {cPostX : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] uPost}
    (hcPostX : HEq Rp'.handlePost cPostX)
    (hPostOn :
      let hw0 := hwPos hWin
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
        Reach2B (m + 1) s →
        exactX qcs.A (compFullEMFInst ℓ Pt w hWin)
          (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc)
          cPostX (.cons s (.cons (Cd.qenc t) .nil)) ≤
          B_orig * MO₀ + 486 * (nIO + 1)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach2 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * MO + 486 * (nIO + 1) := by
  cases Rp'; dsimp only at hσ hcPostX ⊢
  subst hσ; subst huPost; subst hE; subst hEC; subst hMO
  have eO := eq_of_heq hcPostX; subst eO
  simp only [cast_eq]; exact hPostOn

private theorem guarded_props_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ)
    (trP : PrefixTrackATightProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      Reach1B ReachPB Reach2B B_orig cXF)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hπ : Rp'.π = .opt .nat)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    RpGAllProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs Reach1B ReachPB Reach2B Rp' hσ hπ :=
  let hw0 := hwPos hWin
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let hu144 : 2 * qTot + 2 ≤ 2 ^ 144 :=
    two_prefixQTot_add_two_le_144 S ℓ qep w n b qStart qs hWin hW
  let hqStart_le := qStart_le_two_pow_32_add_prefixQTot_succ b qStart qs
  let hMPrimA := mprimGuardOn_prefixLiftAnsPred ℓ Pt MP_args w hw0 (9 * ℓ + 2 ^ 23) nIO
  rpG_all_props_of_heq_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k hW
    Reach1B ReachPB Reach2B trP.hR1_canon trP.hRP_canon trP.hR2_canon Rp' hσ hπ
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.init)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.handlePre)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.chDone)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.resume)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.handlePost)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.finish)
    trP.reach_ok trP.fits
    (guardedPreAns_closed S ℓ MP_args qep w nIO hWin hMPrimA b qStart qDR qInst k qTot
      (qTot_le_of_two_mul_add_two_w hu144))
    (guarded_resume_reach2_and_ansPost_with_inv S ℓ MP_args qep w nIO hw0 b qStart qDR qInst k
      qTot hqStart_le (drvFlipPres_canonicalInv S ℓ b qStart))
    (fun hm hs ht rs hrs =>
      guarded_handlePost_ser_time_le S ℓ MP_args qep w n hWin b qStart qs k hW hm hs ht rs hrs)
    (prefixAnsOKWithInv_and_ex_honest S ℓ MP_args qep w n hWin b qStart qs k hW).1.2.2

private theorem guarded_exactX_fin_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ)
    (trP : PrefixTrackATightProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      Reach1B ReachPB Reach2B B_orig cXF)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP_args w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    ∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
      exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
        cXF * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
          (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) :=
  rpG_exactX_fin_of_heq_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs Reach2B cXF
    E hE EC hEC Rp' hσ (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.finish) trP.exactX_fin_le

private theorem guarded_exactX_pre_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ)
    (trP : PrefixTrackATightProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      Reach1B ReachPB Reach2B B_orig cXF)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP_args w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hπ : Rp'.π = .opt .nat)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (MO : ℕ)
    (hMO : MO = max ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePre.cost
      ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePost.cost) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach1 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach1B m (cast (congrArg Ty.denote hσ) s)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach1 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * MO + 486 * (nIO + 1) :=
  rpG_exactX_pre_of_heq_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs
    Reach1B B_orig MO _ hMO E hE EC hEC Rp' hσ hπ
    (uPre_eq_of_sigma_pi_w S ℓ w
      (haltedPurePrefixRed2Guarded_sigma_eq_w S ℓ MP_args qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
      (haltedPurePrefixRed2Guarded_pi_eq_w S ℓ MP_args qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k))
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.handlePre) trP.exactX_pre_online_le

private theorem guarded_exactX_post_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ)
    (trP : PrefixTrackATightProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      Reach1B ReachPB Reach2B B_orig cXF)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP_args w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (MO : ℕ)
    (hMO : MO = max ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePre.cost
      ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePost.cost) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach2 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * MO + 486 * (nIO + 1) :=
  rpG_exactX_post_of_heq_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs
    Reach2B B_orig MO _ hMO E hE EC hEC Rp' hσ
    (uPost_eq_of_sigma_w S ℓ w
      (haltedPurePrefixRed2Guarded_sigma_eq_w S ℓ MP_args qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k))
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.handlePost) trP.exactX_post_online_le

private theorem qStart_pos_cnt0_w (b : QueryBudget) (qStart qDR : ℕ) {k : ℕ} (hk : k < qStart) :
    1 ≤ bhKindCounts b qStart qDR 0 := by
  rw [bhKindCounts_zero]; omega

private theorem qStart_pos_qTot_w (b : QueryBudget) (qStart qDR : ℕ) {k : ℕ} (hk : k < qStart) :
    1 ≤ b.q_total + qStart + qDR := by
  omega

private theorem cnt_le_qTot_w (b : QueryBudget) (qStart qDR : ℕ) :
    bhKindCounts b qStart qDR 0 ≤ b.q_total + qStart + qDR ∧
      bhKindCounts b qStart qDR 1 ≤ b.q_total + qStart + qDR := by
  rw [bhKindCounts_zero, bhKindCounts_one]; exact ⟨by omega, by omega⟩

private theorem qTot_add_qTot_add_one_w (qTot : ℕ) : qTot + qTot + 1 = 2 * qTot + 1 := by
  omega

private theorem sessionGameAnsBound_le_sessionIOBound_w (ℓ qep n : ℕ) :
    sessionGameAnsBound ℓ qep n ≤ sessionIOBound ℓ qep n := by
  dsimp only [sessionIOBound]; omega

private theorem one_le_sessionGameAnsBound_w (ℓ qep n : ℕ) :
    1 ≤ sessionGameAnsBound ℓ qep n := by
  dsimp only [sessionGameAnsBound, CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega

private theorem twentyThree_w_add_30_le_w {w : ℕ} (hw192 : w ≤ 192) :
    23 * w + 30 ≤ 128 * 35 := by
  omega

private theorem two_pow_28_val_le_sessionIOBound_w (ℓ qep n : ℕ) :
    268435456 ≤ sessionIOBound ℓ qep n :=
  (by norm_num : 268435456 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n)

private theorem pred_lt_of_le_w {m qTot : ℕ} (h : m + 1 ≤ qTot) : m < qTot := h

private theorem le_of_succ_le_w {m qTot : ℕ} (h : m + 1 ≤ qTot) : m ≤ qTot :=
  Nat.le_of_lt h

private theorem wExec_sum_le_w (cnt0 cnt1 w0 w1 xF : ℕ) :
    let wPreK : Fin 2 → ℕ := fun ki => if ki.val = 0 then w0 else w1
    0 + cnt0 * max (wPreK 0) (wPreK 0) + cnt1 * max (wPreK 1) (wPreK 1) +
      max 3906 0 + xF / 64 ≤ cnt0 * w0 + cnt1 * w1 + 3906 + xF / 64 := by
  intro wPreK
  simp only [wPreK, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, max_self, Nat.zero_add]
  have hmax : max 3906 0 = 3906 := by decide
  rw [hmax]

/-- All-regime word & slack inequality (`B_orig ≤ 22000, cXF ≤ 2000`):
bounds `2 * min T_u T_s + 16 * min Q_u Q_s + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64`
by `4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min` (using `124,196 ≤ 393,216` on `c_min`,
`2,168 ≤ 4,096` on `(qTot + 1) * (nIO + 1)`, and `2,112 ≤ 4,096` constant). -/
private theorem slack_words_ineq_scalar
    {B_orig cXF MO w nIO qTot cnt0 cnt1 c c_K c_min Q_u Q_s xPO xF T_u T_s W_exec : ℕ}
    (hB_orig : B_orig ≤ 22000) (hcXF : cXF ≤ 2000)
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hcnt0_q : cnt0 ≤ qTot) (hcnt1_q : cnt1 ≤ qTot)
    (hqMO : qTot * MO ≤ c)
    (hkMO : cnt0 * MO ≤ 2 * c_K)
    (hc_min : c_min = min c c_K)
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1))
    (hxF : xF = cXF * min c_K c)
    (hTU : T_u = 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hTS : T_s = 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hQu : Q_u ≤ 246 * c)
    (hQs : Q_s ≤ 245 * c_K)
    (hW : W_exec = cnt0 * (xPO / 64) + cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64) :
    2 * min T_u T_s + 16 * min Q_u Q_s + 600 * (2 * c_min + 2 * c_min) + 12 * W_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := by
  have hxPO_div : xPO / 64 ≤ 344 * MO + 8 * (nIO + 1) := by
    subst hxPO
    have hmul : B_orig * MO + 486 * (nIO + 1) ≤ (344 * MO + 8 * (nIO + 1)) * 64 := by
      have h1 : B_orig * MO ≤ 22000 * MO := Nat.mul_le_mul_right MO hB_orig
      linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt0_xPO : cnt0 * (xPO / 64) ≤ 688 * c_min + 8 * (qTot * (nIO + 1)) := by
    have hstep : cnt0 * (xPO / 64) ≤ 344 * (cnt0 * MO) + 8 * (cnt0 * (nIO + 1)) := by
      calc cnt0 * (xPO / 64)
          ≤ cnt0 * (344 * MO + 8 * (nIO + 1)) := Nat.mul_le_mul_left cnt0 hxPO_div
        _ = 344 * (cnt0 * MO) + 8 * (cnt0 * (nIO + 1)) := by ring
    have hcnt0_nIO : cnt0 * (nIO + 1) ≤ qTot * (nIO + 1) := Nat.mul_le_mul_right _ hcnt0_q
    have hcnt0_MO : cnt0 * MO ≤ 2 * c_min := by
      rw [hc_min]
      rcases Nat.le_total c c_K with hle | hle
      · rw [Nat.min_eq_left hle]
        exact (Nat.mul_le_mul_right MO hcnt0_q).trans (hqMO.trans (by omega))
      · rw [Nat.min_eq_right hle]
        exact hkMO
    linarith
  have hro_div : (98 * nIO + 10 * w + 1600000) / 64 ≤ 2 * (nIO + 1) := by
    have hmul : 98 * nIO + 10 * w + 1600000 ≤ (2 * (nIO + 1)) * 64 := by linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt1_ro : cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) ≤ 2 * (qTot * (nIO + 1)) := by
    calc cnt1 * ((98 * nIO + 10 * w + 1600000) / 64)
        ≤ cnt1 * (2 * (nIO + 1)) := Nat.mul_le_mul_left cnt1 hro_div
      _ ≤ qTot * (2 * (nIO + 1)) := Nat.mul_le_mul_right _ hcnt1_q
      _ = 2 * (qTot * (nIO + 1)) := by ring
  have hxF_div : xF / 64 ≤ 32 * c_min := by
    subst hxF
    have hmin_comm : min c_K c = c_min := by rw [hc_min, Nat.min_comm]
    rw [hmin_comm]
    have hmul : cXF * c_min ≤ (32 * c_min) * 64 := by
      have h1 : cXF * c_min ≤ 2000 * c_min := Nat.mul_le_mul_right c_min hcXF
      linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hW_le : W_exec ≤ 720 * c_min + 10 * ((qTot + 1) * (nIO + 1)) := by
    rw [hW]
    have h3906 : 3906 ≤ 1 * (nIO + 1) := by linarith
    have hio10 : 8 * (qTot * (nIO + 1)) + 2 * (qTot * (nIO + 1)) + 1 * (nIO + 1) ≤
        10 * ((qTot + 1) * (nIO + 1)) := by
      calc 8 * (qTot * (nIO + 1)) + 2 * (qTot * (nIO + 1)) + 1 * (nIO + 1)
          = (10 * qTot + 1) * (nIO + 1) := by ring
        _ ≤ (10 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * ((qTot + 1) * (nIO + 1)) := by ring
    linarith
  have hMinT : min T_u T_s ≤ 54610 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    rw [hTU, hTS, hc_min]
    rcases Nat.le_total c c_K with hle | hle
    · rw [Nat.min_eq_left hle]; exact Nat.min_le_left _ _
    · rw [Nat.min_eq_right hle]; exact Nat.min_le_right _ _
  have hMinQ : min Q_u Q_s ≤ 246 * c_min := by
    rw [hc_min]
    rcases Nat.le_total c c_K with hle | hle
    · rw [Nat.min_eq_left hle]; exact (Nat.min_le_left _ _).trans hQu
    · rw [Nat.min_eq_right hle]
      exact (Nat.min_le_right _ _).trans (hQs.trans (by omega))
  have hRT : ramTime c_min qTot nIO =
      65536 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hpow17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [hRT, hpow17]
  linarith

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetSplit
    (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ w : ℕ)
    (hw192 : w ≤ 192)
    (h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ≤
      2 * bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ := by
  unfold bhE2ECostBudgetByKindN bhE2ECostBudgetSplit
  dsimp only
  have hM_on : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hM_ro : min b.q_ro b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hT1 :
      2 ^ 10 * (min b.q_on b.q_total + qStart + qDR + 1) *
          (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
            min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
              min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) ≤
      2 ^ 11 * (b.q_total + qStart + qDR + 1) *
          (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
            min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
              min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (by omega))
  have hLogLe : Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) ≤ 191 := by
    have hArgLt : min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1 < 2 ^ 192 := by
      have hPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
      have hBound : min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1 ≤
          3 * (b.q_total + qStart + qDR) + 1 := by omega
      exact lt_of_le_of_lt hBound (lt_of_lt_of_le h3q hPow)
    have hLt : Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) < 192 :=
      Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hArgLt
    omega
  clear h3q hw192
  have hMFJ : 25000 ≤ _root_.CryptoGames.LibsignalSession.maxForwardJumps := by
    unfold _root_.CryptoGames.LibsignalSession.maxForwardJumps; norm_num
  have hT2 :
      2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
          (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
      2 ^ 11 * (b.q_total + qStart + qDR + 1) *
          (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
            min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
              min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) := by
    have hL :
        2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
            (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
        2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hMid :
        2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 ≤
        2 ^ 11 * (b.q_total + qStart + qDR + 1) * 25000 := by
      have hC : (2 : ℕ) ^ 13 * 2 * 196 ≤ 2 ^ 11 * 25000 := by norm_num
      calc 2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196
          = (2 ^ 13 * 2 * 196) * (b.q_total + qStart + qDR + 1) := by ring
        _ ≤ (2 ^ 11 * 25000) * (b.q_total + qStart + qDR + 1) := Nat.mul_le_mul_right _ hC
        _ = 2 ^ 11 * (b.q_total + qStart + qDR + 1) * 25000 := by ring
    have hRHS : 25000 ≤
        min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
          min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
          10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
            min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
          _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1 :=
      hMFJ.trans (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ ℓ) (Nat.le_add_right _ 1)))
    exact hL.trans (hMid.trans (Nat.mul_le_mul_left _ hRHS))
  have h2 : ∀ x y : ℕ, x + x + y ≤ 2 * (x + y) := fun x y => by omega
  exact (Nat.add_le_add (Nat.add_le_add hT1 hT2) le_rfl).trans (h2 _ _)

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudget
    (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ w : ℕ)
    (hw192 : w ≤ 192)
    (h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ≤
      2 * bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
  unfold bhE2ECostBudgetByKindN bhE2ECostBudget
  dsimp only
  have hM_on : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hM_ro : min b.q_ro b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hId : min (min b.q_on b.q_total) S.N_id ≤ min b.q_total S.N_id :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hSpk : min (min b.q_on b.q_total) S.N_spk_tot ≤ min b.q_total S.N_spk_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hOpk : min (min b.q_on b.q_total) S.N_opk_tot ≤ min b.q_total S.N_opk_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hSend : min (min b.q_on b.q_total) S.N_send_tot ≤ min b.q_total S.N_send_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hRecv : min (min b.q_on b.q_total) S.N_recv_tot ≤ min b.q_total S.N_recv_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) ≤
      min qStart (min b.q_total S.N_send_tot) :=
    Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans hSend⟩
  have hT1 :
      2 ^ 10 * (min b.q_on b.q_total + qStart + qDR + 1) *
          (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
            min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
              min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) ≤
      2 ^ 10 * (b.q_total + qStart + qDR + 1) *
          (b.q_total + min b.q_total S.N_opk_tot +
            min qStart (min b.q_total S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
              min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have hLogLe : Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) ≤ 191 := by
    have hArgLt : min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1 < 2 ^ 192 := by
      have hPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
      have hBound : min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1 ≤
          3 * (b.q_total + qStart + qDR) + 1 := by omega
      exact lt_of_le_of_lt hBound (lt_of_lt_of_le h3q hPow)
    have hLt : Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) < 192 :=
      Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hArgLt
    omega
  clear h3q hw192
  have hMFJ : 25000 ≤ _root_.CryptoGames.LibsignalSession.maxForwardJumps := by
    unfold _root_.CryptoGames.LibsignalSession.maxForwardJumps; norm_num
  have hT2 :
      2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
          (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
      2 ^ 10 * (b.q_total + qStart + qDR + 1) *
          (b.q_total + min b.q_total S.N_opk_tot +
            min qStart (min b.q_total S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
              min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) := by
    have hL :
        2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
            (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
        2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hMid :
        2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 ≤
        2 ^ 10 * (b.q_total + qStart + qDR + 1) * 25000 := by
      have hC : (2 : ℕ) ^ 13 * 2 * 196 ≤ 2 ^ 10 * 25000 := by norm_num
      calc 2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196
          = (2 ^ 13 * 2 * 196) * (b.q_total + qStart + qDR + 1) := by ring
        _ ≤ (2 ^ 10 * 25000) * (b.q_total + qStart + qDR + 1) := Nat.mul_le_mul_right _ hC
        _ = 2 ^ 10 * (b.q_total + qStart + qDR + 1) * 25000 := by ring
    have hRHS : 25000 ≤
        b.q_total + min b.q_total S.N_opk_tot +
          min qStart (min b.q_total S.N_send_tot) + qInst + Nat.log 2 qep +
          10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
            min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
          _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1 :=
      hMFJ.trans (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ ℓ) (Nat.le_add_right _ 1)))
    exact hL.trans (hMid.trans (Nat.mul_le_mul_left _ hRHS))
  have hF :
      2 ^ 13 * min qStart (min (min b.q_on b.q_total) S.N_send_tot) *
          (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
            min (min b.q_on b.q_total) S.N_recv_tot + 1) ≤
      2 ^ 13 * min qStart (min b.q_total S.N_send_tot) *
          (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
            min b.q_total S.N_recv_tot + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hInst) (by omega)
  have h2 : ∀ x y : ℕ, x + x + y ≤ 2 * (x + y) := fun x y => by omega
  exact (Nat.add_le_add (Nat.add_le_add hT1 hT2) hF).trans (h2 _ _)

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin
    (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ w : ℕ)
    (hw192 : w ≤ 192)
    (h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ≤
      2 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  unfold bhE2ECostBudgetMin
  rcases le_total (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ) with hle | hle
  · rw [Nat.min_eq_left hle]
    exact bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudget S b qStart qDR qInst qep ℓ w hw192 h3q
  · rw [Nat.min_eq_right hle]
    exact bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ w hw192 h3q

/-- Split-only word & slack inequality (`c_K ≤ 2 * c ⇒ c_K ≤ 2 * c_min`): bounds
`2 * T_s + 600 * (2 * c_min + 2 * c_min) + 12 * W_exec + 64 ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min`,
allowing flat session prologues to use `T_split` directly against `modelTimeKi` / `cliTimeKi`. -/
private theorem slack_words_ineq_split_scalar
    {B_orig cXF MO w nIO qTot cnt0 cnt1 c c_K c_min xPO xF T_s W_exec : ℕ}
    (hB_orig : B_orig ≤ 22000) (hcXF : cXF ≤ 2000)
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hcnt0_q : cnt0 ≤ qTot) (hcnt1_q : cnt1 ≤ qTot)
    (hqMO : qTot * MO ≤ c)
    (hkMO : cnt0 * MO ≤ 2 * c_K)
    (hcK_le : c_K ≤ 2 * c)
    (hc_min : c_min = min c c_K)
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1))
    (hxF : xF = cXF * min c_K c)
    (hTS : T_s = 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hW : W_exec = cnt0 * (xPO / 64) + cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64) :
    2 * T_s + 600 * (2 * c_min + 2 * c_min) + 12 * W_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := by
  have hxPO_div : xPO / 64 ≤ 344 * MO + 8 * (nIO + 1) := by
    subst hxPO
    have hmul : B_orig * MO + 486 * (nIO + 1) ≤ (344 * MO + 8 * (nIO + 1)) * 64 := by
      have h1 : B_orig * MO ≤ 22000 * MO := Nat.mul_le_mul_right MO hB_orig
      linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt0_xPO : cnt0 * (xPO / 64) ≤ 688 * c_min + 8 * (qTot * (nIO + 1)) := by
    have hstep : cnt0 * (xPO / 64) ≤ 344 * (cnt0 * MO) + 8 * (cnt0 * (nIO + 1)) := by
      calc cnt0 * (xPO / 64)
          ≤ cnt0 * (344 * MO + 8 * (nIO + 1)) := Nat.mul_le_mul_left cnt0 hxPO_div
        _ = 344 * (cnt0 * MO) + 8 * (cnt0 * (nIO + 1)) := by ring
    have hcnt0_nIO : cnt0 * (nIO + 1) ≤ qTot * (nIO + 1) := Nat.mul_le_mul_right _ hcnt0_q
    have hcnt0_MO : cnt0 * MO ≤ 2 * c_min := by
      rw [hc_min]
      rcases Nat.le_total c c_K with hle | hle
      · rw [Nat.min_eq_left hle]
        exact (Nat.mul_le_mul_right MO hcnt0_q).trans (hqMO.trans (by omega))
      · rw [Nat.min_eq_right hle]
        exact hkMO
    linarith
  have hro_div : (98 * nIO + 10 * w + 1600000) / 64 ≤ 2 * (nIO + 1) := by
    have hmul : 98 * nIO + 10 * w + 1600000 ≤ (2 * (nIO + 1)) * 64 := by linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt1_ro : cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) ≤ 2 * (qTot * (nIO + 1)) := by
    calc cnt1 * ((98 * nIO + 10 * w + 1600000) / 64)
        ≤ cnt1 * (2 * (nIO + 1)) := Nat.mul_le_mul_left cnt1 hro_div
      _ ≤ qTot * (2 * (nIO + 1)) := Nat.mul_le_mul_right _ hcnt1_q
      _ = 2 * (qTot * (nIO + 1)) := by ring
  have hxF_div : xF / 64 ≤ 32 * c_min := by
    subst hxF
    have hmin_comm : min c_K c = c_min := by rw [hc_min, Nat.min_comm]
    rw [hmin_comm]
    have hmul : cXF * c_min ≤ (32 * c_min) * 64 := by
      have h1 : cXF * c_min ≤ 2000 * c_min := Nat.mul_le_mul_right c_min hcXF
      linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hW_le : W_exec ≤ 720 * c_min + 10 * ((qTot + 1) * (nIO + 1)) := by
    rw [hW]
    have h3906 : 3906 ≤ 1 * (nIO + 1) := by linarith
    have hio10 : 8 * (qTot * (nIO + 1)) + 2 * (qTot * (nIO + 1)) + 1 * (nIO + 1) ≤
        10 * ((qTot + 1) * (nIO + 1)) := by
      calc 8 * (qTot * (nIO + 1)) + 2 * (qTot * (nIO + 1)) + 1 * (nIO + 1)
          = (10 * qTot + 1) * (nIO + 1) := by ring
        _ ≤ (10 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * ((qTot + 1) * (nIO + 1)) := by ring
    linarith
  have hcK_min : c_K ≤ 2 * c_min := by
    rw [hc_min]
    rcases Nat.le_total c c_K with hle | hle
    · rw [Nat.min_eq_left hle]; exact hcK_le
    · rw [Nat.min_eq_right hle]; omega
  have hRT : ramTime c_min qTot nIO =
      65536 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hpow17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [hTS, hRT, hpow17]
  linarith

private theorem guardPurePrefixRed2_queriesIn4_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {P_tag : I.Tag → Prop}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h0 : QueriesIn P_tag Rp.init ∧ QueriesIn P_tag Rp.chDone ∧
      QueriesIn P_tag Rp.resume ∧ QueriesIn P_tag Rp.finish) :
    QueriesIn P_tag (guardPurePrefixRed2 S ℓ w Rp).init ∧
      QueriesIn P_tag (guardPurePrefixRed2 S ℓ w Rp).chDone ∧
      QueriesIn P_tag (guardPurePrefixRed2 S ℓ w Rp).resume ∧
      QueriesIn P_tag (guardPurePrefixRed2 S ℓ w Rp).finish := h0

private theorem haltedPurePrefixRed2Guarded_queriesIn_isPow8Tag_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) :
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.init ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.chDone ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.resume ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.finish := by
  subst hRp'
  exact guardPurePrefixRed2_queriesIn4_w S ℓ w _
    (haltedPurePrefixRed2Sat_queriesIn_isPow8Tag S ℓ MP qep w hw0 b qStart qDR qInst k)

private theorem compilePhase_compPreSaveQPC_tD_eq_w (S : Setup) {ℓ w : ℕ} (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD₁ tD₂ tS dst : ℕ)
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (E : ExtCode O) (EC : ExtCodeC O I) {Γ : List (Ty (atomicSig ℓ Pt))}
    {u : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ u) :
    compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
      compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

private theorem compilePhase_compHandlePC_tD_eq_w (S : Setup) {ℓ w : ℕ} (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD₁ tD₂ tS dst : ℕ)
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (E : ExtCode O) (EC : ExtCodeC O I) {Γ : List (Ty (atomicSig ℓ Pt))}
    {u : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ u) :
    compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
      compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

private theorem prefixWords_budgets_only_at_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt)
    (B_orig cXF : ℕ) (hB_orig_22k : B_orig ≤ 22000) (hcXF_2k : cXF ≤ 2000)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n))
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (MO : ℕ)
    (hMO : MO = max ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePre.cost
      ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePost.cost)
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (rc : RedCode2)
    (hrc : rc = guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs
      (B_orig * MO + 486 * (sessionIOBound ℓ qep n + 1))
      (B_orig * MO + 486 * (sessionIOBound ℓ qep n + 1))
      (cXF * min (bhE2ECostBudgetByKindN S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ)
        (bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
          (Finset.sup (Finset.range qStart) qs) qep ℓ)))
    (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : a₁ = phaseFuel 35 rc.pre Rp'.handlePre)
    (ha₂ : a₂ = phaseFuel 35 rc.post Rp'.handlePost)
    (hb₁ : b₁ = rc.pre.tPre + (35 * (122 * 1690) +
      (98 * sessionIOBound ℓ qep n + 10 * w + 1600000)) + rc.pre.tSuf + 1)
    (hb₂ : b₂ = rc.post.tPre + (35 * (122 * 1690) +
      (98 * sessionIOBound ℓ qep n + 10 * w + 1600000)) + rc.post.tSuf + 1) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let xPO := B_orig * MO + 486 * (nIO + 1)
    let xF := cXF * min c_K c
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let T_unif_tight := 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let T_split_tight := 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64
    let qInit := Rp'.init.cost
    let qCD := Rp'.chDone.cost
    let qRes := Rp'.resume.cost
    let qFin := Rp'.finish.cost
    let qPreK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
    let qPostK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
    (35 * 245 + 2 * B_orig + cXF ≤ 65536 ∧
      Rp'.totalCost qTot ≤ 123 * c ∧
      qTot * MO ≤ c ∧
      counts 0 * MO + counts 1 * 1689 ≤ 2 * c_K ∧
      rc.pre.xMax = xPO ∧
      rc.post.xMax = xPO) ∧
    R.tPre ≤ T_unif_tight ∧
    R.tPost ≤ T_unif_tight ∧
    RAMTwoStageTotalTime R qTot T_unif_tight ∧
    RAMKindBudget2 R w nIO 2 counts T_split_tight ∧
    (2 * T_unif_tight +
      16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
        qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      3 * modelRAMTime S ℓ qep b qStart qs nIO + 2 ^ 17 * c) ∧
    (2 * T_split_tight +
      16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
        counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO + 2 ^ 17 * c_K) ∧
    (2 * min T_unif_tight T_split_tight +
      16 * min
        (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
          qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
        (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
          counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
      600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min) := by
  intro nIO qDR qInst qTot counts c c_K c_min xPO xF R T_unif_tight T_split_tight W_R_exec
    qInit qCD qRes qFin qPreK qPostK
  have hw0 : 0 < w := hwPos hWin
  have hw192 : w ≤ 192 := hWin.2
  have hn268 : 268435456 ≤ nIO := two_pow_28_val_le_sessionIOBound_w ℓ qep n
  obtain ⟨hovEnd, hovPre, hovPost, hovMax⟩ := guardedRC2Of_phaseOverhead_bounds_w S ℓ MP_args qep
    w n hWin Rp' twoOps qcs xPO xPO xF nIO rfl rc hrc
  have hCostL_U : Rp'.totalCost qTot ≤ 123 * c := by
    rw [hRpEq]
    exact haltedPurePrefixRed2Guarded_totalCost_le S ℓ MP_args qep w hw0 b qStart qs hk
  have hCostO_U :=
    redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
      MP_args.sp.decT MP_args.sp.encT b qStart qs k
  dsimp only at hCostO_U
  have hqMO : qTot * MO ≤ c := by
    rw [hMO]
    exact (Nat.le_add_right _ _).trans ((red2_totalCost_bounds_w _ qTot).1.trans hCostO_U)
  obtain ⟨hBK_u, hBK_s, hB_65k⟩ := budget_tight_of_22k hB_orig_22k hcXF_2k
  have hover_u := hover_unif_scalar_w hovEnd hovMax
    (Nat.mul_le_mul_left cXF (Nat.min_le_right _ _)) rfl hqMO
  have hTotTime : RAMTwoStageTotalTime R qTot T_unif_tight :=
    withKindFuels2_totalTime_tight_w w E EC Rp' rc [a₁, b₁] [a₂, b₂]
      hCostL_U hover_u hBK_u rfl
  have hq1 : 1 ≤ qTot := qStart_pos_qTot_w b qStart qDR hk
  obtain ⟨hPreLe, hPostLe⟩ := handlerFuels_le_of_totalTime hTotTime hq1
  obtain ⟨htPreP, htSufP, hxMaxP, htPreO, htSufO, hxMaxO⟩ :=
    guardedRC2Of_tPre_tSuf_xMax_w S ℓ MP_args qep w n hWin Rp' twoOps qcs xPO xPO xF nIO rfl rc hrc
  have hb_ro : max b₁ b₂ ≤ 35 * (122 * 1690) + B_orig * 1689 + 267 * (nIO + 1) :=
    hb_ro_scalar_w hw192 hn268 htPreP htSufP htPreO htSufO hb₁ hb₂
  have ha_on : max a₁ a₂ ≤ 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
      B_orig * MO + 651 * (nIO + 1) :=
    ha_on_scalar_w (ha₁.trans (phaseFuel35_eq_add_overhead_w rc.pre Rp'.handlePre))
      (ha₂.trans (phaseFuel35_eq_add_overhead_w rc.post Rp'.handlePost)) hovPre hovPost rfl
  have hXF_k : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin ≤ cXF * c_K + (nIO + 1) :=
    hXF_k_scalar_w hovEnd (Nat.mul_le_mul_left cXF (Nat.min_le_left _ _))
  have hXF_sc : nIO + 1 ≤ 1 * ((qTot + 1) * (nIO + 1)) + 0 := hXF_sc_scalar_w qTot nIO
  have hCostO_full := redsHalted_prefixRed_unlifted_costs_le (Pt := Pt) S ℓ MP_args.P
    MP_args.sp.C MP_args.sp.K qep MP_args.sp.decT MP_args.sp.encT b qStart qs hk
  have hCostO_K : counts 0 * MO + counts 1 * 1689 ≤ 2 * c_K := by
    rw [hMO]; exact (Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hCostO_full
  have hCostK_L : (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + counts 1 * (122 * 1690) ≤
      245 * c_K :=
    haltedPurePrefixRed2Guarded_perKind_cost_le_for_w S ℓ MP_args qep w hw0 b qStart qs hk
      Rp' hRpEq
  obtain ⟨hcnt0_q, hcnt1_q⟩ := cnt_le_qTot_w b qStart qDR
  have hKB2 : RAMKindBudget2 R w nIO 2 counts T_split_tight :=
    ramKindBudget2_tight_of_costs S ℓ MP_args B_orig cXF qep w n hWin b qStart qs Rp'
      MO hCostK_L hCostO_K E EC rc a₁ b₁ a₂ b₂ hBK_s hXF_k ha_on hb_ro hXF_sc le_rfl le_rfl
      (by decide) (by decide) rfl
  have hqPre0 : qPreK 0 ≤ Rp'.handlePre.cost := le_rfl
  have hqPost0 : qPostK 0 ≤ Rp'.handlePost.cost := le_rfl
  have hqPre1 : qPreK 1 ≤ min Rp'.handlePre.cost (122 * 1690) := le_rfl
  have hqPost1 : qPostK 1 ≤ min Rp'.handlePost.cost (122 * 1690) := le_rfl
  obtain ⟨hQu_le, hQs_le, h3Unif, h3Split⟩ :=
    hQu_hQs_h3_scalar_w
      (T_u := T_unif_tight) (T_s := T_split_tight)
      (M_u := modelRAMTime S ℓ qep b qStart qs nIO)
      (M_s := modelRAMTimeByKind S ℓ qep b qStart qs nIO)
      rfl rfl rfl rfl hCostL_U (red2_totalCost_bounds_w Rp' qTot).2
      (Nat.mul_le_mul_left qTot
        ((max_le hqPre0 (hqPre1.trans (Nat.min_le_left _ _))).trans (Nat.le_max_left _ _)))
      (Nat.mul_le_mul_left qTot
        ((max_le hqPost0 (hqPost1.trans (Nat.min_le_left _ _))).trans (Nat.le_max_right _ _)))
      hCostK_L
      (Nat.mul_le_mul_left (counts 0)
        (max_le (hqPre0.trans (Nat.le_max_left _ _)) (hqPost0.trans (Nat.le_max_right _ _))))
      (Nat.mul_le_mul_left (counts 1)
        (max_le (hqPre1.trans (Nat.min_le_right _ _)) (hqPost1.trans (Nat.min_le_right _ _))))
  have hSlack4 := slack_words_ineq_scalar hB_orig_22k hcXF_2k hw192 hn268 hcnt0_q hcnt1_q hqMO
    ((Nat.le_add_right _ _).trans hCostO_K) rfl rfl rfl rfl rfl hQu_le hQs_le rfl
  exact ⟨⟨hB_65k, hCostL_U, hqMO, hCostO_K, hxMaxP, hxMaxO⟩,
    hPreLe, hPostLe, hTotTime, hKB2, h3Unif, h3Split, hSlack4⟩

private theorem prefixWords_touched6_at_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt)
    (qep w n nAns nIO qTot S_R xPO xF Δ Δ_tch : ℕ)
    (hWin : RAMWordWindow w) (hnIO : nIO = sessionIOBound ℓ qep n) (hnAns_le : nAns ≤ nIO)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (htwoOps : twoOps = compTwoOpsInst ℓ Pt w hWin)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hqcs : qcs = prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp')
    (hAct : RedQueriesIn2 e2eActiveTag Rp')
    (E : ExtCode (atomicPureOps ℓ Pt))
    (hE : E = compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc)
    (rc : RedCode2)
    (hrc : rc = guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xPO xPO xF)
    (hLay :
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.init) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.handlePre) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.chDone) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 4 (compReq E EC Rp'.resume) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.handlePost) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.finish))
    (Reach1 Reach2 : ℕ → Rp'.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop)
    (XI : Env [.unit] → ℕ)
    (XS₁ : Env [Rp'.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (XC : Env [Rp'.σ, .bool] → ℕ)
    (XR : Env [Rp'.σ, Rp'.π, .bool] → ℕ)
    (XS₂ : Env [Rp'.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (XF : Env [Rp'.σ, .bool, .bool] → ℕ)
    (hXB : CompXB qcs.A E EC Rp'.init XI ∧ CompXB qcs.A E EC Rp'.handlePre XS₁ ∧
      CompXB qcs.A E EC Rp'.chDone XC ∧ CompXB qcs.A E EC Rp'.resume XR ∧
      CompXB qcs.A E EC Rp'.handlePost XS₂ ∧ CompXB qcs.A E EC Rp'.finish XF)
    (hfFits :
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.init (.cons () .nil) ∧
      (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) ∧
      (∀ m s bOut, m ≤ qTot → Reach1 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.chDone (.cons s (.cons bOut .nil))) ∧
      (∀ t pv s (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.resume
          (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) ∧
      (∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.finish
          (.cons s (.cons bOut (.cons y .nil)))))
    (hInOK : ∀ {bs : List Bool}, bs.length ≤ nIO → InOK w (compNatHB nIO) bs)
    (hFitsSR : Fits w S_R)
    (hHB_le : compNatHB nIO ≤ S_R)
    (hDeltaLe : Δ ≤ Δ_tch)
    (hDelta_tch_eq : Δ_tch = bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
      xPO + 1000000)
    (hDeltaI_tch : compNatTDI w + (35 * Rp'.init.cost + XI (.cons () .nil)) ≤ Δ_tch)
    (hDeltaC : compNatTDC w + (35 * Rp'.chDone.cost + 250000) ≤ Δ)
    (hDeltaR : compNatTDR w + (35 * Rp'.resume.cost + 0) ≤ Δ)
    (hXC_le : ∀ s bOut, XC (.cons s (.cons bOut .nil)) ≤ 250000)
    (hXR_0 : ∀ s pv y, XR (.cons s (.cons pv (.cons y .nil))) ≤ 0)
    (hFinX_rp : ∀ m s bOut y, m ≤ qTot → Reach2 m s →
      XF (.cons s (.cons bOut (.cons y .nil))) ≤ xF)
    (hXS1_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      XS₁ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ xPO)
    (hXS2_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      XS₂ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ xPO)
    (hB_bounds :
      let HB := compNatHB nIO
      Hmax HB Δ_tch (2 * qTot + 1) + compNatTSI ≤ S_R ∧
      Hmax HB Δ_tch (qTot + qTot + 1) + compNatTSC ≤ S_R ∧
      Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSR ≤ S_R ∧
      Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSP nIO ≤ S_R ∧
      Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSO nIO ≤ S_R ∧
      HB + (qTot + qTot + 2) * Δ + (compNatTDF w + (35 * Rp'.finish.cost + xF)) + compNatTSF ≤ S_R)
    (hPreAnsA : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      ∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) qcs.A
        (wireEval Rp'.handlePre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) ∧
        BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r))
    (hResSerA : ∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) qcs.A
        (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤
        guardedTSR)
    (hPostSerA : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) qcs.A
        (wireEval Rp'.handlePost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤
        guardedTSO nIO)
    (hb_len_fn : ∀ bOut : Bool, ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO)
    (hy_len_fn : ∀ y : Bool, ((prefixWire S ℓ Pt).cIn₂.encode y).length ≤ nIO)
    (hby_len_fn : ∀ bOut y : Bool,
      ((prefixWire S ℓ Pt).cAOut.encode bOut ++ (prefixWire S ℓ Pt).cIn₂.encode y).length ≤ nIO) :
    let hw0 := hwPos hWin
    let ws := prefixWire S ℓ Pt
    let HB := compNatHB nIO
    let FB := compNatFB nIO
    let Inv1 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop :=
      Inv1N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
    let Inv2 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop :=
      Inv2N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
    let InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp'.π.denote → Rp'.σ.denote → Prop :=
      fun t => InvPQT S ℓ w FB HB Δ qTot qTot Pt Rp'.π Rp'.σ t
    let P_wire := prefixLiftWireShortAns ℓ Pt MP_args w hw0 nAns
    (∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
          (compilePhase w E EC rc.init Rp'.init)
          fuel (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ())) →
      ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ m snap s t, m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      (ws.game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.pre Rp'.handlePre) fuel snap (ws.game.encQ t)) →
        ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.cd Rp'.chDone) fuel snap (ws.cAOut.encode bOut)) →
        ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ snap pv s t x₂, PausedT t → (ws.game.encQ t).length ≤ nIO →
      InvP t snap pv s → ReachP t pv s → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.res Rp'.resume) fuel snap (ws.cIn₂.encode x₂)) →
        ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ m snap s t, m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      (ws.game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.post Rp'.handlePost) fuel snap (ws.game.encQ t)) →
        ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ m snap s bOut x₂, m ≤ qTot → Inv2 m snap s → Reach2 m s →
      (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.fin Rp'.finish) fuel snap
            (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂)) →
        ∀ a ∈ c_end.touched, a < S_R) := by
  subst hnIO htwoOps hqcs hE hEC hrc
  intro hw0 ws HB FB Inv1 Inv2 InvP P_wire
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
  let hw4 : 4 ≤ w := hwFour hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
    (prefixSampCode ℓ Pt MP_args w hw0) qcs.qc
  let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xPO xPO xF
  obtain ⟨hXBI, hXBP, hXBC, hXBR, hXBO, hXBF⟩ := hXB
  obtain ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩ := hfFits
  obtain ⟨hB_i, hB_c, hB_r, hB_p, hB_o, hFin_le⟩ := hB_bounds
  have hTwoOKT := extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35
  have hE_okT := compFullEMF_twoOps_extOKOnT_cap_aEnc (B := 35) ℓ Pt hw64 (by decide)
    RAMMacros.none twoOps hTwoOKT
  have hEC_okT := prefixLiftExtCodeC_extOKCHaltOn (nAns := nAns)
    (nIO := sessionIOBound ℓ qep n) MP_args hWin RAMMacros.none E hLaw hPtWidth hnAns_le
  have hw35 : 23 * w + 30 ≤ 128 * 35 := twentyThree_w_add_30_le_w hw192
  have hgI := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBI hOps.1 hAct.init
  have hgP := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBP hOps.2.1
    hAct.handlePre
  have hgC := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBC hOps.2.2.1
    hAct.chDone
  have hgR := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBR hOps.2.2.2.1
    hAct.resume
  have hgO := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBO hOps.2.2.2.2.1
    hAct.handlePost
  have hgF := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBF hOps.2.2.2.2.2
    hAct.finish
  have hTSP_37250 : 37250 ≤ guardedTSP (sessionIOBound ℓ qep n) := tsp_ge_37250_w _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel out c_end hmem
    have hfI_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.init (.cons () .nil) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfI
    have hDS := compInit_dsInit_touched
      (I := prefixLiftIface ℓ Pt MP_args w hw0) (σ := Rp'.σ) hw0 RAMMacros.none FB HB 3
      (compReq E EC Rp'.init) Δ_tch (2 * qTot + 1) 0 (compLen E EC Rp'.init)
      (35 * Rp'.init.cost + XI (.cons () .nil)) (compNatTDI w) compNatTSI S_R
      (compileComp w E EC Rp'.init rc.init.offs rc.init.dst rc.init.pre.length)
      (hgI.1 _ _ _) ws.cIn₁ ws.cAIn rfl rfl ⟨hw0, fits_mono_w hFitsSR hB_i⟩ hLay.1
      hDeltaI_tch le_rfl (by decide) hB_i
    exact hDS.phaseProg_touched_where P_wire hgI le_rfl fuel hfI_a
      (emptySnap_touched_lt (r := numRegs) S_R)
      (packBits_len_add_one_le_sR_w hw0 hHB_le (show (ws.cIn₁.encode ()).length ≤ sessionIOBound ℓ qep n by
        change ([] : List Bool).length ≤ sessionIOBound ℓ qep n; exact Nat.zero_le _)) hmem
  · intro m snap s t hm hI1 hR1 hlen hsnap fuel out c_end hmem
    let pcP_tch := compPreSaveQPC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePre) xPO
      (compLen E EC Rp'.handlePre) (bhQueryTD w (sessionIOBound ℓ qep n))
      (guardedTSP (sessionIOBound ℓ qep n)) 3
    have hrcP_eq : rc.pre = compPreSaveQPC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePre) xPO
        (compLen E EC Rp'.handlePre) (guardedTDS w (sessionIOBound ℓ qep n))
        (guardedTSP (sessionIOBound ℓ qep n)) 3 := rfl
    have hprog_p : compilePhase w E EC rc.pre Rp'.handlePre =
        compilePhase w E EC pcP_tch Rp'.handlePre :=
      (congrArg (fun pc => compilePhase w E EC pc Rp'.handlePre) hrcP_eq).trans
        (compilePhase_compPreSaveQPC_tD_eq_w S Pt hw4 FB (compReq E EC Rp'.handlePre) xPO
          (compLen E EC Rp'.handlePre) (guardedTDS w (sessionIOBound ℓ qep n))
          (bhQueryTD w (sessionIOBound ℓ qep n)) (guardedTSP (sessionIOBound ℓ qep n)) 3
          E EC Rp'.handlePre)
    have hmem' : some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
          (compilePhase w E EC pcP_tch Rp'.handlePre) fuel snap (ws.game.encQ t)) := by
      rwa [← hprog_p]
    have hfP_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePre
        (.cons s (.cons (Cd.qenc t) .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfP_w m t s hlen hm hR1
    have hDS := compPreSaveQ_dsPre_touched hw4 RAMMacros.none qcs.A Rp' ws.cCh rfl FB HB 3
      (compReq E EC Rp'.handlePre) Δ_tch qTot qTot xPO (compLen E EC Rp'.handlePre)
      (35 * Rp'.handlePre.cost + XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
      (bhQueryTD w (sessionIOBound ℓ qep n)) (guardedTSP (sessionIOBound ℓ qep n)) S_R
      (compileComp w E EC Rp'.handlePre pcP_tch.offs pcP_tch.dst pcP_tch.pre.length)
      (hgP.1 _ _ _) hm
      (fun r s' hr => preSum_inl_time_le_guardedTSP_w t r (hPreAnsA m t s hlen hm hR1 r s' hr).1)
      hTSP_37250 ⟨hw0, fits_mono_w hFitsSR hB_p⟩ hLay.2.1 (by decide)
      (delta_handler_le_w le_rfl (le_max_left Rp'.handlePre.cost Rp'.handlePost.cost)
        (hXS1_le m t s hlen hm hR1) hDelta_tch_eq)
      (InvN_mono_Δ hDeltaLe hI1)
      (hInOK hlen) (bhQueryTD_mono_w hlen) hB_p
    exact hDS.phaseProg_touched_where P_wire hgP le_rfl fuel hfP_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hlen) hmem'
  · intro m snap s bOut hm hI1 hR1 hsnap fuel out c_end hmem
    have hfC_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.chDone (.cons s (.cons bOut .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfC m s bOut hm hR1
    have hb_len := hb_len_fn bOut
    have hDeltaC_tch : compNatTDC w +
        (35 * Rp'.chDone.cost + XC (.cons s (.cons bOut .nil))) ≤ Δ_tch :=
      (Nat.add_le_add_left (Nat.add_le_add_left (hXC_le s bOut) _) _).trans
        (hDeltaC.trans hDeltaLe)
    have hDS := compCd_dsCD_touched hw0 RAMMacros.none qcs.A FB HB 3 (compReq E EC Rp'.chDone)
      Δ_tch qTot qTot 250000 (compLen E EC Rp'.chDone)
      (35 * Rp'.chDone.cost + XC (.cons s (.cons bOut .nil))) (compNatTDC w) compNatTSC S_R
      (compileComp w E EC Rp'.chDone rc.cd.offs rc.cd.dst rc.cd.pre.length)
      (hgC.1 _ _ _) Rp'.chDone ws.cAOut ws.cCh rfl rfl hm ⟨hw0, fits_mono_w hFitsSR hB_c⟩
      hLay.2.2.1 hDeltaC_tch le_rfl (by decide)
      (InvN_mono_Δ hDeltaLe hI1) (hInOK hb_len) hB_c
    exact hDS.phaseProg_touched_where P_wire hgC le_rfl fuel hfC_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hb_len) hmem
  · intro snap pv s t x₂ hpause hlen hIP hRP hsnap fuel out c_end hmem
    have hfR_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.resume
        (.cons s (.cons pv (.cons x₂ .nil))) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfR t pv s x₂ hpause hlen hRP
    have hx_len := hy_len_fn x₂
    have hDeltaR_tch : compNatTDR w +
        (35 * Rp'.resume.cost + XR (.cons s (.cons pv (.cons x₂ .nil)))) ≤ Δ_tch :=
      (Nat.add_le_add_left (Nat.add_le_add_left (hXR_0 s pv x₂) _) _).trans
        (hDeltaR.trans hDeltaLe)
    have hDS := compResPair_dsRes_touched hw0 RAMMacros.none qcs.A FB HB 4
      (compReq E EC Rp'.resume) Δ_tch qTot qTot 0 (compLen E EC Rp'.resume)
      (35 * Rp'.resume.cost + XR (.cons s (.cons pv (.cons x₂ .nil))))
      (compNatTDR w) guardedTSR S_R
      (compileComp w E EC Rp'.resume rc.res.offs rc.res.dst rc.res.pre.length)
      (hgR.1 _ _ _) Rp'.resume ws.cIn₂ rfl
      (hResSerA t pv s x₂ hpause hRP) ⟨hw0, fits_mono_w hFitsSR hB_r⟩ hLay.2.2.2.1 (by decide)
      hDeltaR_tch le_rfl (InvPQT_mono_Δ hDeltaLe hIP)
      (hInOK hx_len) hB_r
    exact hDS.phaseProg_touched_where P_wire hgR le_rfl fuel hfR_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hx_len) hmem
  · intro m snap s t hm hI2 hR2 hlen hsnap fuel out c_end hmem
    let pcO_tch := compHandlePC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePost) xPO
      (compLen E EC Rp'.handlePost) (bhQueryTD w (sessionIOBound ℓ qep n))
      (guardedTSO (sessionIOBound ℓ qep n)) 3
    have hrcO_eq : rc.post = compHandlePC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePost) xPO
        (compLen E EC Rp'.handlePost) (guardedTDS w (sessionIOBound ℓ qep n))
        (guardedTSO (sessionIOBound ℓ qep n)) 3 := rfl
    have hprog_o : compilePhase w E EC rc.post Rp'.handlePost =
        compilePhase w E EC pcO_tch Rp'.handlePost :=
      (congrArg (fun pc => compilePhase w E EC pc Rp'.handlePost) hrcO_eq).trans
        (compilePhase_compHandlePC_tD_eq_w S Pt hw4 FB (compReq E EC Rp'.handlePost) xPO
          (compLen E EC Rp'.handlePost) (guardedTDS w (sessionIOBound ℓ qep n))
          (bhQueryTD w (sessionIOBound ℓ qep n)) (guardedTSO (sessionIOBound ℓ qep n)) 3
          E EC Rp'.handlePost)
    have hmem' : some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
          (compilePhase w E EC pcO_tch Rp'.handlePost) fuel snap (ws.game.encQ t)) := by
      rwa [← hprog_o]
    have hfO_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePost
        (.cons s (.cons (Cd.qenc t) .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfO_w m t s hlen hm hR2
    have hDS := compHandle_dsPost_touched hw4 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.handlePost) Δ_tch qTot qTot xPO (compLen E EC Rp'.handlePost)
      (35 * Rp'.handlePost.cost + XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
      (bhQueryTD w (sessionIOBound ℓ qep n)) (guardedTSO (sessionIOBound ℓ qep n)) S_R
      (compileComp w E EC Rp'.handlePost pcO_tch.offs pcO_tch.dst pcO_tch.pre.length)
      (hgO.1 _ _ _) Rp'.handlePost hm (hPostSerA m t s hlen hm hR2)
      ⟨hw0, fits_mono_w hFitsSR hB_o⟩ hLay.2.2.2.2.1
      (delta_handler_le_w le_rfl (le_max_right Rp'.handlePre.cost Rp'.handlePost.cost)
        (hXS2_le m t s hlen hm hR2) hDelta_tch_eq)
      (InvN_mono_Δ hDeltaLe hI2) (hInOK hlen) (bhQueryTD_mono_w hlen) hB_o
    exact hDS.phaseProg_touched_where P_wire hgO le_rfl fuel hfO_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hlen) hmem'
  · intro m snap s bOut x₂ hm hI2 hR2 hsnap fuel out c_end hmem
    have hB_f := fin_sR_le_of_xF_w (hFinX_rp m s bOut x₂ hm hR2) hFin_le
    have hfF_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.finish
        (.cons s (.cons bOut (.cons x₂ .nil))) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfF m s bOut x₂ hm hR2
    have hby_len := hby_len_fn bOut x₂
    have hDS := compFin2_dsFin_touched_add hw0 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.finish) Δ qTot qTot xF (compLen E EC Rp'.finish)
      (35 * Rp'.finish.cost + XF (.cons s (.cons bOut (.cons x₂ .nil))))
      (compNatTDF w) compNatTSF S_R
      (compileComp w E EC Rp'.finish rc.fin.offs rc.fin.dst rc.fin.pre.length)
      (hgF.1 _ _ _) Rp'.finish ws.cAOut ws.cIn₂ ws.cOut rfl rfl rfl hm
      (fits_mono_w hFitsSR hB_f) hLay.2.2.2.2.2 (by decide) le_rfl (by decide) hI2
      (hInOK hby_len) hB_f
    exact hDS.phaseProg_touched_where P_wire hgF le_rfl fuel hfF_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hby_len) hmem

private theorem prefixWords_chainWithin_of_red2_memOK_w {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nAns nIO qTot : ℕ)
    (counts : Fin 2 → ℕ) (xPO xF : ℕ)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnAns_le : nAns ≤ nIO)
    (hLaw : LawfulBitCodec Pt) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp)
    (hU : RedQueriesIn2 e2eActiveTag Rp)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (extraTbl_ok : ExtraPureMFTblOK ℓ w extraTbl)
    (rc : RedCode2)
    (hrc_x : rc.init.xMax = 0 ∧ rc.cd.xMax = 250000 ∧ rc.res.xMax = 0 ∧ rc.fin.xMax = xF)
    (a₁ b₁ a₂ b₂ : ℕ)
    (S_R qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (fP fO : (BhG S ℓ).Domain → ℕ)
    (XS₁ XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (xb_pre : CompXB (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
      (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) Rp.handlePre XS₁)
    (xb_post : CompXB (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
      (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) Rp.handlePost XS₂)
    (hXS1_ro : ∀ (s : Rp.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length ≤ nIO →
      XS₁ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * nIO + 10 * w + 1600000)
    (hXS2_ro : ∀ (s : Rp.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length ≤ nIO →
      XS₂ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * nIO + 10 * w + 1600000)
    (hXS1_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      XS₁ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ xPO)
    (hXS2_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      XS₂ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ xPO)
    (hb_len_fn : ∀ bOut : Bool, ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO)
    (hy_len_fn : ∀ y : Bool, ((prefixWire S ℓ Pt).cIn₂.encode y).length ≤ nIO)
    (hSim : PrefixRed2SimHyp S ℓ MP w nIO qTot hw0 Rp extraTbl
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
      rc a₁ b₁ a₂ b₂ PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂)
    (hHalt : PrefixRed2HaltHyp S ℓ MP w nAns nIO qTot hw0 Rp extraTbl
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)
      rc a₁ b₁ a₂ b₂ S_R qInit qCD qRes qFin qPreK qPostK PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP) :
    let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64
    let W_chal := MPrimG ℓ Pt + SessG ℓ
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    let ws := prefixWire S ℓ Pt
    let wPreK : Fin 2 → ℕ := fun ki =>
      if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
    PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) W_R_exec R ∧
    (RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit 0 ansChal
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) ∧
      (∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        (BitCodec.encode gq).length ≤ nIO →
        RAMPhaseMPrimWordsAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq)
          (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq)) ∧
      (∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
        RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD 3906 ansChal snap (ws.cAOut.encode bOut)) ∧
      (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
        PausedT₀ t → (BitCodec.encode t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
        RAMPhaseMPrimWordsAt W_chal w R.resumeP R.tRes 0 ansChal snap (ws.cIn₂.encode x₂)) ∧
      (∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        (BitCodec.encode gq).length ≤ nIO →
        RAMPhaseMPrimWordsAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq)
          (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq)) ∧
      (∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin (xF / 64) ansChal
          snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))) := by
  intro qc E EC R W_R_exec W_chal ansChal ws wPreK
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let sc := prefixSampCode ℓ Pt MP w hw0
  obtain ⟨⟨XI, hXBI, hXI_0⟩, ⟨XC, hXBC, hXC_le⟩, ⟨XR, hXBR, hXR_0⟩, ⟨XF, hXBF, hFinX_rp⟩,
    hRoom, ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩, hfPO_1, hfPO_2,
    hDS_init, hDS_pre, hDS_cd, hDS_res, hDS_post, hDS_fin⟩ := hSim
  have ⟨hHInit, hHPre, hHCD, hHRes, hHPost, hHFin⟩ := hHalt
  obtain ⟨hrcI_x, hrcC_x, hrcR_x, hrcF_x⟩ := hrc_x
  have hE_okOn : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
      extraTbl_ok.1 extraTbl_ok.2
  have hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 sc :=
    atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := prefixLiftIface ℓ Pt MP w hw0)
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) _ hw64 rfl
  have hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt) P_wire w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO) :=
    prefixLiftQueryCode_cleanOn P_wire hLaw hPtEq hw4
      (fun g x y _ hSh => prefixLiftShortAns_of_wireShortAns MP hw0 hnAns_le g x y hSh)
  have hqc_canon_true :=
    prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps ℓ Pt) (capM := 9 * ℓ + 2 ^ 23)
      (capS := nIO) (B := 35) P_wire (fun _ _ => True)
      (prefixLiftExactBuf MP hw0 (fun _ _ => True))
      hLaw hPtEq hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩)
      (fun o => qfree_rrGuardBlk w nIO o)
  have hKind01 := @bhQueryKind_eq_zero_or_roQuery S ℓ
  let A₀ := prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO
  let mkW := fun {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u)
      (ρ : Env Γ) {X : Env Γ → ℕ} {tB xCap tRun : ℕ}
      (hXB : CompXB A₀ E EC c X) (hXCap : X ρ ≤ xCap)
      (hOp : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) c)
      (hAct : QueriesIn e2eActiveTag c) (hRm : compReq E EC c ≤ pc.room)
      (hTime : 35 * compCostAtL c ρ + X ρ ≤ tB)
      (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ tRun)
      (snap : RAMSnapshot numRegs) (inBits : List Bool)
      {β : Type} {f : u.denote → β} {Post : List Bool × RAMSnapshot numRegs → β → Prop}
      (hDS : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀
        pc (compilePhase w E EC pc c) (compLen E EC c) tB snap inBits c ρ f Post)
      (hFit : compFitsW w (@sEnc (atomicSig ℓ Pt) _) A₀ c ρ) =>
    prefixPhase_mprimWordsAt hLaw MP hw0 hw4 hw64 hw192 hnAns_le E hE_okOn hsc_ok hqc_clean
      hqc_canon_true pc c ρ (xCap := xCap) hXB hXCap hOp hAct hRm hTime hFuel snap inBits
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hDS) (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFit)
  have hWInit : RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit 0 ansChal
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) :=
    mkW rc.init Rp.init (.cons () .nil) (xCap := 0) hXBI (hrcI_x ▸ hXI_0) hOps.1 hU.init hRoom.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.init _)) hXI_0)
      le_rfl (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (desSerOKG_of_desSerOK hDS_init) hfI
  have hWCD : ∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
      RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD 3906 ansChal snap (ws.cAOut.encode bOut) :=
    fun m snap s bOut hm hI1 hR1 =>
      mkW rc.cd Rp.chDone (.cons s (.cons bOut .nil)) (xCap := 250000) hXBC
        (hrcC_x ▸ hXC_le m snap s bOut hm hI1 hR1) hOps.2.2.1 hU.chDone hRoom.2.2.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.chDone _))
          (hXC_le m snap s bOut hm hI1 hR1))
        le_rfl snap (ws.cAOut.encode bOut) (hDS_cd m snap s bOut hm hI1 hR1) (hfC m snap s bOut hm hI1 hR1)
  have hWPre : ∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv1 (m + 1) snap s →
      Reach1 (m + 1) s → (BitCodec.encode gq).length ≤ nIO →
      RAMPhaseMPrimWordsAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq)
        (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq) := by
    intro m snap s gq hm_lt hI1 hR1 hLen
    obtain ⟨hfle, hdsP⟩ := hDS_pre m gq snap s hLen hm_lt hI1 hR1
    rcases hKind01 gq with hk0 | ⟨sec, rfl⟩
    · have hw0_eq : wPreK (bhQueryKind gq) = xPO / 64 := by dsimp only [wPreK]; rw [hk0]; rfl
      rw [hw0_eq]
      exact mkW rc.pre Rp.handlePre (.cons s (.cons (Cd.qenc gq) .nil)) (xCap := xPO) xb_pre
        (hXS1_le m gq s hLen hm_lt hR1) hOps.2.1 hU.handlePre hRoom.2.1 le_rfl (hfle.trans (hfPO_1 gq hLen))
        snap (ws.game.encQ gq) hdsP (hfP_w m gq snap s hLen hm_lt hI1 hR1)
    · exact mkW rc.pre Rp.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))
        (xCap := 98 * nIO + 10 * w + 1600000) xb_pre (hXS1_ro s sec hLen) hOps.2.1 hU.handlePre
        hRoom.2.1 le_rfl (hfle.trans (hfPO_1 _ hLen)) snap (ws.game.encQ _) hdsP
        (hfP_w m _ snap s hLen hm_lt hI1 hR1)
  have hWRes : ∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
      PausedT₀ t → (BitCodec.encode t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
      RAMPhaseMPrimWordsAt W_chal w R.resumeP R.tRes 0 ansChal snap (ws.cIn₂.encode x₂) :=
    fun snap pv s t x₂ hPau hLen hIP hRP =>
      mkW rc.res Rp.resume (.cons s (.cons pv (.cons x₂ .nil))) (xCap := 0) hXBR
        (hrcR_x ▸ hXR_0 t snap pv s x₂ hPau hLen hIP hRP) hOps.2.2.2.1 hU.resume hRoom.2.2.2.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.resume _))
          (hXR_0 t snap pv s x₂ hPau hLen hIP hRP))
        le_rfl snap (ws.cIn₂.encode x₂) (hDS_res snap pv s t x₂ hPau hLen hIP hRP)
        (hfR t snap pv s x₂ hPau hLen hIP hRP)
  have hWPost : ∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv2 (m + 1) snap s →
      Reach2 (m + 1) s → (BitCodec.encode gq).length ≤ nIO →
      RAMPhaseMPrimWordsAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq)
        (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq) := by
    intro m snap s gq hm_lt hI2 hR2 hLen
    obtain ⟨hfle, hdsO⟩ := hDS_post m gq snap s hLen hm_lt hI2 hR2
    rcases hKind01 gq with hk0 | ⟨sec, rfl⟩
    · have hw0_eq : wPreK (bhQueryKind gq) = xPO / 64 := by dsimp only [wPreK]; rw [hk0]; rfl
      rw [hw0_eq]
      exact mkW rc.post Rp.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) (xCap := xPO) xb_post
        (hXS2_le m gq s hLen hm_lt hR2) hOps.2.2.2.2.1 hU.handlePost hRoom.2.2.2.2.1 le_rfl
        (hfle.trans (hfPO_2 gq hLen)) snap (ws.game.encQ gq) hdsO (hfO_w m gq snap s hLen hm_lt hI2 hR2)
    · exact mkW rc.post Rp.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))
        (xCap := 98 * nIO + 10 * w + 1600000) xb_post (hXS2_ro s sec hLen) hOps.2.2.2.2.1 hU.handlePost
        hRoom.2.2.2.2.1 le_rfl (hfle.trans (hfPO_2 _ hLen)) snap (ws.game.encQ _) hdsO
        (hfO_w m _ snap s hLen hm_lt hI2 hR2)
  have hWFin : ∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin (xF / 64) ansChal
        snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) :=
    fun m snap s bOut x₂ hm_le hI2 hR2 =>
      mkW rc.fin Rp.finish (.cons s (.cons bOut (.cons x₂ .nil))) (xCap := xF) hXBF
        (hrcF_x ▸ hFinX_rp m snap s bOut x₂ hm_le hI2 hR2) hOps.2.2.2.2.2 hU.finish hRoom.2.2.2.2.2
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.finish _))
          (hFinX_rp m snap s bOut x₂ hm_le hI2 hR2))
        le_rfl snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) (hDS_fin m snap s bOut x₂ hm_le hI2 hR2)
        (hfF m snap s bOut x₂ hm_le hI2 hR2)
  refine ⟨?_, hWInit, hWPre, hWCD, hWRes, hWPost, hWFin⟩
  refine PrefixChainWithin.of_perPhase
    (Inv1 := fun m _ _ snap =>
      m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv1 m snap s ∧ Reach1 m s)
    (InvDone := fun _ snap =>
      (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 qTot snap s ∧ Reach2 qTot s)
    (InvPaused := fun _ _ snap =>
      (∀ a ∈ snap.touched, a < S_R) ∧
        ∃ t pv s, PausedT₀ t ∧ (BitCodec.encode t).length ≤ nIO ∧ InvP t snap pv s ∧ ReachP t pv s)
    (Inv2 := fun _ m _ _ snap =>
      m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 m snap s ∧ Reach2 m s)
    0 3906 0 (xF / 64) wPreK wPreK
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr ?_)
  · dsimp only
    refine ⟨hWInit, fun pr hpr => ?_⟩
    have hp := post_of_stepAt_evalRAMPhase
      (hHInit () (show (ws.cIn₁.encode ()).length ≤ nIO from Nat.zero_le _)).1 hpr
    exact ⟨le_rfl, hp.1, hp.2.2⟩
  · rintro m _ _ snap ⟨hm, hmem, s, hI1, hR1⟩
    dsimp only; intro bOut
    refine ⟨hWCD m snap s bOut hm hI1 hR1, fun pr hpr => ?_⟩
    have hp := post_of_stepAt_evalRAMPhase
      (hHCD m snap s bOut hm hI1 hR1 (hb_len_fn bOut) hmem).1 hpr
    exact ⟨hp.1, hp.2.2⟩
  · rintro bOut snap ⟨_, s, hI2, hR2⟩
    dsimp only; intro x₂
    exact hWFin qTot snap s bOut x₂ le_rfl hI2 hR2
  · rintro m _ _ snap ⟨hm_le, hmem, s, hI1, hR1⟩
    dsimp only; intro gq hLen _
    have hm_lt : m < qTot := pred_lt_of_le_w hm_le
    let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
    have hki_eq : ki = bhQueryKind gq := by
      dsimp only [ki]; rcases hKind01 gq with hk0 | ⟨_, rfl⟩
      · rw [hk0]; rfl
      · rfl
    have hki_game : ws.game.kind gq = ki.val := by rw [hki_eq]; rfl
    refine ⟨by
      rw [show (if bhQueryKind gq = 1 then (1 : Fin 2) else 0) = bhQueryKind gq from hki_eq]
      exact hWPre m snap s gq hm_lt hI1 hR1 hLen, fun pr hpr => ?_⟩
    obtain ⟨hm', hp⟩ := post_of_stepAt_evalRAMPhase
      (hHPre m snap s gq ki hm_lt hI1 hR1 hki_game hLen hmem).1 hpr
    rcases hpr1 : pr.1 with _ | ⟨_ | _, tl⟩
    · trivial
    · rw [hpr1] at hp; exact ⟨le_of_succ_le_w hm_le, hm', hp.2.2⟩
    · rw [hpr1] at hp; obtain ⟨hPau, _, pv, s', hIP, hRP⟩ := hp
      exact ⟨hm', gq, pv, s', hPau, hLen, hIP, hRP⟩
  · rintro _ _ snap ⟨hmem, t, pv, s, hPau, hLen, hIP, hRP⟩
    dsimp only; intro x₂
    refine ⟨hWRes snap pv s t x₂ hPau hLen hIP hRP, fun p₁ hp₁ hNe => ?_⟩
    obtain ⟨hm₁, hp₁_or⟩ := post_of_stepAt_evalRAMPhase
      (hHRes snap pv s t x₂ hPau hLen hIP hRP (hy_len_fn x₂) hmem).1 hp₁
    rcases hp₁_or with hnil | ⟨_, _, s₁, hI₁, hR₁⟩
    · exact absurd hnil hNe
    · exact ⟨le_rfl, hm₁, s₁, hI₁, hR₁⟩
  · rintro _ m _ _ snap ⟨hm_le, hmem, s, hI2, hR2⟩
    dsimp only; intro gq hLen _
    have hm_lt : m < qTot := pred_lt_of_le_w hm_le
    let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
    have hki_eq : ki = bhQueryKind gq := by
      dsimp only [ki]; rcases hKind01 gq with hk0 | ⟨_, rfl⟩
      · rw [hk0]; rfl
      · rfl
    have hki_game : ws.game.kind gq = ki.val := by rw [hki_eq]; rfl
    refine ⟨by
      rw [show (if bhQueryKind gq = 1 then (1 : Fin 2) else 0) = bhQueryKind gq from hki_eq]
      exact hWPost m snap s gq hm_lt hI2 hR2 hLen, fun pr hpr hNe => ?_⟩
    obtain ⟨hm', hp⟩ := post_of_stepAt_evalRAMPhase
      (hHPost m snap s gq ki hm_lt hI2 hR2 hki_game hLen hmem).1 hpr
    rcases hp with hnil | ⟨_, _, s', hI2', hR2'⟩
    · exact absurd hnil hNe
    · exact ⟨le_of_succ_le_w hm_le, hm', s', hI2', hR2'⟩
  · rintro x₂ m _ _ snap ⟨hm_le, _, s, hI2, hR2⟩
    dsimp only; intro bOut
    exact hWFin m snap s bOut x₂ hm_le hI2 hR2
  · exact wExec_sum_le_w (counts 0) (counts 1) (xPO / 64) ((98 * nIO + 10 * w + 1600000) / 64) xF

/-- Stage-2 post-loop `MPrimGA` query-count chain certificate along `ansChal` (exact count twin of
`PrefixStage2PostWordsWithin`). -/
@[expose] def PrefixStage2PostCountWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns : ℕ) (x₂ : Bool) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, Q_rem, snap =>
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ b_out : Bool,
        ∃ qF : ℕ,
          qF ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qF ansChal
            snap (BitCodec.encode b_out ++ BitCodec.encode x₂)
  | fuel + 1, c0, c1, Q_rem, snap =>
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      (∀ b_out : Bool,
        ∃ qF : ℕ,
          qF ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qF ansChal
            snap (BitCodec.encode b_out ++ BitCodec.encode x₂)) ∧
      (∀ gq : (BhG S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tO := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
        ∃ qO : ℕ,
          qO ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.handlePostP tO qO ansChal snap (BitCodec.encode gq) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tO snap
                (BitCodec.encode gq)),
            p.1 ≠ [] →
              PrefixStage2PostCountWithin (Pt := Pt) S ℓ w nIO nAns x₂ R fuel c0' c1'
                (Q_rem - qO) p.2)

/-- Stage-2 paused `R.resumeP` + `PrefixStage2PostCountWithin` certificate. -/
@[expose] def PrefixStage2PausedCountWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₂ c0 c1 Q_rem : ℕ)
    (R : TwoStageRAMTransducer) (snap : RAMSnapshot R.r) : Prop :=
  let W_chal := MPrimG ℓ Pt + SessG ℓ
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
  ∀ x₂ : Bool,
    ∃ qRes : ℕ,
      qRes ≤ Q_rem ∧
      RAMPhaseMPrimCountAt W_chal w R.resumeP R.tRes qRes ansChal snap (BitCodec.encode x₂) ∧
      ∀ p₁ ∈ supportAnsAt (spec := W_chal) ansChal
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP R.tRes snap
            (BitCodec.encode x₂)),
        p₁.1 ≠ [] →
          PrefixStage2PostCountWithin (Pt := Pt) S ℓ w nIO nAns x₂ R qFuel₂ c0 c1
            (Q_rem - qRes) p₁.2

/-- Coupled Stage-1 + Stage-2 `MPrimGA` query-count loop certificate along `ansChal`. -/
@[expose] def PrefixStage1LoopCountWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₂ : ℕ) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, Q_rem, snap =>
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ b_out : Bool,
        ∃ qCD : ℕ,
          qCD ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.chDoneP R.tCD qCD ansChal snap (BitCodec.encode b_out) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap
                (BitCodec.encode b_out)),
            ∀ x₂ : Bool,
              ∃ qF : ℕ,
                qF ≤ Q_rem - qCD ∧
                RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qF ansChal
                  p.2 (BitCodec.encode b_out ++ BitCodec.encode x₂)
  | fuel + 1, c0, c1, Q_rem, snap =>
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      (∀ b_out : Bool,
        ∃ qCD : ℕ,
          qCD ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.chDoneP R.tCD qCD ansChal snap (BitCodec.encode b_out) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap
                (BitCodec.encode b_out)),
            ∀ x₂ : Bool,
              ∃ qF : ℕ,
                qF ≤ Q_rem - qCD ∧
                RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qF ansChal
                  p.2 (BitCodec.encode b_out ++ BitCodec.encode x₂)) ∧
      (∀ gq : (BhG S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
        ∃ qPre : ℕ,
          qPre ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.handlePreP tPre qPre ansChal
            snap (BitCodec.encode gq) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
                (BitCodec.encode gq)),
            match p.1 with
            | true :: _ =>
                PrefixStage2PausedCountWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ c0' c1'
                  (Q_rem - qPre) R p.2
            | false :: _ =>
                PrefixStage1LoopCountWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ R fuel c0' c1'
                  (Q_rem - qPre) p.2
            | [] => True)

/-- **Full 2-stage cumulative `MPrimGA` query-count chain certificate (`PrefixCountChainWithin`):**
bounds total Stage-1 + Stage-2 `MPrimGA` query count by `Q_R` along `ansChal` (exact count twin
of `PrefixChainWithin`). -/
@[expose] def PrefixCountChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₁ qFuel₂ cnt0 cnt1 Q_R : ℕ)
    (R : TwoStageRAMTransducer) : Prop :=
  let W_chal := MPrimG ℓ Pt + SessG ℓ
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
  ∃ qI : ℕ,
    qI ≤ Q_R ∧
    RAMPhaseMPrimCountAt W_chal w R.initP R.tInit qI ansChal
      (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
    ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (BitCodec.encode ())),
      PrefixStage1LoopCountWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ R qFuel₁ cnt0 cnt1
        (Q_R - qI) p.2

private theorem PrefixCountChainWithin.of_perPhase {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot cnt0 cnt1 Q_R : ℕ}
    {R : TwoStageRAMTransducer}
    (Inv1 : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : Bool → RAMSnapshot R.r → Prop)
    (InvPaused : ℕ → ℕ → RAMSnapshot R.r → Prop)
    (Inv2 : Bool → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (qInit qCD qRes qFin : ℕ)
    (qPreK qPostK : Fin 2 → ℕ)
    (hInit :
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      RAMPhaseMPrimCountAt W_chal w R.initP R.tInit qInit ansChal
        (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
      ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (BitCodec.encode ())),
        Inv1 qTot cnt0 cnt1 p.2)
    (hCD : ∀ {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv1 m c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ b_out : Bool,
        RAMPhaseMPrimCountAt W_chal w R.chDoneP R.tCD qCD ansChal snap (BitCodec.encode b_out) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap
              (BitCodec.encode b_out)),
          InvDone b_out p.2)
    (hFinDone : ∀ {b_out : Bool} {snap : RAMSnapshot R.r}, InvDone b_out snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ x₂ : Bool,
        RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qFin ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂))
    (hPre : ∀ {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv1 (m + 1) c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ gq : (BhG S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
        RAMPhaseMPrimCountAt W_chal w R.handlePreP tPre (qPreK ki) ansChal
          snap (BitCodec.encode gq) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
              (BitCodec.encode gq)),
          match p.1 with
          | true :: _ => InvPaused c0' c1' p.2
          | false :: _ => Inv1 m c0' c1' p.2
          | [] => True)
    (hRes : ∀ {c0 c1 : ℕ} {snap : RAMSnapshot R.r}, InvPaused c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ x₂ : Bool,
        RAMPhaseMPrimCountAt W_chal w R.resumeP R.tRes qRes ansChal snap (BitCodec.encode x₂) ∧
        ∀ p₁ ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP R.tRes snap
              (BitCodec.encode x₂)),
          p₁.1 ≠ [] → Inv2 x₂ qTot c0 c1 p₁.2)
    (hPost : ∀ {x₂ : Bool} {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv2 x₂ (m + 1) c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ gq : (BhG S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tO := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
        RAMPhaseMPrimCountAt W_chal w R.handlePostP tO (qPostK ki) ansChal
          snap (BitCodec.encode gq) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tO snap
              (BitCodec.encode gq)),
          p.1 ≠ [] → Inv2 x₂ m c0' c1' p.2)
    (hFinPost : ∀ {x₂ : Bool} {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv2 x₂ m c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ b_out : Bool,
        RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qFin ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂))
    (hQ :
      qInit + qTot * max (qPreK 0) (qPreK 1) + max qCD (qRes + qTot * max (qPostK 0) (qPostK 1)) +
          qFin ≤ Q_R ∨
      qInit + cnt0 * max (qPreK 0) (qPostK 0) + cnt1 * max (qPreK 1) (qPostK 1) +
          max qCD qRes + qFin ≤ Q_R) :
    PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot cnt0 cnt1 Q_R R := by
  have hStage2 : ∀ (x₂ : Bool) (m c0 c1 Q_rem : ℕ) (snap : RAMSnapshot R.r),
      Inv2 x₂ m c0 c1 snap →
      (m * max (qPostK 0) (qPostK 1) + qFin ≤ Q_rem ∨
        c0 * qPostK 0 + c1 * qPostK 1 + qFin ≤ Q_rem) →
      PrefixStage2PostCountWithin (Pt := Pt) S ℓ w nIO nAns x₂ R m c0 c1 Q_rem snap := by
    intro x₂ m
    induction m with
    | zero =>
        intro c0 c1 Q_rem snap hI2 hq2 b_out
        exact ⟨qFin, by omega, hFinPost hI2 b_out⟩
    | succ m ih =>
        intro c0 c1 Q_rem snap hI2 hq2
        refine ⟨fun b_out => ⟨qFin, by omega, hFinPost hI2 b_out⟩, fun gq hLen hKindPos => ?_⟩
        obtain ⟨hQO, hNext2⟩ := hPost hI2 gq hLen hKindPos
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        have hQ_step :
            qPostK ki ≤ Q_rem ∧
            (m * max (qPostK 0) (qPostK 1) + qFin ≤ Q_rem - qPostK ki ∨
              (if bhQueryKind gq = 1 then c0 else c0 - 1) * qPostK 0 +
                (if bhQueryKind gq = 1 then c1 - 1 else c1) * qPostK 1 + qFin ≤
                  Q_rem - qPostK ki) := by
          rcases hq2 with hU | hK
          · have hm1 : (m + 1) * max (qPostK 0) (qPostK 1) =
                m * max (qPostK 0) (qPostK 1) + max (qPostK 0) (qPostK 1) := Nat.succ_mul _ _
            by_cases hk1 : bhQueryKind gq = 1 <;>
              simp only [ki, hk1, ↓reduceIte] <;>
              have := Nat.le_max_left (qPostK 0) (qPostK 1) <;>
              have := Nat.le_max_right (qPostK 0) (qPostK 1) <;>
              exact ⟨by omega, Or.inl (by omega)⟩
          · by_cases hk1 : bhQueryKind gq = 1
            · simp only [ki, hk1, ↓reduceIte] at hKindPos ⊢
              have hc1_eq : (c1 - 1 + 1) * qPostK 1 = (c1 - 1) * qPostK 1 + qPostK 1 :=
                Nat.succ_mul _ _
              rw [Nat.sub_add_cancel hKindPos] at hc1_eq
              exact ⟨by omega, Or.inr (by omega)⟩
            · simp only [ki, hk1, ↓reduceIte] at hKindPos ⊢
              have hc0_eq : (c0 - 1 + 1) * qPostK 0 = (c0 - 1) * qPostK 0 + qPostK 0 :=
                Nat.succ_mul _ _
              rw [Nat.sub_add_cancel hKindPos] at hc0_eq
              exact ⟨by omega, Or.inr (by omega)⟩
        exact ⟨qPostK ki, hQ_step.1, hQO,
          fun p hp hNe => ih _ _ _ p.2 (hNext2 p hp hNe) hQ_step.2⟩
  have hStage1 : ∀ (m c0 c1 Q_rem : ℕ) (snap : RAMSnapshot R.r),
      c0 ≤ cnt0 → c1 ≤ cnt1 →
      Inv1 m c0 c1 snap →
      (m * max (qPreK 0) (qPreK 1) + max qCD (qRes + qTot * max (qPostK 0) (qPostK 1)) + qFin ≤ Q_rem ∨
        c0 * max (qPreK 0) (qPostK 0) + c1 * max (qPreK 1) (qPostK 1) + max qCD qRes + qFin ≤ Q_rem) →
      PrefixStage1LoopCountWithin (Pt := Pt) S ℓ w nIO nAns qTot R m c0 c1 Q_rem snap := by
    intro m
    induction m with
    | zero =>
        intro c0 c1 Q_rem snap _ _ hI1 hq1 b_out
        obtain ⟨hQCD, hDone⟩ := hCD hI1 b_out
        have hQCD_le : qCD + qFin ≤ Q_rem := by
          have := Nat.le_max_left qCD (qRes + qTot * max (qPostK 0) (qPostK 1))
          have := Nat.le_max_left qCD qRes
          rcases hq1 with hU | hK <;> omega
        exact ⟨qCD, by omega, hQCD, fun p hp x₂ => ⟨qFin, by omega, hFinDone (hDone p hp) x₂⟩⟩
    | succ m ih =>
        intro c0 c1 Q_rem snap hc0Le hc1Le hI1 hq1
        refine ⟨fun b_out => ?_, fun gq hLen hKindPos => ?_⟩
        · obtain ⟨hQCD, hDone⟩ := hCD hI1 b_out
          have hQCD_le : qCD + qFin ≤ Q_rem := by
            have := Nat.le_max_left qCD (qRes + qTot * max (qPostK 0) (qPostK 1))
            have := Nat.le_max_left qCD qRes
            rcases hq1 with hU | hK <;> omega
          exact ⟨qCD, by omega, hQCD, fun p hp x₂ => ⟨qFin, by omega, hFinDone (hDone p hp) x₂⟩⟩
        · obtain ⟨hQPre, hNext1⟩ := hPre hI1 gq hLen hKindPos
          let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
          let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
          let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
          have hc0'Le : c0' ≤ cnt0 := by dsimp [c0']; split_ifs <;> omega
          have hc1'Le : c1' ≤ cnt1 := by dsimp [c1']; split_ifs <;> omega
          have hQ_step :
              qPreK ki ≤ Q_rem ∧
              (m * max (qPreK 0) (qPreK 1) +
                  max qCD (qRes + qTot * max (qPostK 0) (qPostK 1)) + qFin ≤ Q_rem - qPreK ki ∨
                c0' * max (qPreK 0) (qPostK 0) + c1' * max (qPreK 1) (qPostK 1) +
                  max qCD qRes + qFin ≤ Q_rem - qPreK ki) ∧
              (qRes + qTot * max (qPostK 0) (qPostK 1) + qFin ≤ Q_rem - qPreK ki ∨
                qRes + c0' * qPostK 0 + c1' * qPostK 1 + qFin ≤ Q_rem - qPreK ki) := by
            rcases hq1 with hU | hK
            · have hm1 : (m + 1) * max (qPreK 0) (qPreK 1) =
                  m * max (qPreK 0) (qPreK 1) + max (qPreK 0) (qPreK 1) := Nat.succ_mul _ _
              have hMaxR := Nat.le_max_right qCD (qRes + qTot * max (qPostK 0) (qPostK 1))
              by_cases hk1 : bhQueryKind gq = 1 <;>
                simp only [ki, hk1, ↓reduceIte] <;>
                have := Nat.le_max_left (qPreK 0) (qPreK 1) <;>
                have := Nat.le_max_right (qPreK 0) (qPreK 1) <;>
                exact ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
            · have hMaxR := Nat.le_max_right qCD qRes
              have hc0Post : c0' * qPostK 0 ≤ c0' * max (qPreK 0) (qPostK 0) :=
                Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
              have hc1Post : c1' * qPostK 1 ≤ c1' * max (qPreK 1) (qPostK 1) :=
                Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
              by_cases hk1 : bhQueryKind gq = 1
              · simp only [ki, c0', c1', hk1, ↓reduceIte] at hKindPos hc0Post hc1Post ⊢
                have hc1_eq : (c1 - 1 + 1) * max (qPreK 1) (qPostK 1) =
                    (c1 - 1) * max (qPreK 1) (qPostK 1) + max (qPreK 1) (qPostK 1) :=
                  Nat.succ_mul _ _
                rw [Nat.sub_add_cancel hKindPos] at hc1_eq
                have := Nat.le_max_left (qPreK 1) (qPostK 1)
                exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
              · simp only [ki, c0', c1', hk1, ↓reduceIte] at hKindPos hc0Post hc1Post ⊢
                have hc0_eq : (c0 - 1 + 1) * max (qPreK 0) (qPostK 0) =
                    (c0 - 1) * max (qPreK 0) (qPostK 0) + max (qPreK 0) (qPostK 0) :=
                  Nat.succ_mul _ _
                rw [Nat.sub_add_cancel hKindPos] at hc0_eq
                have := Nat.le_max_left (qPreK 0) (qPostK 0)
                exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
          refine ⟨qPreK ki, hQ_step.1, hQPre, fun p hp => ?_⟩
          have hpInv := hNext1 p hp
          rcases hp1 : p.1 with _ | ⟨_ | _, _⟩
          · trivial
          · rw [hp1] at hpInv
            exact ih c0' c1' _ p.2 hc0'Le hc1'Le hpInv hQ_step.2.1
          · rw [hp1] at hpInv
            intro x₂
            obtain ⟨hQRes, hNextRes⟩ := hRes hpInv x₂
            have hQ2_sub : qRes ≤ Q_rem - qPreK ki ∧
                (qTot * max (qPostK 0) (qPostK 1) + qFin ≤ Q_rem - qPreK ki - qRes ∨
                  c0' * qPostK 0 + c1' * qPostK 1 + qFin ≤ Q_rem - qPreK ki - qRes) := by
              rcases hQ_step.2.2 with hU2 | hK2
              · exact ⟨by omega, Or.inl (by omega)⟩
              · exact ⟨by omega, Or.inr (by omega)⟩
            exact ⟨qRes, hQ2_sub.1, hQRes, fun p₁ hp₁ hNe =>
              hStage2 x₂ qTot c0' c1' _ p₁.2 (hNextRes p₁ hp₁ hNe) hQ2_sub.2⟩
  obtain ⟨hQI, hI0⟩ := hInit
  have hQI_le : qInit ≤ Q_R ∧
      (qTot * max (qPreK 0) (qPreK 1) + max qCD (qRes + qTot * max (qPostK 0) (qPostK 1)) + qFin ≤
          Q_R - qInit ∨
        cnt0 * max (qPreK 0) (qPostK 0) + cnt1 * max (qPreK 1) (qPostK 1) +
          max qCD qRes + qFin ≤ Q_R - qInit) := by
    rcases hQ with hU | hK
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  exact ⟨qInit, hQI_le.1, hQI, fun p hp =>
    hStage1 qTot cnt0 cnt1 _ p.2 le_rfl le_rfl (hI0 p hp) hQI_le.2⟩

/-- Honest Stage-1 pause output-length & `bhAnsBudgetTight` (`2 ^ 17`) certificate along
`MPrimSessHonest ℓ` (ensures `wrapHaltCap` never aborts on honest `handlePreP` / `resumeP` outputs). -/
@[expose] def PrefixStage1LoopHonestPauseOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO : ℕ) (R : TwoStageRAMTransducer) :
    ℕ → RAMSnapshot R.r → Prop
  | 0, _ => True
  | fuel + 1, snap =>
      ∀ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO →
        ∀ p ∈ support (simulateQ (restrictHonest (MPrimSessHonest ℓ))
            (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game t) snap (BitCodec.encode t))),
          match p.1 with
          | true :: chBits => bhAnsBudgetTight S ℓ t = 2 ^ 17 ∧ chBits.length = 768
          | false :: _ => PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel p.2
          | [] => False

/-- Entry-to-Stage-1 honest pause certificate (`PrefixChainHonestPauseOK`). -/
@[expose] def PrefixChainHonestPauseOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO qFuel₁ : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  ∀ p₀ ∈ support (simulateQ (restrictHonest (MPrimSessHonest ℓ))
      (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) (BitCodec.encode ()))),
    PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R qFuel₁ p₀.2

private theorem ramRunHaltsAt_mono_post_mem_w {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, memOK snap.touched → post₁ out snap → post₂ out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₁ fuel c →
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₂ fuel c
  | 0, _, h => False.elim h
  | fuel + 1, c, h => by
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun st hst => ?_⟩
      have hst' := h.2.2.2.2.2 st hst
      cases st with
      | fault => exact hst'
      | next c' => exact ramRunHaltsAt_mono_post_mem_w hImp hst'
      | halt out c' => exact ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1,
          hImp out ⟨c'.data, c'.touched⟩ hst'.2.2.2.1 hst'.2.2.2.2⟩

private theorem ramPhaseHaltsStepAt_mono_post_mem_w {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hImp : ∀ out snap', memOK snap'.touched → post₁ out snap' → post₂ out snap')
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post₁ snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post₂ snap bs :=
  let ⟨c₀, hL, hR⟩ := h
  ⟨c₀, hL, ramRunHaltsAt_mono_post_mem_w hImp hR⟩

/-- Direct 6-phase `RAMPhaseHaltsStepAt` + `RAMPhaseMPrimCountAt` + `RAMPhaseMPrimWordsAt` +
`RAMPhaseCanonQueriesWhere` pack for `R : TwoStageRAMTransducer` over `(Inv1, InvPau, Inv2)`
where `chDoneP` lands in `Inv2 qTot` (independent of `bOut`) and `finishP` accepts any `(bOut, x₂)`,
allowing one-call instantiation of `FlatModelSpec` and `FlatCliSpec` via `FlatPrefixWrap.wrapHaltCap2`. -/
structure PrefixFlatPhasePack {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qTot S_R Q_R W_R : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) : Type where
  Inv1 : ℕ → RAMSnapshot R.r → Prop
  InvPau : (BhG S ℓ).Domain → RAMSnapshot R.r → Prop
  Inv2 : ℕ → RAMSnapshot R.r → Prop
  qI : ℕ
  qC : ℕ
  qR : ℕ
  qF : ℕ
  qPreM : Fin 2 → ℕ
  qPostM : Fin 2 → ℕ
  wI : ℕ
  wC : ℕ
  wR : ℕ
  wF : ℕ
  wPreM : Fin 2 → ℕ
  wPostM : Fin 2 → ℕ
  hQSum :
    (qI + qTot * max (qPreM 0) (qPreM 1) + max qC (qR + qTot * max (qPostM 0) (qPostM 1)) + qF ≤ Q_R) ∨
    (qI + counts 0 * max (qPreM 0) (qPostM 0) + counts 1 * max (qPreM 1) (qPostM 1) + max qC qR + qF ≤ Q_R)
  hWSum :
    wI + counts 0 * max (wPreM 0) (wPostM 0) + counts 1 * max (wPreM 1) (wPostM 1) + max wC wR + wF ≤ W_R
  hInit :
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    (∃ Q ≤ R.tInit, RAMPhaseHaltsStepAt W w R.initP R.tInit Q S_R ansW memOK
      (fun _ snap₀ => Inv1 qTot snap₀) (RAMSnapshot.empty R.r) []) ∧
    RAMPhaseMPrimCountAt W w R.initP R.tInit qI ansW (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseMPrimWordsAt W w R.initP R.tInit wI ansW (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.initP R.tInit ansW (RAMSnapshot.empty R.r) []
  hPre : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (gq : (BhG S ℓ).Domain),
    Inv1 (m + 1) snap → (BitCodec.encode gq).length ≤ nIO →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let ki := bhQueryKind gq
    let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
    (∃ Q ≤ tPre, RAMPhaseHaltsStepAt W w R.handlePreP tPre Q S_R ansW memOK
      (fun outBits snap' =>
        match outBits with
        | true :: chBits =>
            (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
            InvPau gq snap'
        | false :: respBits =>
            respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
            Inv1 m snap' ∧
            respBits.length ≤ bhAnsBudgetTight S ℓ gq
        | [] => True)
      snap (BitCodec.encode gq)) ∧
    RAMPhaseMPrimCountAt W w R.handlePreP tPre (qPreM ki) ansW snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimWordsAt W w R.handlePreP tPre (wPreM ki) ansW snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.handlePreP tPre ansW snap (BitCodec.encode gq)
  hCD : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
    Inv1 m snap →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    (∃ Q ≤ R.tCD, RAMPhaseHaltsStepAt W w R.chDoneP R.tCD Q S_R ansW memOK
      (fun chBits snap' =>
        (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
        Inv2 qTot snap')
      snap [bOut]) ∧
    RAMPhaseMPrimCountAt W w R.chDoneP R.tCD qC ansW snap [bOut] ∧
    RAMPhaseMPrimWordsAt W w R.chDoneP R.tCD wC ansW snap [bOut] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.chDoneP R.tCD ansW snap [bOut]
  hRes : ∀ (gq : (BhG S ℓ).Domain) (snap : RAMSnapshot R.r) (x₂ : Bool),
    InvPau gq snap →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    (∃ Q ≤ R.tRes, RAMPhaseHaltsStepAt W w R.resumeP R.tRes Q S_R ansW memOK
      (fun respBits snap₁ =>
        respBits = [] ∨
          (respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
            Inv2 qTot snap₁ ∧
            respBits.length ≤ bhAnsBudgetTight S ℓ gq))
      snap [x₂]) ∧
    RAMPhaseMPrimCountAt W w R.resumeP R.tRes qR ansW snap [x₂] ∧
    RAMPhaseMPrimWordsAt W w R.resumeP R.tRes wR ansW snap [x₂] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) R.resumeP R.tRes ansW snap [x₂]
  hPost : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (gq : (BhG S ℓ).Domain),
    Inv2 (m + 1) snap → (BitCodec.encode gq).length ≤ nIO →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let ki := bhQueryKind gq
    let tPost := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
    (∃ Q ≤ tPost, RAMPhaseHaltsStepAt W w R.handlePostP tPost Q S_R ansW memOK
      (fun respBits snap' =>
        respBits = [] ∨
          (respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
            Inv2 m snap' ∧
            (isBhDlOrIj gq → respBits.length ≤ 8 * ℓ + 1024)))
      snap (BitCodec.encode gq)) ∧
    RAMPhaseMPrimCountAt W w R.handlePostP tPost (qPostM ki) ansW snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimWordsAt W w R.handlePostP tPost (wPostM ki) ansW snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) R.handlePostP tPost ansW snap (BitCodec.encode gq)
  hFin : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (bOut x₂ : Bool),
    Inv2 m snap →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    (∃ Q ≤ R.tFin, RAMPhaseHaltsStepAt W w R.finishP R.tFin Q S_R ansW memOK
      (fun _ _ => True) snap [bOut, x₂]) ∧
    RAMPhaseMPrimCountAt W w R.finishP R.tFin qF ansW snap [bOut, x₂] ∧
    RAMPhaseMPrimWordsAt W w R.finishP R.tFin wF ansW snap [bOut, x₂] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) R.finishP R.tFin ansW snap [bOut, x₂]

/-- **Flat-link-ready compiled `#67` (`prefixRedG`) transducer certificate
(`CompiledHaltedPrefixFlatForNative`):** extends `CompiledHaltedPrefixWordsForNativeLinear (2 ^ 28)`
on the **exact same** `R : TwoStageRAMTransducer` with `R.descBits ≤ 229691774`,
`PrefixCountChainWithin ... (2 * c_min) R`, exact `flatPrefixQBufOK1` / `flatPrefixQBufOK2`
canonical query buffers, and `PrefixChainHonestPauseOK`! -/
@[expose] def CompiledHaltedPrefixFlatForNative {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop :=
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
        R.descBits ≤ 229691774 ∧
        PrefRelocLinearOK R (2 ^ 28) ∧
        R.r ≤ 252 ∧
        c_R1 ≤ 2 * c_min ∧
        c_R2 ≤ 2 * c_min ∧
        PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
          W_R_exec R ∧
        PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
          (2 * c_min) R ∧
        (∃ (S_R T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
          S_R ≤
            2 * (modelRAMTime S ℓ qep b qStart qs nIO +
              modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
          2 * T_unif +
            16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
              qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
            3 * modelRAMTime S ℓ qep b qStart qs nIO +
              2 ^ 17 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ∧
          2 * T_split +
            16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
              counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
            3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO +
              2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
          2 * min T_unif T_split +
            16 * min
              (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
                qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
              (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
                counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
            600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
            4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
          2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
            4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
          R.tPre ≤ T_unif ∧
          R.tPost ≤ T_unif ∧
          RAMTwoStageTotalTime R qTot T_unif ∧
          RAMKindBudget2 R w nIO 2 counts T_split ∧
          RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
            qInit qCD qRes qFin qPreK qPostK nIO nIO
            S_R ansChal ansChal (fun _ => True)
            (flatPrefixQBufOK1 Pt ℓ) (flatPrefixQBufOK2 Pt ℓ nIO) ∧
          Nonempty (PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec counts R)) ∧
        RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
          (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
          (fun _ => True) (fun _ _ => True)
          (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
        PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R ∧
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

private theorem haltedPurePrefixRed2Guarded_phase_mprimQB_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ}
    (R0 : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hR0 : R0 = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).prefixRed k)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = guardPurePrefixRed2 S ℓ w
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R0)))) :
    let P1 := fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
    (∀ ρ, IsQueryBoundP (Rp'.init.eval ρ) P1 R0.init.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.chDone.eval ρ) P1 R0.chDone.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.resume.eval ρ) P1 R0.resume.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.finish.eval ρ) P1 R0.finish.cost) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePre.cost 1689 else R0.handlePre.cost)) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePost.cost 1689 else R0.handlePost.cost)) := by
  subst hRp'
  intro P1
  let fn := e2eSessionReSampFn ℓ Pt w hw0
  let I := e2eSessionTargetIfaceR ℓ Pt w hw0
  let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 MP (withCodec2Sat w (reSampR2 fn R0)))
  obtain ⟨hEvI, hEvC, hEvR, hEvF, hEvP, hEvO⟩ := guardPure_liftPure_phases_eval (S := S) MP hw0 R0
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
  have hKind01_t : ∀ t : (BhG S ℓ).Domain,
      bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
    rintro ((kq | _) | _)
    · cases kq with
      | roQuery sec => exact Or.inr ⟨sec, rfl⟩
      | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  have hI : ∀ ρ, IsQueryBoundP (RpG.init.eval ρ) P1 R0.init.cost := fun ρ => by
    rw [hEvI ρ]; exact hLiftedStatic R0.init ρ
  have hC : ∀ ρ, IsQueryBoundP (RpG.chDone.eval ρ) P1 R0.chDone.cost := fun ρ => by
    rw [hEvC ρ]; exact hLiftedStatic R0.chDone ρ
  have hR : ∀ ρ, IsQueryBoundP (RpG.resume.eval ρ) P1 R0.resume.cost := fun ρ => by
    rw [hEvR ρ]; exact hLiftedStatic R0.resume ρ
  have hF : ∀ ρ, IsQueryBoundP (RpG.finish.eval ρ) P1 R0.finish.cost := fun ρ => by
    rw [hEvF ρ]; exact hLiftedStatic R0.finish ρ
  have hP : ∀ (t : (BhG S ℓ).Domain) (s : R0.σ.denote),
      IsQueryBoundP (RpG.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePre.cost 1689 else R0.handlePre.cost) := by
    intro t s
    rw [hEvP s ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)]
    by_cases hb : (qEncBundle32OkPureE S ℓ Pt).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) = true
    · simp only [hb, ↓reduceIte]
      rcases hKind01_t t with hk0 | ⟨sec, rfl⟩
      · have hne : bhQueryKind t ≠ 1 := by rw [hk0]; decide
        simp only [hne, ↓reduceIte]
        exact hLiftedStatic R0.handlePre _
      · have hk1 : bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain) = 1 := rfl
        simp only [hk1, ↓reduceIte]
        exact isQueryBoundP_min _ (hLiftedStatic R0.handlePre _)
          (by
            rw [e2eTargetGameCodecSat_qenc_inl, Comp.inlR_eval]
            exact isQueryBoundP_liftC_reSampC_of_compQBound1 fn (modelE ℓ Pt (SessG ℓ))
              (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) P1 hcost hwTag_op hU_op
              (roQuery_compQBound1_for_orig S ℓ Pt MP qep b qStart
                (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k R0 hR0 s sec).1)
    · simp only [hb]; exact (isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _)
  have hO : ∀ (t : (BhG S ℓ).Domain) (s : R0.σ.denote),
      IsQueryBoundP (RpG.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePost.cost 1689 else R0.handlePost.cost) := by
    intro t s
    rw [hEvO s ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)]
    by_cases hb : (qEncBundle32OkPureE S ℓ Pt).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) = true
    · simp only [hb, ↓reduceIte]
      rcases hKind01_t t with hk0 | ⟨sec, rfl⟩
      · have hne : bhQueryKind t ≠ 1 := by rw [hk0]; decide
        simp only [hne, ↓reduceIte]
        exact hLiftedStatic R0.handlePost _
      · have hk1 : bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain) = 1 := rfl
        simp only [hk1, ↓reduceIte]
        exact isQueryBoundP_min _ (hLiftedStatic R0.handlePost _)
          (by
            rw [e2eTargetGameCodecSat_qenc_inl, Comp.inlR_eval]
            exact isQueryBoundP_liftC_reSampC_of_compQBound1 fn (modelE ℓ Pt (SessG ℓ))
              (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) P1 hcost hwTag_op hU_op
              (roQuery_compQBound1_for_orig S ℓ Pt MP qep b qStart
                (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k R0 hR0 s sec).2)
    · simp only [hb]; exact (isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _)
  exact ⟨hI, hC, hR, hF, hP, hO⟩

set_option maxHeartbeats 600000 in
private theorem prefixCounts_and_flatQBuf_of_red2_memOK_w {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nAns nIO qTot : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hqTot : qTot = b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnAns_le : nAns ≤ nIO)
    (hLaw : LawfulBitCodec Pt) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (hRpEq : Rp = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp)
    (hU : RedQueriesIn2 e2eActiveTag Rp)
    (hPow8 : QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp.init ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp.chDone ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp.resume ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp.finish)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (extraTbl_ok : ExtraPureMFTblOK ℓ w extraTbl)
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0))
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (hqc_eq : qc = prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)
    (hA_eq : A = prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (S_R qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (hPau217 : ∀ t, PausedT₀ t → bhAnsBudgetTight S ℓ t = 2 ^ 17)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (fP fO : (BhG S ℓ).Domain → ℕ)
    (XS₁ XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (xb_pre : CompXB A (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp.handlePre XS₁)
    (xb_post : CompXB A (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp.handlePost XS₂)
    (hb_len_fn : ∀ bOut : Bool, ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO)
    (hy_len_fn : ∀ y : Bool, ((prefixWire S ℓ Pt).cIn₂.encode y).length ≤ nIO)
    (hQFit1 : ∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      WireQDom (prefixLiftIface ℓ Pt MP w hw0) A (prefixNoSessQDom ℓ Pt MP w hw0)
        (wireEval Rp.handlePre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))))
    (hQFit2 : ∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      (BitCodec.encode t).length ≤ nIO →
      WireQDom (prefixLiftIface ℓ Pt MP w hw0) A (prefixStage2QDom ℓ Pt MP w nIO hw0)
        (wireEval Rp.handlePost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))))
    (hqc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
      A 35 e2eActiveTag qc)
    (honest_to_A :
      let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
      ∀ g z a, MPrimSessHonest ℓ (e.toQ ⟨g, z⟩) a → A g z (e.ansBack ⟨g, z⟩ a))
    (hReach :
      let J := prefixLiftIface ℓ Pt MP w hw0
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      (∀ v ∈ gsupp J A (wireEval Rp.init (.cons () .nil)), Reach1 qTot v.2) ∧
      (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, Q_in t →
        ∀ v ∈ gsupp J A (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v))
    (hDS_pre_str :
      let J := prefixLiftIface ℓ Pt MP w hw0
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let ws := prefixWire S ℓ Pt
      let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
        fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
      ∀ m t snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
        Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        rc.pre.tPre + (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.pre
          (compilePhase w E EC rc.pre Rp.handlePre) (compLen E EC Rp.handlePre)
          (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (fun p o => match o with
            | .inl (v, s') =>
                ∃ resp, p.1 = false :: resp ∧
                  resp = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
                    ((bhGame S ℓ).decR t resp) ∧
                  (bhGame S ℓ).decR t resp = Cd.rdec t v ∧
                  respOK t (Cd.rdec t v) ∧ Inv1 m p.2 s'
            | .inr (c, pv, s') =>
                PausedT₀ t ∧ ∃ chBits, p.1 = true :: chBits ∧ chBits.length = 768 ∧
                  ws.cCh.decode chBits = some (c, []) ∧ ws.cCh.decodeOut chBits = c ∧
                  InvP t p.2 pv s'))
    (hSim : PrefixRed2SimHyp S ℓ MP w nIO qTot hw0 Rp extraTbl qc A rc a₁ b₁ a₂ b₂
      PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂)
    (hHalt : PrefixRed2HaltHyp S ℓ MP w nAns nIO qTot hw0 Rp extraTbl qc rc a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP)
    (xPO xF : ℕ)
    (hQLe6 :
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
      let ws := prefixWire S ℓ Pt
      qInit ≤ R.tInit ∧
      (∀ gq : (BhG S ℓ).Domain, qPreK (bhQueryKind gq) ≤ stepFuel w R.tPre R.tPreK ws.game gq) ∧
      qCD ≤ R.tCD ∧
      qRes ≤ R.tRes ∧
      (∀ gq : (BhG S ℓ).Domain, qPostK (bhQueryKind gq) ≤ stepFuel w R.tPost R.tPostK ws.game gq) ∧
      qFin ≤ R.tFin)
    (hW6 :
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      let ws := prefixWire S ℓ Pt
      let wPreK : Fin 2 → ℕ := fun ki =>
        if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
      RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit 0 ansChal
          (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) ∧
      (∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        (BitCodec.encode gq).length ≤ nIO →
        RAMPhaseMPrimWordsAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq)
          (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq)) ∧
      (∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
        RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD 3906 ansChal snap (ws.cAOut.encode bOut)) ∧
      (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
        PausedT₀ t → (BitCodec.encode t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
        RAMPhaseMPrimWordsAt W_chal w R.resumeP R.tRes 0 ansChal snap (ws.cIn₂.encode x₂)) ∧
      (∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        (BitCodec.encode gq).length ≤ nIO →
        RAMPhaseMPrimWordsAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq)
          (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq)) ∧
      (∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin (xF / 64) ansChal
          snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))) :
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let counts := bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
      (2 * c_min) R ∧
    RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
      qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True)
      (flatPrefixQBufOK1 Pt ℓ) (flatPrefixQBufOK2 Pt ℓ nIO) ∧
    Nonempty (PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec counts R) ∧
    PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R := by
  subst hqc_eq; subst hA_eq
  intro E EC R counts c_min W_R_exec ansChal
  let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let ws := prefixWire S ℓ Pt
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let sc := prefixSampCode ℓ Pt MP w hw0
  let A₀ := prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO
  obtain ⟨R_orig, hR_orig⟩ : ∃ R_orig,
      R_orig = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k := ⟨_, rfl⟩
  obtain ⟨⟨XI, hXBI, hXI_0⟩, ⟨XC, hXBC, hXC_le⟩, ⟨XR, hXBR, hXR_0⟩, ⟨XF, hXBF, hFinX_rp⟩,
    hRoom, ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩, hfPO_1, hfPO_2,
    hDS_init, hDS_pre, hDS_cd, hDS_res, hDS_post, hDS_fin⟩ := hSim
  have ⟨hHInit, hHPre, hHCD, hHRes, hHPost, hHFin⟩ := hHalt
  obtain ⟨hQB_I, hQB_C, hQB_R, hQB_F, hQB_P, hQB_O⟩ :
      let P1 := fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
      (∀ ρ, IsQueryBoundP (Rp.init.eval ρ) P1 R_orig.init.cost) ∧
      (∀ ρ, IsQueryBoundP (Rp.chDone.eval ρ) P1 R_orig.chDone.cost) ∧
      (∀ ρ, IsQueryBoundP (Rp.resume.eval ρ) P1 R_orig.resume.cost) ∧
      (∀ ρ, IsQueryBoundP (Rp.finish.eval ρ) P1 R_orig.finish.cost) ∧
      (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
        IsQueryBoundP (Rp.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil)))
          P1 (if bhQueryKind t = 1 then min R_orig.handlePre.cost 1689 else R_orig.handlePre.cost)) ∧
      (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
        IsQueryBoundP (Rp.handlePost.eval (.cons s (.cons (Cd.qenc t) .nil)))
          P1 (if bhQueryKind t = 1 then min R_orig.handlePost.cost 1689 else R_orig.handlePost.cost)) := by
    have hRpG : Rp = guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig))) := by
      rw [hRpEq]; unfold haltedPurePrefixRed2Guarded haltedPurePrefixRed2Sat; rw [← hR_orig]; rfl
    exact haltedPurePrefixRed2Guarded_phase_mprimQB_w S ℓ MP qep w hw0 b qStart qs R_orig hR_orig Rp hRpG
  have hE_okOn : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
      extraTbl_ok.1 extraTbl_ok.2
  have hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt) A₀ 35 sc :=
    atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := prefixLiftIface ℓ Pt MP w hw0)
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) _ hw64 rfl
  have hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt) P_wire w RAMMacros.none (aEnc ℓ Pt)
      A₀ 35 e2eActiveTag qc :=
    prefixLiftQueryCode_cleanOn P_wire hLaw hPtEq hw4
      (fun g x y _ hSh => prefixLiftShortAns_of_wireShortAns MP hw0 hnAns_le g x y hSh)
  have hqc_canon1 :=
    prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps ℓ Pt) (capM := 9 * ℓ + 2 ^ 23)
      (capS := nIO) (B := 35) P_wire (prefixNoSessQDom ℓ Pt MP w hw0)
      (prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0))
      hLaw hPtEq hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩)
      (fun o => qfree_rrGuardBlk w nIO o)
  have hqc_canon2 :=
    prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps ℓ Pt) (capM := 9 * ℓ + 2 ^ 23)
      (capS := nIO) (B := 35) P_wire (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (prefixLiftExactBuf MP hw0 (prefixStage2QDom ℓ Pt MP w nIO hw0))
      hLaw hPtEq hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩)
      (fun o => qfree_rrGuardBlk w nIO o)
  have hKind01 := @bhQueryKind_eq_zero_or_roQuery S ℓ
  -- Part 1: `PrefixCountChainWithin ... (2 * c_min) R` + reusable per-phase count lemmas
  let qPreM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then R_orig.handlePre.cost else min R_orig.handlePre.cost 1689
  let qPostM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then R_orig.handlePost.cost else min R_orig.handlePost.cost 1689
  let mkQ := fun {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u)
      (ρ : Env Γ) {X : Env Γ → ℕ} {tB qCap tRun : ℕ}
      (hXB : CompXB A₀ E EC c X)
      (hQB : IsQueryBoundP (c.eval ρ) (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) qCap)
      (hOp : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) c)
      (hAct : QueriesIn e2eActiveTag c) (hRm : compReq E EC c ≤ pc.room)
      (hTime : 35 * compCostAtL c ρ + X ρ ≤ tB) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ tRun)
      (snap : RAMSnapshot numRegs) (inBits : List Bool)
      {β : Type} {f : u.denote → β} {Post : List Bool × RAMSnapshot numRegs → β → Prop}
      (hDS : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀
        pc (compilePhase w E EC pc c) (compLen E EC c) tB snap inBits c ρ f Post)
      (hFit : compFitsW w (@sEnc (atomicSig ℓ Pt) _) A₀ c ρ) =>
    prefixPhase_mprimCountAt MP hw0 hw4 hw192 E hE_okOn hsc_ok hqc_clean pc c ρ
      hXB hQB hOp hAct hRm hTime hFuel snap inBits
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hDS) (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFit)
  have hQInit : RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.initP R.tInit R_orig.init.cost
      ansChal (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) :=
    mkQ rc.init Rp.init (.cons () .nil) hXBI (hQB_I _) hOps.1 hU.init hRoom.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.init _)) hXI_0) le_rfl
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (desSerOKG_of_desSerOK hDS_init) hfI
  have hQCD : ∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.chDoneP R.tCD R_orig.chDone.cost
        ansChal snap (ws.cAOut.encode bOut) := fun m snap s bOut hm hI1 hR1 =>
    mkQ rc.cd Rp.chDone (.cons s (.cons bOut .nil)) hXBC (hQB_C _) hOps.2.2.1 hU.chDone hRoom.2.2.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.chDone _))
        (hXC_le m snap s bOut hm hI1 hR1)) le_rfl snap (ws.cAOut.encode bOut)
      (hDS_cd m snap s bOut hm hI1 hR1) (hfC m snap s bOut hm hI1 hR1)
  have hQPre : ∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv1 (m + 1) snap s →
      Reach1 (m + 1) s → (BitCodec.encode gq).length ≤ nIO →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game gq) (qPreM (bhQueryKind gq)) ansChal snap (ws.game.encQ gq) := by
    intro m snap s gq hm_lt hI1 hR1 hLen
    obtain ⟨hfle, hdsP⟩ := hDS_pre m gq snap s hLen hm_lt hI1 hR1
    rw [show qPreM (bhQueryKind gq) = (if bhQueryKind gq = 1 then min R_orig.handlePre.cost 1689
      else R_orig.handlePre.cost) by
        rcases hKind01 gq with hk0 | ⟨_, rfl⟩
        · simp [qPreM, hk0]
        · rfl]
    exact mkQ rc.pre Rp.handlePre (.cons s (.cons (Cd.qenc gq) .nil)) xb_pre (hQB_P gq s)
      hOps.2.1 hU.handlePre hRoom.2.1 le_rfl (hfle.trans (hfPO_1 gq hLen))
      snap (ws.game.encQ gq) hdsP (hfP_w m gq snap s hLen hm_lt hI1 hR1)
  have hQRes : ∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
      PausedT₀ t → (BitCodec.encode t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.resumeP R.tRes R_orig.resume.cost
        ansChal snap (ws.cIn₂.encode x₂) := fun snap pv s t x₂ hPau hLen hIP hRP =>
    mkQ rc.res Rp.resume (.cons s (.cons pv (.cons x₂ .nil))) hXBR (hQB_R _)
      hOps.2.2.2.1 hU.resume hRoom.2.2.2.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.resume _))
        (hXR_0 t snap pv s x₂ hPau hLen hIP hRP)) le_rfl snap (ws.cIn₂.encode x₂)
      (hDS_res snap pv s t x₂ hPau hLen hIP hRP) (hfR t snap pv s x₂ hPau hLen hIP hRP)
  have hQPost : ∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv2 (m + 1) snap s →
      Reach2 (m + 1) s → (BitCodec.encode gq).length ≤ nIO →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game gq) (qPostM (bhQueryKind gq)) ansChal snap (ws.game.encQ gq) := by
    intro m snap s gq hm_lt hI2 hR2 hLen
    obtain ⟨hfle, hdsO⟩ := hDS_post m gq snap s hLen hm_lt hI2 hR2
    rw [show qPostM (bhQueryKind gq) = (if bhQueryKind gq = 1 then min R_orig.handlePost.cost 1689
      else R_orig.handlePost.cost) by
        rcases hKind01 gq with hk0 | ⟨_, rfl⟩
        · simp [qPostM, hk0]
        · rfl]
    exact mkQ rc.post Rp.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) xb_post (hQB_O gq s)
      hOps.2.2.2.2.1 hU.handlePost hRoom.2.2.2.2.1 le_rfl (hfle.trans (hfPO_2 gq hLen))
      snap (ws.game.encQ gq) hdsO (hfO_w m gq snap s hLen hm_lt hI2 hR2)
  have hQFin : ∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.finishP R.tFin R_orig.finish.cost
        ansChal snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) := fun m snap s bOut x₂ hm_le hI2 hR2 =>
    mkQ rc.fin Rp.finish (.cons s (.cons bOut (.cons x₂ .nil))) hXBF (hQB_F _)
      hOps.2.2.2.2.2 hU.finish hRoom.2.2.2.2.2
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.finish _))
        (hFinX_rp m snap s bOut x₂ hm_le hI2 hR2)) le_rfl snap
      (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) (hDS_fin m snap s bOut x₂ hm_le hI2 hR2)
      (hfF m snap s bOut x₂ hm_le hI2 hR2)
  have hQSum :
      (R_orig.init.cost + qTot * max (qPreM 0) (qPreM 1) +
        max R_orig.chDone.cost (R_orig.resume.cost + qTot * max (qPostM 0) (qPostM 1)) +
        R_orig.finish.cost ≤ 2 * c_min) ∨
      (R_orig.init.cost + counts 0 * max (qPreM 0) (qPostM 0) +
        counts 1 * max (qPreM 1) (qPostM 1) +
        max R_orig.chDone.cost R_orig.resume.cost + R_orig.finish.cost ≤ 2 * c_min) := by
    let c_u := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_k := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    by_cases hck : c_u ≤ c_k
    · left
      have hcm : c_min = c_u := by
        dsimp only [c_min, modelStepCostMin, c_u, c_k, qDR, qInst]; exact min_eq_left hck
      rw [hcm]
      have hCostU :=
        redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
          MP.sp.decT MP.sp.encT b qStart qs k
      dsimp only at hCostU
      rw [← hR_orig] at hCostU
      have hMPre : max (qPreM 0) (qPreM 1) = R_orig.handlePre.cost := by
        dsimp only [qPreM]; exact max_eq_left (Nat.min_le_left _ _)
      have hMPost : max (qPostM 0) (qPostM 1) = R_orig.handlePost.cost := by
        dsimp only [qPostM]; exact max_eq_left (Nat.min_le_left _ _)
      rw [hMPre, hMPost]
      unfold TwoStageCostedReduction.totalCost at hCostU
      rw [← hqTot] at hCostU
      have hPreM : R_orig.handlePre.cost ≤
          max (e2eSessionTargetIface ℓ Pt).uCost
            (max R_orig.handlePre.cost R_orig.handlePost.cost +
              (e2eTargetGameCodec S ℓ Pt).codecCost) :=
        le_trans (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) (le_max_right _ _)
      have hPostM : R_orig.handlePost.cost ≤
          max (e2eSessionTargetIface ℓ Pt).uCost
            (max R_orig.handlePre.cost R_orig.handlePost.cost +
              (e2eTargetGameCodec S ℓ Pt).codecCost) :=
        le_trans (le_trans (le_max_right _ _) (Nat.le_add_right _ _)) (le_max_right _ _)
      have hQPre' := Nat.mul_le_mul_left qTot hPreM
      have hQPost' := Nat.mul_le_mul_left qTot hPostM
      have hCD' := le_max_left R_orig.chDone.cost R_orig.resume.cost
      have hRes' := le_max_right R_orig.chDone.cost R_orig.resume.cost
      have hCu : R_orig.init.cost + qTot * max (e2eSessionTargetIface ℓ Pt).uCost
          (max R_orig.handlePre.cost R_orig.handlePost.cost +
            (e2eTargetGameCodec S ℓ Pt).codecCost) +
          max R_orig.chDone.cost R_orig.resume.cost + R_orig.finish.cost ≤ c_u := hCostU
      omega
    · right
      have hcm : c_min = c_k := by
        have hle' : c_k ≤ c_u := Nat.le_of_not_ge hck
        exact min_eq_right hle'
      rw [hcm]
      have hCostK := unlifted_costs_le_for_orig S ℓ Pt MP qep b qStart qs hk R_orig hR_orig
      have hM0 : max (qPreM 0) (qPostM 0) = max R_orig.handlePre.cost R_orig.handlePost.cost := rfl
      have hM1 : max (qPreM 1) (qPostM 1) ≤ 1689 :=
        max_le (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      rw [hM0]
      have hMul1 : counts 1 * max (qPreM 1) (qPostM 1) ≤ counts 1 * 1689 :=
        Nat.mul_le_mul_left _ hM1
      dsimp only [counts, qDR, qInst, c_k] at hCostK hMul1 ⊢
      omega
  have hCountChain : PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot
      (counts 0) (counts 1) (2 * c_min) R := by
    refine PrefixCountChainWithin.of_perPhase
      (Inv1 := fun m _ _ snap =>
        m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv1 m snap s ∧ Reach1 m s)
      (InvDone := fun _ snap =>
        (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 qTot snap s ∧ Reach2 qTot s)
      (InvPaused := fun _ _ snap =>
        (∀ a ∈ snap.touched, a < S_R) ∧
          ∃ t pv s, PausedT₀ t ∧ (BitCodec.encode t).length ≤ nIO ∧ InvP t snap pv s ∧ ReachP t pv s)
      (Inv2 := fun _ m _ _ snap =>
        m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 m snap s ∧ Reach2 m s)
      R_orig.init.cost R_orig.chDone.cost R_orig.resume.cost R_orig.finish.cost qPreM qPostM
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hQSum
    · dsimp only
      refine ⟨hQInit, fun pr hpr => ?_⟩
      have hp := post_of_stepAt_evalRAMPhase
        (hHInit () (show (ws.cIn₁.encode ()).length ≤ nIO from Nat.zero_le _)).1 hpr
      exact ⟨le_rfl, hp.1, hp.2.2⟩
    · rintro m _ _ snap ⟨hm, hmem, s, hI1, hR1⟩
      dsimp only; intro bOut
      refine ⟨hQCD m snap s bOut hm hI1 hR1, fun pr hpr => ?_⟩
      have hp := post_of_stepAt_evalRAMPhase
        (hHCD m snap s bOut hm hI1 hR1 (hb_len_fn bOut) hmem).1 hpr
      exact ⟨hp.1, hp.2.2⟩
    · rintro bOut snap ⟨_, s, hI2, hR2⟩
      dsimp only; intro x₂
      exact hQFin qTot snap s bOut x₂ le_rfl hI2 hR2
    · rintro m _ _ snap ⟨hm_le, hmem, s, hI1, hR1⟩
      dsimp only; intro gq hLen _
      have hm_lt : m < qTot := pred_lt_of_le_w hm_le
      let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
      have hki_eq : ki = bhQueryKind gq := by
        dsimp only [ki]; rcases hKind01 gq with hk0 | ⟨_, rfl⟩
        · rw [hk0]; rfl
        · rfl
      have hki_game : ws.game.kind gq = ki.val := by rw [hki_eq]; rfl
      refine ⟨by
        rw [show (if bhQueryKind gq = 1 then (1 : Fin 2) else 0) = bhQueryKind gq from hki_eq]
        exact hQPre m snap s gq hm_lt hI1 hR1 hLen, fun pr hpr => ?_⟩
      obtain ⟨hm', hp⟩ := post_of_stepAt_evalRAMPhase
        (hHPre m snap s gq ki hm_lt hI1 hR1 hki_game hLen hmem).1 hpr
      rcases hpr1 : pr.1 with _ | ⟨_ | _, tl⟩
      · trivial
      · rw [hpr1] at hp; exact ⟨le_of_succ_le_w hm_le, hm', hp.2.2⟩
      · rw [hpr1] at hp; obtain ⟨hPau, _, pv, s', hIP, hRP⟩ := hp
        exact ⟨hm', gq, pv, s', hPau, hLen, hIP, hRP⟩
    · rintro _ _ snap ⟨hmem, t, pv, s, hPau, hLen, hIP, hRP⟩
      dsimp only; intro x₂
      refine ⟨hQRes snap pv s t x₂ hPau hLen hIP hRP, fun p₁ hp₁ hNe => ?_⟩
      obtain ⟨hm₁, hp₁_or⟩ := post_of_stepAt_evalRAMPhase
        (hHRes snap pv s t x₂ hPau hLen hIP hRP (hy_len_fn x₂) hmem).1 hp₁
      rcases hp₁_or with hnil | ⟨_, _, s₁, hI₁, hR₁⟩
      · exact absurd hnil hNe
      · exact ⟨le_rfl, hm₁, s₁, hI₁, hR₁⟩
    · rintro _ m _ _ snap ⟨hm_le, hmem, s, hI2, hR2⟩
      dsimp only; intro gq hLen _
      have hm_lt : m < qTot := pred_lt_of_le_w hm_le
      let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
      have hki_eq : ki = bhQueryKind gq := by
        dsimp only [ki]; rcases hKind01 gq with hk0 | ⟨_, rfl⟩
        · rw [hk0]; rfl
        · rfl
      have hki_game : ws.game.kind gq = ki.val := by rw [hki_eq]; rfl
      refine ⟨by
        rw [show (if bhQueryKind gq = 1 then (1 : Fin 2) else 0) = bhQueryKind gq from hki_eq]
        exact hQPost m snap s gq hm_lt hI2 hR2 hLen, fun pr hpr hNe => ?_⟩
      obtain ⟨hm', hp⟩ := post_of_stepAt_evalRAMPhase
        (hHPost m snap s gq ki hm_lt hI2 hR2 hki_game hLen hmem).1 hpr
      rcases hp with hnil | ⟨_, _, s', hI2', hR2'⟩
      · exact absurd hnil hNe
      · exact ⟨le_of_succ_le_w hm_le, hm', s', hI2', hR2'⟩
    · rintro x₂ m _ _ snap ⟨hm_le, _, s, hI2, hR2⟩
      dsimp only; intro bOut
      exact hQFin m snap s bOut x₂ hm_le hI2 hR2
  -- Part 2: `RAMStage1ChainHaltsOrAbortByKind` with exact `flatPrefixQBufOK1` / `flatPrefixQBufOK2`
  let mkCan := fun {Q_dom : (g : (prefixLiftIface ℓ Pt MP w hw0).Tag) →
        ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop}
      {qBufOK : ℕ → List Bool → Prop}
      (hCanQ : QueryCodeCanonOn P_wire Q_dom (prefixLiftExactBuf MP hw0 Q_dom) w (aEnc ℓ Pt) A₀ 35
        e2eActiveTag (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO))
      (hImp : ∀ rawLen bs, prefixLiftExactBuf MP hw0 Q_dom rawLen bs → qBufOK rawLen bs)
      {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u)
      (ρ : Env Γ) {X : Env Γ → ℕ} {tB tRun : ℕ}
      (hXB : CompXB A₀ E EC c X)
      (hOp : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) c)
      (hAct : QueriesIn e2eActiveTag c) (hRm : compReq E EC c ≤ pc.room)
      (hTime : 35 * compCostAtL c ρ + X ρ ≤ tB)
      (snap : RAMSnapshot numRegs) (inBits : List Bool)
      {β : Type} {f : u.denote → β} {Post : List Bool × RAMSnapshot numRegs → β → Prop}
      (hDS : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀
        pc (compilePhase w E EC pc c) (compLen E EC c) tB snap inBits c ρ f Post)
      (hFit : compFitsW w (@sEnc (atomicSig ℓ Pt) _) A₀ c ρ)
      (hQDom : WireQDom (prefixLiftIface ℓ Pt MP w hw0) A₀ Q_dom (wireEval c ρ)) =>
    prefixPhase_flatQBufOK (fuel := tRun) MP hw0 hw4 hw192 E hE_okOn hsc_ok hCanQ hImp pc c ρ
      hXB hOp hAct hRm hTime snap inBits
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hDS) (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFit) hQDom
  have hCanInit : RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ)
      R.initP R.tInit ansChal (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) :=
    mkCan hqc_canon1 (fun _ _ h => prefixLiftExactBuf_imp_flat1 h) rc.init Rp.init (.cons () .nil)
      hXBI hOps.1 hU.init hRoom.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.init _)) hXI_0)
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (desSerOKG_of_desSerOK hDS_init) hfI
      (wireQDom_of_queriesIn_w A₀ isPow8Tag_imp_noSess Rp.init _ hPow8.1)
  have hCanPre : ∀ m snap s (t : (BhG S ℓ).Domain), m < qTot → Inv1 (m + 1) snap s →
      Reach1 (m + 1) s → (ws.game.encQ t).length ≤ nIO →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ)
        R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t) ansChal snap (ws.game.encQ t) := fun m snap s t hm hI1 hR1 ht =>
    mkCan hqc_canon1 (fun _ _ h => prefixLiftExactBuf_imp_flat1 h) rc.pre Rp.handlePre
      (.cons s (.cons (Cd.qenc t) .nil)) xb_pre hOps.2.1 hU.handlePre hRoom.2.1 le_rfl
      snap (ws.game.encQ t) (hDS_pre m t snap s ht hm hI1 hR1).2 (hfP_w m t snap s ht hm hI1 hR1) (hQFit1 t s)
  have hCanCD : ∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ)
        R.chDoneP R.tCD ansChal snap (ws.cAOut.encode bOut) := fun m snap s bOut hm hI1 hR1 =>
    mkCan hqc_canon1 (fun _ _ h => prefixLiftExactBuf_imp_flat1 h) rc.cd Rp.chDone (.cons s (.cons bOut .nil))
      hXBC hOps.2.2.1 hU.chDone hRoom.2.2.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.chDone _))
        (hXC_le m snap s bOut hm hI1 hR1)) snap (ws.cAOut.encode bOut)
      (hDS_cd m snap s bOut hm hI1 hR1) (hfC m snap s bOut hm hI1 hR1)
      (wireQDom_of_queriesIn_w A₀ isPow8Tag_imp_noSess Rp.chDone _ hPow8.2.1)
  have hCanRes : ∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
      PausedT₀ t → (ws.game.encQ t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO)
        R.resumeP R.tRes ansChal snap (ws.cIn₂.encode x₂) := fun snap pv s t x₂ hPau ht hIP hRP =>
    mkCan hqc_canon2 (fun _ _ h => prefixLiftExactBuf_imp_flat2 h) rc.res Rp.resume
      (.cons s (.cons pv (.cons x₂ .nil))) hXBR hOps.2.2.2.1 hU.resume hRoom.2.2.2.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.resume _))
        (hXR_0 t snap pv s x₂ hPau ht hIP hRP)) snap (ws.cIn₂.encode x₂)
      (hDS_res snap pv s t x₂ hPau ht hIP hRP) (hfR t snap pv s x₂ hPau ht hIP hRP)
      (wireQDom_of_queriesIn_w A₀ isPow8Tag_imp_stage2 Rp.resume _ hPow8.2.2.1)
  have hCanPost : ∀ m snap s (t : (BhG S ℓ).Domain), m < qTot → Inv2 (m + 1) snap s →
      Reach2 (m + 1) s → (ws.game.encQ t).length ≤ nIO →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO)
        R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t) ansChal snap (ws.game.encQ t) := fun m snap s t hm hI2 hR2 ht =>
    mkCan hqc_canon2 (fun _ _ h => prefixLiftExactBuf_imp_flat2 h) rc.post Rp.handlePost
      (.cons s (.cons (Cd.qenc t) .nil)) xb_post hOps.2.2.2.2.1 hU.handlePost hRoom.2.2.2.2.1 le_rfl
      snap (ws.game.encQ t) (hDS_post m t snap s ht hm hI2 hR2).2 (hfO_w m t snap s ht hm hI2 hR2) (hQFit2 t s ht)
  have hCanFin : ∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO)
        R.finishP R.tFin ansChal snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) := fun m snap s bOut x₂ hm hI2 hR2 =>
    mkCan hqc_canon2 (fun _ _ h => prefixLiftExactBuf_imp_flat2 h) rc.fin Rp.finish
      (.cons s (.cons bOut (.cons x₂ .nil))) hXBF hOps.2.2.2.2.2 hU.finish hRoom.2.2.2.2.2
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.finish _))
        (hFinX_rp m snap s bOut x₂ hm hI2 hR2)) snap
      (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) (hDS_fin m snap s bOut x₂ hm hI2 hR2)
      (hfF m snap s bOut x₂ hm hI2 hR2)
      (wireQDom_of_queriesIn_w A₀ isPow8Tag_imp_stage2 Rp.finish _ hPow8.2.2.2)
  have hChainFlat := ramStage1ChainHalts_of_haltHyp_and_canon (counts := counts) hHalt
    (fun x₁ _ => by cases x₁; exact hCanInit)
    (fun m snap s t _ hm hI hR _ ht _ => hCanPre m snap s t hm hI hR ht)
    (fun m snap s bOut hm hI hR _ _ => hCanCD m snap s bOut hm hI hR)
    (fun snap pv s t x₂ hPau ht hIP hRP _ _ => hCanRes snap pv s t x₂ hPau ht hIP hRP)
    (fun m snap s t _ hm hI hR _ ht _ => hCanPost m snap s t hm hI hR ht)
    (fun m snap s bOut x₂ hm hI hR _ _ _ => hCanFin m snap s bOut x₂ hm hI hR)
  -- Part 3: `PrefixChainHonestPauseOK`
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
    extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := prefixLiftIface ℓ Pt MP w hw0)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) A₀ hw64 rfl
  have hGen := gen2_of_concreteOn_ops E sc qc e2eActiveTag Rp hExtOn hSampOK hqc_ok hOps hU
    (le_refl 35) hwB
  have genPreL := concreteCompileComp_okAtL_on E sc qc e2eActiveTag hExtOn hSampOK hqc_ok
    (le_refl 35) hwB xb_pre hOps.2.1 hU.handlePre
  have hInitOK : PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀ R.initP R.tInit
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) Rp.init (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) :=
    phaseOK_of_genOKC (hGen.init hXBI) rc.init hRoom.1 _ _ _ hXI_0 _ _ hDS_init hfI
  let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  have hAnsHonest : AnswersIn
      (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl) A₀ :=
    answersIn_restrictHonest_comp eW (MPrimSessHonest ℓ) A₀ honest_to_A
  have hHonestPauseLoop : ∀ (fuel₁ : ℕ) (snap : RAMSnapshot numRegs) (s : Rp.σ.denote),
      fuel₁ ≤ qTot → Inv1 fuel₁ snap s → Reach1 fuel₁ s →
      PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel₁ snap := by
    intro fuel₁; induction fuel₁ with
    | zero => intro _ _ _ _ _; trivial
    | succ m ih =>
        intro snap s hle hI1 hR1 t ht pair hpair
        obtain ⟨hfle, hds⟩ := hDS_pre_str m t snap s ht (by omega) hI1 hR1
        have hPM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀ R.handlePreP
          (hfPO_1 t ht) snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id _
          (phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀ _ hfle _ _ _ _ _ _
            (phaseOKG_of_genOKCF genPreL rc.pre hRoom.2.1 snap (ws.game.encQ t) _ _ le_rfl id _
              hds (hfP_w m t snap s ht (by omega) hI1 hR1)))
        obtain ⟨v, hv, -, hRel⟩ :=
          phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀
            R.handlePreP _ snap (ws.game.encQ t) Rp.handlePre _ id _ hPM
            (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest pair hpair
        have hRv := hReach.2 m s (by omega) hR1 t ht v hv
        rcases v with ⟨vr, s'⟩ | ⟨vc, pv, s'⟩
        · obtain ⟨resp, hp1, _, _, _, hI1'⟩ := hRel
          rw [hp1]; exact ih pair.2 s' (by omega) hI1' hRv
        · obtain ⟨hPau, chBits, hp1, hLen768, _, _, _⟩ := hRel
          rw [hp1]; exact ⟨hPau217 t hPau, hLen768⟩
  have hHonestPause : PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R := by
    intro p₀ hp₀
    obtain ⟨v₀, hv₀, -, _, hI₀⟩ :=
      phaseOK_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀ R.initP
        R.tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) Rp.init (.cons () .nil) id _
        hInitOK (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest p₀ hp₀
    exact hHonestPauseLoop qTot p₀.2 v₀.2 le_rfl hI₀ (hReach.1 v₀ hv₀)
  -- Part 4: `PrefixFlatPhasePack`
  obtain ⟨hQLeI, hQLeP, hQLeC, hQLeR, hQLeO, hQLeF⟩ := hQLe6
  obtain ⟨hWInit, hWPre, hWCD, hWRes, hWPost, hWFin⟩ := hW6
  let wPreK : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
  have hPack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec counts R :=
    { Inv1 := fun m snap => m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv1 m snap s ∧ Reach1 m s
      InvPau := fun t snap => (∀ a ∈ snap.touched, a < S_R) ∧ PausedT₀ t ∧
        (BitCodec.encode t).length ≤ nIO ∧ ∃ pv s, InvP t snap pv s ∧ ReachP t pv s
      Inv2 := fun m snap => m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 m snap s ∧ Reach2 m s
      qI := R_orig.init.cost
      qC := R_orig.chDone.cost
      qR := R_orig.resume.cost
      qF := R_orig.finish.cost
      qPreM := qPreM
      qPostM := qPostM
      wI := 0
      wC := 3906
      wR := 0
      wF := xF / 64
      wPreM := wPreK
      wPostM := wPreK
      hQSum := hQSum
      hWSum := wExec_sum_le_w (counts 0) (counts 1) (xPO / 64) ((98 * nIO + 10 * w + 1600000) / 64) xF
      hInit :=
        ⟨⟨qInit, hQLeI, ramPhaseHaltsStepAt_mono_post_mem_w (fun _ snap₀ hmem h => ⟨le_rfl, hmem, h.2⟩)
            (hHInit () (show (ws.cIn₁.encode ()).length ≤ nIO from Nat.zero_le _)).1⟩,
         hQInit, hWInit, hCanInit⟩
      hPre := by
        rintro m snap gq ⟨hm_le, hmem, s, hI1, hR1⟩ hLen
        have hm_lt : m < qTot := pred_lt_of_le_w hm_le
        refine ⟨⟨qPreK (bhQueryKind gq), hQLeP gq,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun outBits snap' hmem' hp => ?_)
            (hHPre m snap s gq (bhQueryKind gq) hm_lt hI1 hR1 rfl hLen hmem).1⟩,
          hQPre m snap s gq hm_lt hI1 hR1 hLen,
          hWPre m snap s gq hm_lt hI1 hR1 hLen,
          hCanPre m snap s gq hm_lt hI1 hR1 hLen⟩
        cases outBits with
        | nil => trivial
        | cons hd tl =>
            cases hd with
            | false => exact ⟨hp.1, ⟨le_of_succ_le_w hm_le, hmem', hp.2.2⟩, hp.2.1⟩
            | true =>
                obtain ⟨hPau, hDec, pv, s', hIP, hRP⟩ := hp
                exact ⟨hDec, hmem', hPau, hLen, pv, s', hIP, hRP⟩
      hCD := by
        rintro m snap bOut ⟨hm, hmem, s, hI1, hR1⟩
        exact ⟨⟨qCD, hQLeC,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun _ snap' hmem' hp => ⟨hp.1, le_rfl, hmem', hp.2⟩)
            (hHCD m snap s bOut hm hI1 hR1 (hb_len_fn bOut) hmem).1⟩,
          hQCD m snap s bOut hm hI1 hR1,
          hWCD m snap s bOut hm hI1 hR1,
          hCanCD m snap s bOut hm hI1 hR1⟩
      hRes := by
        rintro gq snap x₂ ⟨hmem, hPau, hLen, pv, s, hIP, hRP⟩
        refine ⟨⟨qRes, hQLeR,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun respBits snap₁ hmem₁ hp => ?_)
            (hHRes snap pv s gq x₂ hPau hLen hIP hRP (hy_len_fn x₂) hmem).1⟩,
          hQRes snap pv s gq x₂ hPau hLen hIP hRP,
          hWRes snap pv s gq x₂ hPau hLen hIP hRP,
          hCanRes snap pv s gq x₂ hPau hLen hIP hRP⟩
        rcases hp with rfl | ⟨hEnc, hLenB, hS1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hEnc, ⟨le_rfl, hmem₁, hS1⟩, hLenB⟩
      hPost := by
        rintro m snap gq ⟨hm_le, hmem, s, hI2, hR2⟩ hLen
        have hm_lt : m < qTot := pred_lt_of_le_w hm_le
        refine ⟨⟨qPostK (bhQueryKind gq), hQLeO gq,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun respBits snap' hmem' hp => ?_)
            (hHPost m snap s gq (bhQueryKind gq) hm_lt hI2 hR2 rfl hLen hmem).1⟩,
          hQPost m snap s gq hm_lt hI2 hR2 hLen,
          hWPost m snap s gq hm_lt hI2 hR2 hLen,
          hCanPost m snap s gq hm_lt hI2 hR2 hLen⟩
        rcases hp with rfl | ⟨hEnc, hDl, hS'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hEnc, ⟨le_of_succ_le_w hm_le, hmem', hS'⟩, hDl⟩
      hFin := by
        rintro m snap bOut x₂ ⟨hm, hmem, s, hI2, hR2⟩
        exact ⟨⟨qFin, hQLeF,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun _ _ _ _ => trivial)
            (hHFin m snap s bOut x₂ hm hI2 hR2 (hb_len_fn bOut) (hy_len_fn x₂) hmem).1⟩,
          hQFin m snap s bOut x₂ hm hI2 hR2,
          hWFin m snap s bOut x₂ hm hI2 hR2,
          hCanFin m snap s bOut x₂ hm hI2 hR2⟩ }
  exact ⟨hCountChain, hChainFlat, ⟨hPack⟩, hHonestPause⟩

private theorem compileRed2B_qle6_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) I)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (rc : RedCode2) (b₁ b₂ : ℕ)
    (hb₁ : 122 * 1690 ≤ b₁) (hb₂ : 122 * 1690 ≤ b₂) :
    let a₁ := phaseFuel 35 rc.pre Rp.handlePre
    let a₂ := phaseFuel 35 rc.post Rp.handlePost
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let ws := prefixWire S ℓ Pt
    let qPreK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp.handlePre.cost else min Rp.handlePre.cost (122 * 1690)
    let qPostK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp.handlePost.cost else min Rp.handlePost.cost (122 * 1690)
    Rp.init.cost ≤ R.tInit ∧
    (∀ gq : (BhG S ℓ).Domain, qPreK (bhQueryKind gq) ≤ stepFuel w R.tPre R.tPreK ws.game gq) ∧
    Rp.chDone.cost ≤ R.tCD ∧
    Rp.resume.cost ≤ R.tRes ∧
    (∀ gq : (BhG S ℓ).Domain, qPostK (bhQueryKind gq) ≤ stepFuel w R.tPost R.tPostK ws.game gq) ∧
    Rp.finish.cost ≤ R.tFin := by
  intro a₁ a₂ R ws qPreK qPostK
  have hCostLe : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) I Γ u), c.cost ≤ phaseFuel 35 pc c := by
    intro Γ u pc c; unfold phaseFuel; omega
  have hA1 : Rp.handlePre.cost ≤ a₁ := hCostLe rc.pre Rp.handlePre
  have hA2 : Rp.handlePost.cost ≤ a₂ := hCostLe rc.post Rp.handlePost
  have hKind01 : ∀ t : (BhG S ℓ).Domain, bhQueryKind t = 0 ∨ bhQueryKind t = 1 := by
    rintro ((kq | _) | _)
    · cases kq with
      | roQuery _ => exact Or.inr rfl
      | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  refine ⟨hCostLe rc.init Rp.init, fun gq => ?_, hCostLe rc.cd Rp.chDone,
    hCostLe rc.res Rp.resume, fun gq => ?_, hCostLe rc.fin Rp.finish⟩
  · rcases hKind01 gq with hk0 | hk1
    · have hgk : ws.game.kind gq = 0 := by change (bhQueryKind gq).val = 0; rw [hk0]; rfl
      have hq0 : qPreK (bhQueryKind gq) = Rp.handlePre.cost := by dsimp only [qPreK]; rw [hk0]; rfl
      rw [hq0]; unfold stepFuel
      change Rp.handlePre.cost ≤ min a₁ ([a₁, b₁].getD (ws.game.kind gq) a₁ +
        MainSecurity.runnerIOK * ((ws.game.encQ gq).length / w + 1))
      rw [hgk]; simp only [List.getD_cons_zero]
      exact Nat.le_min.mpr ⟨hA1, hA1.trans (Nat.le_add_right _ _)⟩
    · have hgk : ws.game.kind gq = 1 := by change (bhQueryKind gq).val = 1; rw [hk1]; rfl
      have hq1 : qPreK (bhQueryKind gq) = min Rp.handlePre.cost (122 * 1690) := by
        dsimp only [qPreK]; rw [hk1]; rfl
      rw [hq1]; unfold stepFuel
      change min Rp.handlePre.cost (122 * 1690) ≤ min a₁ ([a₁, b₁].getD (ws.game.kind gq) a₁ +
        MainSecurity.runnerIOK * ((ws.game.encQ gq).length / w + 1))
      rw [hgk]; simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hA1,
        (Nat.min_le_right _ _).trans (hb₁.trans (Nat.le_add_right _ _))⟩
  · rcases hKind01 gq with hk0 | hk1
    · have hgk : ws.game.kind gq = 0 := by change (bhQueryKind gq).val = 0; rw [hk0]; rfl
      have hq0 : qPostK (bhQueryKind gq) = Rp.handlePost.cost := by dsimp only [qPostK]; rw [hk0]; rfl
      rw [hq0]; unfold stepFuel
      change Rp.handlePost.cost ≤ min a₂ ([a₂, b₂].getD (ws.game.kind gq) a₂ +
        MainSecurity.runnerIOK * ((ws.game.encQ gq).length / w + 1))
      rw [hgk]; simp only [List.getD_cons_zero]
      exact Nat.le_min.mpr ⟨hA2, hA2.trans (Nat.le_add_right _ _)⟩
    · have hgk : ws.game.kind gq = 1 := by change (bhQueryKind gq).val = 1; rw [hk1]; rfl
      have hq1 : qPostK (bhQueryKind gq) = min Rp.handlePost.cost (122 * 1690) := by
        dsimp only [qPostK]; rw [hk1]; rfl
      rw [hq1]; unfold stepFuel
      change min Rp.handlePost.cost (122 * 1690) ≤ min a₂ ([a₂, b₂].getD (ws.game.kind gq) a₂ +
        MainSecurity.runnerIOK * ((ws.game.encQ gq).length / w + 1))
      rw [hgk]; simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hA2,
        (Nat.min_le_right _ _).trans (hb₂.trans (Nat.le_add_right _ _))⟩

private theorem guardedRC2_desc50_and_layout_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (xP xO xF a₁ b₁ a₂ b₂ : ℕ) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w hw0 b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let sc := prefixSampCode ℓ Pt MP_args w hw0
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let FB := compNatFB nIO
    let HB := compNatHB nIO
    R.descBits ≤ 2 ^ 50 ∧
    (compReq E EC Rp'.init ≤ rc.init.room ∧ compReq E EC Rp'.handlePre ≤ rc.pre.room ∧
      compReq E EC Rp'.chDone ≤ rc.cd.room ∧ compReq E EC Rp'.resume ≤ rc.res.room ∧
      compReq E EC Rp'.handlePost ≤ rc.post.room ∧ compReq E EC Rp'.finish ≤ rc.fin.room) ∧
    (LayoutOK FB HB 3 (compReq E EC Rp'.init) ∧ LayoutOK FB HB 3 (compReq E EC Rp'.handlePre) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.chDone) ∧ LayoutOK FB HB 4 (compReq E EC Rp'.resume) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.handlePost) ∧ LayoutOK FB HB 3 (compReq E EC Rp'.finish)) := by
  intro hw0 nIO twoOps qcs qDR qInst Rp' E sc EC rc R FB HB
  have hw4 : 4 ≤ w := hwFour hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hℓ : 9 * ℓ + 2 ≤ 2 ^ 193 := nine_ell_le_of_ramWidthOK hw192 hW
  have h8ℓ : 8 * ℓ ≤ 2 ^ 193 := by clear_value rc R; omega
  have hio193 := (fits_and_succ_le_193_of_ramWidthOK hWin hW).2
  obtain ⟨hFitsIO, _, _⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  obtain ⟨hFB, hHB⟩ := fb_hb_le_193_w hWin hFitsIO
  obtain ⟨hER, hEL8, hEW⟩ := compFullEMF_extBounds_193 ℓ Pt w hw64 hw192 hℓ (extraTblOfTwoOps twoOps)
    (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)
  have hEL : ExtLSize 16384 E := hEL8.mono (by decide)
  have hCapW : wordCap w ≤ 2 ^ 193 := by
    clear_value rc R; unfold wordCap
    have h1 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    have h2 : (2 : ℕ) ^ 192 ≤ 2 ^ 193 := by norm_num
    omega
  have hscW : SampW (2 ^ 193) sc := atomicSampCodeR_W hw0 (by norm_num) hCapW (by norm_num) rfl
  have hscL : SampL 16384 sc := atomicSampCodeR_L (by clear_value rc R; omega) (by decide) rfl
  have hscR : SampR 7 sc := atomicSampCodeR_R hw0 (by decide) rfl
  have hqcW : QueryW (2 ^ 193) qcs.qc :=
    qcs.qc_w (2 ^ 193) (by norm_num) (hw192.trans (by norm_num)) hio193 (by clear_value rc R; omega)
  have hqcL : QueryLOn 16384 e2eActiveTag qcs.qc := queryLOn_of_queryL (by decide) qcs.qc_l
  have hAct : RedQueriesIn2 e2eActiveTag Rp' :=
    haltedPurePrefixRed2Guarded_queriesIn_active S ℓ MP_args qep w hw0 b qStart qDR qInst k
  obtain ⟨hSz, hNodes⟩ :=
    haltedPurePrefixRed2Guarded_tight_size_and_nodes_le_for_w S ℓ MP_args qep w nIO hWin b qStart qs hk hW Rp' rfl
  obtain ⟨hCaps, hDst, hRoom, hLay⟩ := compNatRC2SaveQ_pccaps_room_layout_w hw4 hw192 h8ℓ
    E sc qcs.qc hEL hscL hqcL
    (fun c0 => compReq_concreteExtCodeC_le_nodes E sc qcs.qc (le_refl 7) hER hscR qcs.qc_r c0)
    Rp' hAct hSz hNodes hFB hHB 0 xP 250000 0 xO xF
    (compNatTDI w) compNatTSI (guardedTDS w nIO) (guardedTSP nIO)
    (compNatTDC w) compNatTSC (compNatTDR w) guardedTSR
    (guardedTDS w nIO) (guardedTSO nIO) (compNatTDF w) compNatTSF EC rfl rc rfl
  exact ⟨(pccaps2_descBits_le_two_pow_50 (B := 35) E sc qcs.qc Rp' rc [a₁, b₁] [a₂, b₂] hw192
    hEW hEL hER hscW hscL hscR hqcW hqcL qcs.qc_r hAct
    hCaps.1 hCaps.2.1 hCaps.2.2.1 hCaps.2.2.2.1 hCaps.2.2.2.2.1 hCaps.2.2.2.2.2
    hDst.1 hDst.2.1 hDst.2.2.1 hDst.2.2.2.1 hDst.2.2.2.2.1 hDst.2.2.2.2.2
    (by decide) (le_refl 16384) (by decide) (le_refl 190000)
    hNodes (le_refl 108000000) hSz (le_refl 108000000)).1, hRoom, hLay⟩

abbrev PrefixTrackATightFam (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Type _ :=
  ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
        SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
        (hP : CryptoWellFormedPrimitivesδ P)
        (hSpqr : SpqrOutBounded P),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
      ∀ k < qStart,
        PrefixTrackATightObligations S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          hLaw hPtW hP hSpqr b qStart qs k

abbrev PrefixTrackABTight {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (hTrackA : PrefixTrackATightFam Pt S ℓ) : Prop :=
  ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
        (hS : SetupFits32 S)
        (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
        (hP : CryptoWellFormedPrimitivesδ P)
        (hSpqr : SpqrOutBounded P)
        (hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
        (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (w n : ℕ) (hWin : RAMWordWindow w)
        (hnMin : modelWireMin ≤ n)
        (hW : RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n))
        (k : ℕ) (hk : k < qStart),
        let tr := hTrackA hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess
          b qStart qs hqs w n hWin hnMin hW k hk
        tr.B_orig ≤ 22000 ∧ tr.cXF ≤ 2000

abbrev PrefixTrackADescTight (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (P_desc : TwoStageRAMTransducer → Prop) : Prop :=
  ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
        (_hS : SetupFits32 S)
        (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
        (hP : CryptoWellFormedPrimitivesδ P)
        (hSpqr : SpqrOutBounded P)
        (_hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
        (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (w n : ℕ) (hWin : RAMWordWindow w)
        (_hW : RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n))
        (k : ℕ) (_hk : k < qStart)
        (xP xO xF a₁ b₁ a₂ b₂ : ℕ),
        let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
        let twoOps := compTwoOpsInst ℓ Pt w hWin
        let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
        let qDR := ∑ i ∈ Finset.range qStart, qs i
        let qInst := Finset.sup (Finset.range qStart) qs
        let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
        let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
        let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
          (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
        let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
        let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
        R.descBits ≤ 2 ^ 50 ∧ P_desc R

private theorem encode_bh_range_le_of_shortAnsAt_w {S : Setup} {ℓ : ℕ}
    {ansB : (BhG S ℓ).Domain → ℕ} (t : (BhG S ℓ).Domain)
    (a : (BhG S ℓ).Range t) (h : ShortAnsAt (BhG S ℓ) ansB t a) :
    letI : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    (BitCodec.encode a).length ≤ ansB t := by
  have hSig : BitCodec.encode (⟨t, a⟩ : Σ q', (BhG S ℓ).Range q') =
      BitCodec.encode t ++ @BitCodec.encode _ (OracleRangeCodec.codec t) a := by
    rcases t with (kq | sq) | ⟨i, (((_ | _) | _) | _) | _⟩
    · rfl
    · rfl
    all_goals (simp only [BitCodec.encode, List.cons_append, List.append_assoc]; try rfl)
  unfold ShortAnsAt at h
  rw [hSig, List.length_append] at h
  omega

private theorem natToBits_len_le_w : ∀ (k m : ℕ), m < 2 ^ k → (_root_.MainSecurity.natToBits m).length ≤ k
  | 0, m, hm => by
      have hm0 : m = 0 := by simp at hm; exact hm
      subst hm0; simp [_root_.MainSecurity.natToBits]
  | _ + 1, 0, _ => by simp [_root_.MainSecurity.natToBits]
  | k + 1, m + 1, hm => by
      rw [_root_.MainSecurity.natToBits]; simp only [List.length_cons]
      have ih := natToBits_len_le_w k ((m + 1) / 2) (by rw [Nat.pow_succ] at hm; omega)
      omega

private theorem flatMap_two_len_w {α : Type} (f : α → Bool) :
    ∀ bs : List α, (bs.flatMap fun b => [true, f b]).length = 2 * bs.length
  | [] => rfl
  | _ :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        flatMap_two_len_w f xs]
      omega

private theorem encode_nat_len_le_w {k m : ℕ} (hm : m < 2 ^ k) :
    (BitCodec.encode m).length ≤ 2 * k + 2 := by
  change (((_root_.MainSecurity.natToBits m).flatMap fun b => [true, b]) ++ [false, false]).length ≤ _
  rw [List.length_append, flatMap_two_len_w]
  have := natToBits_len_le_w k m hm
  simp only [List.length_cons, List.length_nil]
  omega

private theorem flatMap_encode_bv8_len_w :
    ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length
  | [] => rfl
  | b :: bs => by
      simp only [List.flatMap_cons, List.length_append, flatMap_encode_bv8_len_w bs,
        List.length_cons]
      have hb : (BitCodec.encode b).length = 8 := List.length_ofFn
      omega

private theorem encode_plain_len_w {ℓ : ℕ} (m : CryptoGames.CBC.Plain ℓ) :
    (BitCodec.encode m).length = 8 * ℓ := by
  change (m.toList.flatMap BitCodec.encode).length = 8 * ℓ
  rw [flatMap_encode_bv8_len_w, m.toList_length]

private theorem encode_rdec_dlIj_le_of_valFitsW {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (t : (BhG S ℓ).Domain) (ht : isBhDlOrIj t)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hFit : ValFitsW w (aEnc ℓ Pt) (e2eTargetGameCodecSat S ℓ Pt w).R r) :
    letI : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    (BitCodec.encode ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)).length ≤ 8 * ℓ + 1024 := by
  let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hOpt : ∀ (rr? : (Ty.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))).denote),
      ValFitsW w (aEnc ℓ Pt) (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))) rr? →
      (BitCodec.encode (rr?.map (_root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := Pt)))).length ≤
        8 * ℓ + 1024 := by
    intro rr? hrr
    rcases rr? with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
    · change ([false] : List Bool).length ≤ _; simp
    · change ([true, false] : List Bool).length ≤ _; simp
    · obtain ⟨hep, hidx, _⟩ := hrr
      have lep : (BitCodec.encode ep).length ≤ 2 * 192 + 2 :=
        encode_nat_len_le_w (lt_of_lt_of_le hep h2pow)
      have lidx : (BitCodec.encode idx).length ≤ 2 * 192 + 2 :=
        encode_nat_len_le_w (lt_of_lt_of_le hidx h2pow)
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        simp only [List.length_cons, List.length_append, encode_plain_len_w m]
        omega
  rcases t with (kq | cq) | ⟨sid, (((tr | ch) | dl) | ij) | cr⟩
  · exact False.elim ht
  · exact False.elim ht
  · exact False.elim ht
  · exact False.elim ht
  · rcases r with rl | sr
    · change ([false] : List Bool).length ≤ _; simp
    · exact hOpt sr.2.1 hFit.2.1
  · rcases r with rl | sr
    · change ([false] : List Bool).length ≤ _; simp
    · exact hOpt sr.2.1 hFit.2.1
  · exact False.elim ht

private theorem envFitsW_of_desSerOKG_w {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel) :
    EnvFitsW w enc ρ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFP, _, _⟩ := h
  exact hFP.2.2.2.2.2.2

set_option maxHeartbeats 600000 in
/-- Generic `#67` B2b word-slack + flat-link closer core parameterized by the compiled transducer
description predicate `P_desc : TwoStageRAMTransducer → Prop`. -/
private theorem compiledHaltedPrefixFlatGen_of_trackATight {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P_desc : TwoStageRAMTransducer → Prop) (S : Setup) (ℓ : ℕ)
    (hTrackA : PrefixTrackATightFam Pt S ℓ)
    (hB_tight : PrefixTrackABTight hTrackA)
    (hDescTight : PrefixTrackADescTight Pt S ℓ P_desc) :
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
          R.descBits ≤ 2 ^ 50 ∧
          P_desc R ∧
          R.r ≤ 252 ∧
          c_R1 ≤ 2 * c_min ∧
          c_R2 ≤ 2 * c_min ∧
          PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
            W_R_exec R ∧
          PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
            (2 * c_min) R ∧
          (∃ (S_R T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
            S_R ≤
              2 * (modelRAMTime S ℓ qep b qStart qs nIO +
                modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
            2 * T_unif +
              16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
                qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
              3 * modelRAMTime S ℓ qep b qStart qs nIO +
                2 ^ 17 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ∧
            2 * T_split +
              16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
                counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
              3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO +
                2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
            2 * min T_unif T_split +
              16 * min
                (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
                  qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
                (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
                  counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
              600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
              4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
            2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
              4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
            R.tPre ≤ T_unif ∧
            R.tPost ≤ T_unif ∧
            RAMTwoStageTotalTime R qTot T_unif ∧
            RAMKindBudget2 R w nIO 2 counts T_split ∧
            RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
              qInit qCD qRes qFin qPreK qPostK nIO nIO
              S_R ansChal ansChal (fun _ => True)
              (fun _ bs => bs.head? = some false)
              (fun rawLen bs =>
                match bs with
                | false :: _ => True
                | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq) ∧
            RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
              qInit qCD qRes qFin qPreK qPostK nIO nIO
              S_R ansChal ansChal (fun _ => True)
              (flatPrefixQBufOK1 Pt ℓ) (flatPrefixQBufOK2 Pt ℓ nIO) ∧
            Nonempty (PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec counts R)) ∧
          RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
            (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
            (fun _ => True) (fun _ _ => True)
            (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
          PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R ∧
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
                    (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip)) := by
  intro hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs
    w n hWin hnMin nAns nIO hW qDR qInst qTot counts c c_min MP_args ansChal Re k hk
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := (ptWidth_eq_and_le hPtWidth).2.2
  have hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt := (ptWidth_eq_and_le hPtWidth).1
  let hw0 : 0 < w := hwPos hWin
  let hw4 : 4 ≤ w := hwFour hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
  let trA := hTrackA hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess
    b qStart qs hqs w n hWin hnMin hW k hk
  obtain ⟨hB_orig_22k, hcXF_2k⟩ := hB_tight hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh
    hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW k hk
  let trP := trA.props
  obtain ⟨Rp', hRpEq⟩ : ∃ Rp',
      Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w hw0 b qStart qDR qInst k := ⟨_, rfl⟩
  obtain ⟨MO, hMO⟩ : ∃ MO,
      MO = max ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
          MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
          (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
          MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
          (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePost.cost := ⟨_, rfl⟩
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let ws := prefixWire S ℓ Pt
  let extraTbl := extraTblOfTwoOps twoOps
  let E := compFullEMF ℓ Pt w extraTbl
  let sc := prefixSampCode ℓ Pt MP_args w hw0
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qcs.qc
  let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let xPO := trA.B_orig * MO + 486 * (nIO + 1)
  let xF := trA.cXF * min c_K c
  let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xPO xPO xF
  let a₁ := phaseFuel 35 rc.pre Rp'.handlePre
  let a₂ := phaseFuel 35 rc.post Rp'.handlePost
  let b₁ := rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1
  let b₂ := rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1
  let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
  let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
    modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  let T_unif_tight := 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
  let T_split_tight := 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
  let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
    3906 + xF / 64
  let qInit := Rp'.init.cost
  let qCD := Rp'.chDone.cost
  let qRes := Rp'.resume.cost
  let qFin := Rp'.finish.cost
  let qPreK : Fin 2 → ℕ := fun i =>
    if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
  let qPostK : Fin 2 → ℕ := fun i =>
    if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
  -- 1. `descBits`, `modelAdviceBudget`, `R.r ≤ 256`
  obtain ⟨hFitsIO, hFitsSR, hHB_MR_lt⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  have hAct : RedQueriesIn2 e2eActiveTag Rp' := by
    rw [hRpEq]
    exact haltedPurePrefixRed2Guarded_queriesIn_active S ℓ MP_args qep w hw0 b qStart qDR qInst k
  have hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp' := by
    rw [hRpEq]
    exact haltedPurePrefixRed2Guarded_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hk hW
  obtain ⟨_, hRoom, hLay⟩ := by
    have hG := guardedRC2_desc50_and_layout_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr
      b qStart qs hk hW xPO xPO xF a₁ b₁ a₂ b₂
    dsimp only at hG; rwa [← hRpEq] at hG
  obtain ⟨hDesc50, hAdvB⟩ : R.descBits ≤ 2 ^ 50 ∧ P_desc R := by
    have hD := hDescTight hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess
      b qStart qs w n hWin hW k hk xPO xPO xF a₁ b₁ a₂ b₂
    change (withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]).descBits ≤ 2 ^ 50 ∧
      P_desc (withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂])
    dsimp only [rc]
    rw [hRpEq]
    exact hD
  have hrLe : R.r ≤ 252 := by change numRegs ≤ 252; decide
  -- 2. Tightened `T_unif_tight` & `T_split_tight` budgets + `4 * ramTime c_min` slack
  have hn268 : 268435456 ≤ nIO := two_pow_28_val_le_sessionIOBound_w ℓ qep n
  have hq1 : 1 ≤ qTot := qStart_pos_qTot_w b qStart qDR hk
  obtain ⟨⟨hB_65k, hCostL_U, hqMO, hCostO_K, hxMaxP, hxMaxO⟩,
      hPreLe, hPostLe, hTotTime, hKB2, h3Unif, h3Split, hSlack4⟩ :=
    prefixWords_budgets_only_at_w S ℓ MP_args trA.B_orig trA.cXF hB_orig_22k hcXF_2k
      qep w n hWin b qStart qs hk twoOps qcs Rp' hRpEq MO hMO E EC rc rfl a₁ b₁ a₂ b₂
      rfl rfl rfl rfl
  have hSlack4_split :
      2 * T_split_tight + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
        4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := by
    obtain ⟨hcnt0_q, hcnt1_q⟩ := cnt_le_qTot_w b qStart qDR
    have h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w := by
      have hSR_lt : S_R < 2 ^ w := hFitsSR
      have hMR_ge : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
        unfold modelRAMTime ramTime ramQueryIOK
        dsimp only [qDR, qInst, qTot]
        omega
      have h3le : 3 * qTot + 1 ≤ 1024 * ((qTot + 1) * (nIO + 1)) := by
        have h1 : qTot + 1 ≤ (qTot + 1) * (nIO + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos nIO)
        omega
      dsimp only [S_R, qTot] at hSR_lt hMR_ge h3le ⊢
      omega
    have hcK_le : c_K ≤ 2 * c :=
      bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ w hw192 h3q
    exact slack_words_ineq_split_scalar hB_orig_22k hcXF_2k hw192 hn268 hcnt0_q hcnt1_q hqMO
      ((Nat.le_add_right _ _).trans hCostO_K) hcK_le rfl rfl rfl rfl rfl
  -- 3. `CompXB`, `DesSerOK` / `DesSerOKG`, `touched < S_R`, & `phases_halt_of_desSerOK_and_touched_gen`
  let HB := compNatHB nIO
  let FB := compNatFB nIO
  let Δ := bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
  let Δ_tch := bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
  let Inv1 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop :=
    Inv1N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
  let Inv2 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop :=
    Inv2N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
  let InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp'.π.denote → Rp'.σ.denote → Prop :=
    fun t => InvPQT S ℓ w FB HB Δ qTot qTot Pt Rp'.π Rp'.σ t
  have hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt :=
    (congrArg TwoStageCostedReduction.σ hRpEq).trans
      (haltedPurePrefixRed2Guarded_sigma_eq_w S ℓ MP_args qep w hw0 b qStart qDR qInst k)
  have hπ : Rp'.π = .opt .nat :=
    (congrArg TwoStageCostedReduction.π hRpEq).trans
      (haltedPurePrefixRed2Guarded_pi_eq_w S ℓ MP_args qep w hw0 b qStart qDR qInst k)
  let Reach1 : ℕ → Rp'.σ.denote → Prop := fun m s =>
    trA.Reach1 m (cast (congrArg Ty.denote hσ) s)
  let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s =>
    trA.Reach2 m (cast (congrArg Ty.denote hσ) s)
  let ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop := fun t pv s =>
    trA.ReachP t (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s)
  let fP : (BhG S ℓ).Domain → ℕ := fun t => min a₁ (if ws.game.kind t = 0 then a₁ else b₁)
  let fO : (BhG S ℓ).Domain → ℕ := fun t => min a₂ (if ws.game.kind t = 0 then a₂ else b₂)
  let XI := exactX qcs.A E EC Rp'.init
  let XS₁ := exactX qcs.A E EC Rp'.handlePre
  let XC := exactX qcs.A E EC Rp'.chDone
  let XR := exactX qcs.A E EC Rp'.resume
  let XS₂ := exactX qcs.A E EC Rp'.handlePost
  let XF := exactX qcs.A E EC Rp'.finish
  have hAFin := prefixLiftAnsPred_active_finite (capM := 9 * ℓ + 2 ^ 23) (capS := nIO) hLaw
    MP_args hw0
  have hXBI : CompXB qcs.A E EC Rp'.init XI := compXB_exactX_on qcs.A E EC hAFin _ hAct.init
  have hXBP : CompXB qcs.A E EC Rp'.handlePre XS₁ :=
    compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePre
  have hXBC : CompXB qcs.A E EC Rp'.chDone XC := compXB_exactX_on qcs.A E EC hAFin _ hAct.chDone
  have hXBR : CompXB qcs.A E EC Rp'.resume XR := compXB_exactX_on qcs.A E EC hAFin _ hAct.resume
  have hXBO : CompXB qcs.A E EC Rp'.handlePost XS₂ :=
    compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePost
  have hXBF : CompXB qcs.A E EC Rp'.finish XF := compXB_exactX_on qcs.A E EC hAFin _ hAct.finish
  obtain ⟨hXI_0, hXC_le, hXR_0⟩ :=
    guarded_init_cd_res_exactX_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr
      b qStart qDR qInst k E rfl EC rfl Rp' hRpEq
  obtain ⟨hInitCost, hCdCost, hResCost⟩ :=
    haltedPurePrefixRed2Guarded_init_cd_res_cost_le_for_w S ℓ MP_args qep w hw0 b qStart qDR qInst k
      Rp' hRpEq
  obtain ⟨hRoCost_rp, hRoX_rp⟩ :=
    guarded_roQuery_cost_and_x_for_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr
      b qStart qDR qInst k E rfl EC rfl Rp' hRpEq
  obtain ⟨hReach_rp, ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩,
      hPrePauseA, hPreAnsA, hResAnsA, hPostSerA, hPostResp_rp⟩ :=
    guarded_props_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k hW
      trA.Reach1 trA.ReachP trA.Reach2 trA.B_orig trA.cXF trP Rp' hσ hπ hRpEq
  have hFinX_rp :=
    guarded_exactX_fin_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      trA.Reach1 trA.ReachP trA.Reach2 trA.B_orig trA.cXF trP E rfl EC rfl Rp' hσ hRpEq
  have hPreOn_rp :=
    guarded_exactX_pre_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      trA.Reach1 trA.ReachP trA.Reach2 trA.B_orig trA.cXF trP E rfl EC rfl Rp' hσ hπ hRpEq MO hMO
  have hPostOn_rp :=
    guarded_exactX_post_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      trA.Reach1 trA.ReachP trA.Reach2 trA.B_orig trA.cXF trP E rfl EC rfl Rp' hσ hRpEq MO hMO
  have hHB_lt : HB < S_R := lt_of_le_of_lt (Nat.le_add_right _ _) hHB_MR_lt
  have hHB_le : HB ≤ S_R := Nat.le_of_lt hHB_lt
  obtain ⟨hDeltaLe, hHmax_le, hFin_le⟩ := guardedRC2_sR_bounds_scalar_w trA.B_orig trA.cXF w nIO
    qTot (counts 0) c c_K (max Rp'.handlePre.cost Rp'.handlePost.cost) Rp'.finish.cost MO
    hw192 hn268 hq1 (qStart_pos_cnt0_w b qStart qDR hk) hB_65k
    ((red2_totalCost_bounds_w Rp' qTot).1.trans hCostL_U) hqMO
    ((Nat.le_add_right _ _).trans hCostO_K)
    rfl (Nat.mul_le_mul_left trA.cXF (Nat.min_le_left _ _)) rfl rfl le_rfl
  have hq2 : qTot + qTot + 1 = 2 * qTot + 1 := qTot_add_qTot_add_one_w qTot
  have hB_i : Hmax HB Δ_tch (2 * qTot + 1) + compNatTSI ≤ S_R :=
    (Nat.add_le_add_left (le_max_left _ _) _).trans hHmax_le
  have hB_c : Hmax HB Δ_tch (qTot + qTot + 1) + compNatTSC ≤ S_R := by
    rw [hq2]
    exact (Nat.add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _).trans hHmax_le
  have hB_r : Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSR ≤ S_R := by
    rw [hq2]
    exact (Nat.add_le_add_left ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) _).trans hHmax_le
  have hB_p : Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSP nIO ≤ S_R := by
    rw [hq2]
    exact (Nat.add_le_add_left ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_le
  have hB_o : Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSO nIO ≤ S_R := by
    rw [hq2]
    exact (Nat.add_le_add_left ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_le
  have hHmax_mono : ∀ tS, NatWidthOK w HB Δ_tch (qTot + qTot + 1) tS →
      NatWidthOK w HB Δ (qTot + qTot + 1) tS := fun tS h =>
    ⟨hw0, fits_mono_w h.2 (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDeltaLe) _) _)⟩
  have hW_i : NatWidthOK w HB Δ (2 * qTot + 1) compNatTSI :=
    ⟨hw0, fits_mono_w hFitsSR ((Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDeltaLe) _) _).trans hB_i)⟩
  have hW_c : NatWidthOK w HB Δ (qTot + qTot + 1) compNatTSC :=
    hHmax_mono _ ⟨hw0, fits_mono_w hFitsSR hB_c⟩
  have hW_r : NatWidthOK w HB Δ (qTot + qTot + 1) guardedTSR :=
    hHmax_mono _ ⟨hw0, fits_mono_w hFitsSR hB_r⟩
  have hW_p : NatWidthOK w HB Δ (qTot + qTot + 1) (guardedTSP nIO) :=
    hHmax_mono _ ⟨hw0, fits_mono_w hFitsSR hB_p⟩
  have hW_o : NatWidthOK w HB Δ (qTot + qTot + 1) (guardedTSO nIO) :=
    hHmax_mono _ ⟨hw0, fits_mono_w hFitsSR hB_o⟩
  have hTwoOKT := extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35
  have hE_okT := compFullEMF_twoOps_extOKOnT_cap_aEnc (B := 35) ℓ Pt hw64 (by decide)
    RAMMacros.none twoOps hTwoOKT
  have hnAns_le : nAns ≤ nIO := sessionGameAnsBound_le_sessionIOBound_w ℓ qep n
  have hnAns_pos : 1 ≤ nAns := one_le_sessionGameAnsBound_w ℓ qep n
  have hEC_okT := prefixLiftExtCodeC_extOKCHaltOn (nAns := nAns) (nIO := nIO) MP_args hWin
    RAMMacros.none E hLaw hPtWidth hnAns_le
  have hw35 : 23 * w + 30 ≤ 128 * 35 := twentyThree_w_add_30_le_w hw192
  let P_wire := prefixLiftWireShortAns ℓ Pt MP_args w hw0 nAns
  have hgI := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBI hOps.1 hAct.init
  have hgP := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBP hOps.2.1
    hAct.handlePre
  have hgC := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBC hOps.2.2.1
    hAct.chDone
  have hgR := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBR hOps.2.2.2.1
    hAct.resume
  have hgO := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBO hOps.2.2.2.2.1
    hAct.handlePost
  have hgF := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBF hOps.2.2.2.2.2
    hAct.finish
  have hKind01 := @bhQueryKind_eq_zero_or_roQuery S ℓ
  have hXS1_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      XS₁ (.cons s (.cons (Cd.qenc t) .nil)) ≤ xPO := by
    intro m t s ht hm hR1
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · exact hPreOn_rp m t s ht hk0 hm hR1
    · exact roQuery_exactX_le_xPO_w (hRoX_rp s sec).1 ht hw192 hn268 rfl
  have hXS2_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      XS₂ (.cons s (.cons (Cd.qenc t) .nil)) ≤ xPO := by
    intro m t s ht hm hR2
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · exact hPostOn_rp m t s ht hk0 hm hR2
    · exact roQuery_exactX_le_xPO_w (hRoX_rp s sec).2 ht hw192 hn268 rfl
  have hfP_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t := by
    intro m t s ht hm hR1
    have ha1_ge : rc.pre.tPre + (35 * compCostAtL Rp'.handlePre
        (.cons s (.cons (Cd.qenc t) .nil)) + XS₁ (.cons s (.cons (Cd.qenc t) .nil))) +
        rc.pre.tSuf + 1 ≤ a₁ :=
      online_fuel_le_a_w (compCostAtL_le_cost Rp'.handlePre _) (hXS1_le m t s ht hm hR1) hxMaxP rfl
    dsimp only [fP]
    refine le_min ha1_ge ?_
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · have hgk : ws.game.kind t = 0 := by change (bhQueryKind t).val = 0; rw [hk0]; rfl
      rw [hgk]; simp only [↓reduceIte]; exact ha1_ge
    · have hgk : ws.game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
      rw [hgk]; simp only [Nat.one_ne_zero, ↓reduceIte]
      exact roQuery_fuel_le_b_w (hRoCost_rp s sec).1 (hRoX_rp s sec).1 ht rfl
  have hfO_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      rc.post.tPre + (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t := by
    intro m t s ht hm hR2
    have ha2_ge : rc.post.tPre + (35 * compCostAtL Rp'.handlePost
        (.cons s (.cons (Cd.qenc t) .nil)) + XS₂ (.cons s (.cons (Cd.qenc t) .nil))) +
        rc.post.tSuf + 1 ≤ a₂ :=
      online_fuel_le_a_w (compCostAtL_le_cost Rp'.handlePost _) (hXS2_le m t s ht hm hR2) hxMaxO rfl
    dsimp only [fO]
    refine le_min ha2_ge ?_
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · have hgk : ws.game.kind t = 0 := by change (bhQueryKind t).val = 0; rw [hk0]; rfl
      rw [hgk]; simp only [↓reduceIte]; exact ha2_ge
    · have hgk : ws.game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
      rw [hgk]; simp only [Nat.one_ne_zero, ↓reduceIte]
      exact roQuery_fuel_le_b_w (hRoCost_rp s sec).2 (hRoX_rp s sec).2 ht rfl
  have hResSerA : ∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP_args w hw0) qcs.A
        (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (Cd.qenc t, v.1) + 5) ≤ guardedTSR := by
    intro t pv s y hpau hRP v hv
    obtain ⟨sid, rfl⟩ := hpau
    exact respPair_time_le_of_shortAnsAt_inl_w _ ⟨.inr sid, rfl⟩ v.1
      (hResAnsA _ pv s y ⟨sid, rfl⟩ hRP v hv).1
  have hDeltaI : compNatTDI w + (35 * Rp'.init.cost + 0) ≤ Δ :=
    delta_init_le_w hw192 hInitCost le_rfl rfl
  have hDeltaI_tch : compNatTDI w + (35 * Rp'.init.cost + XI (.cons () .nil)) ≤ Δ_tch :=
    delta_init_le_w hw192 hInitCost hXI_0 rfl
  have hDeltaC : compNatTDC w + (35 * Rp'.chDone.cost + 250000) ≤ Δ :=
    delta_cd_le_w hw192 hCdCost rfl
  have hDeltaR : compNatTDR w + (35 * Rp'.resume.cost + 0) ≤ Δ :=
    delta_res_le_w hw192 hResCost rfl
  have hTSP_37250 : 37250 ≤ guardedTSP nIO := tsp_ge_37250_w nIO
  have hb_len_fn : ∀ bOut : Bool, (ws.cAOut.encode bOut).length ≤ nIO :=
    fun bOut => len_le_sessionIOBound_w (by cases bOut <;> exact Nat.le_succ 1) ℓ qep n
  have hy_len_fn : ∀ y : Bool, (ws.cIn₂.encode y).length ≤ nIO :=
    fun y => len_le_sessionIOBound_w (by cases y <;> exact Nat.le_succ 1) ℓ qep n
  have hby_len_fn : ∀ bOut y : Bool, (ws.cAOut.encode bOut ++ ws.cIn₂.encode y).length ≤ nIO :=
    fun bOut y => len_le_sessionIOBound_w (by cases bOut <;> cases y <;> exact le_rfl) ℓ qep n
  have hDS_init_a : DesSerOK (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (aEnc ℓ Pt)
      rc.init (compilePhase w E EC rc.init Rp'.init) (compLen E EC Rp'.init)
      (35 * Rp'.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ())
      (.prod .unit Rp'.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) := by
    have hW_i' : NatWidthOK w HB Δ (qTot + qTot + 1) compNatTSI := by rw [hq2]; exact hW_i
    exact compInit_dsInit (I := prefixLiftIface ℓ Pt MP_args w hw0) (σ := Rp'.σ)
      hw0 RAMMacros.none FB HB 3 (compReq E EC Rp'.init) Δ (qTot + qTot + 1) 0
      (compLen E EC Rp'.init) (35 * Rp'.init.cost + 0) (compNatTDI w) compNatTSI
      (compileComp w E EC Rp'.init rc.init.offs rc.init.dst rc.init.pre.length)
      (hgI.1 _ _ _) ws.cIn₁ ws.cAIn rfl rfl hW_i' hLay.1 hDeltaI le_rfl (by decide)
  have hDS_init : DesSerOK (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _) rc.init (compilePhase w E EC rc.init Rp'.init)
      (compLen E EC Rp'.init) (35 * Rp'.init.cost + rc.init.xMax)
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (.prod .unit Rp'.σ)
      (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) := by
    rw [sEnc_eq_aEnc ℓ Pt]; exact hDS_init_a
  have hDS_pre_strong := fun (m : ℕ) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs)
      (s : Rp'.σ.denote) (ht : (BitCodec.encode t).length ≤ nIO) (hm : m < qTot)
      (hI1 : Inv1 (m + 1) snap s) (hR1 : Reach1 (m + 1) s) =>
    (⟨hfP_le m t s ht hm hR1,
      compPreSaveQ_dsPre_tight_strong_w hw4 RAMMacros.none qcs.A Rp' PausedT
        (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧ BhAnsWordWFSat w S ℓ t' a)
        FB HB 3 (compReq E EC Rp'.handlePre) Δ qTot qTot xPO (compLen E EC Rp'.handlePre)
        (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
        (guardedTDS w nIO) (guardedTSP nIO)
        (compileComp w E EC Rp'.handlePre rc.pre.offs rc.pre.dst rc.pre.pre.length)
        (hgP.1 _ _ _) hm
        (fun r s' hr => ⟨preSum_inl_time_le_guardedTSP_w t r (hPreAnsA m t s ht hm hR1 r s' hr).1,
          hPreAnsA m t s ht hm hR1 r s' hr⟩)
        (fun ctx pv s' hr => hPrePauseA m t s ht hm hR1 ctx pv s' hr)
        hTSP_37250 hW_p hLay.2.1 (by decide)
        (delta_handler_le_w (compCostAtL_le_cost Rp'.handlePre _)
          (le_max_left Rp'.handlePre.cost Rp'.handlePost.cost) (hXS1_le m t s ht hm hR1) rfl)
        hI1 (compNat_inOK hw0 hFitsIO ht)
        (guardedTDS_mono_w ht)⟩ :
      rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧ _)
  have hDS_pre : ∀ m t snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
      Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
        DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.pre
          (compilePhase w E EC rc.pre Rp'.handlePre) (compLen E EC Rp'.handlePre)
          (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRelCanon Rp' t ws.game ws.cCh PausedT
            (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧
              BhAnsWordWFSat w S ℓ t' a) (Inv1 m) (InvP t)) := by
    intro m t snap s ht hm hI1 hR1
    obtain ⟨hfle, hds⟩ := hDS_pre_strong m t snap s ht hm hI1 hR1
    refine ⟨hfle, desSerOKG_mono_gsupp hds fun v _ _ hRel => ?_⟩
    rcases v with ⟨r, s'⟩ | ⟨c0, pv, s'⟩
    · exact hRel
    · obtain ⟨hpau, chBits, hp1, _, _, hdecOut, hIP⟩ := hRel
      exact ⟨hpau, chBits, hp1, hdecOut, hIP⟩
  have hDS_cd_strong : ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s →
      DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.cd (compilePhase w E EC rc.cd Rp'.chDone) (compLen E EC Rp'.chDone)
        (35 * Rp'.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp'.chDone
        (.cons s (.cons bOut .nil)) id
        (fun p ch =>
          (p.1 = BitCodec.encode ch ∧ p.1 ≠ [] ∧ ws.cCh.decode p.1 = some (ch, []) ∧
            ws.cCh.decodeOut p.1 = ch) ∧ Inv2 qTot p.2 s) := by
    intro m snap s bOut hm hI1
    rw [sEnc_eq_aEnc ℓ Pt]
    exact (compCd_dsCD_touched hw0 RAMMacros.none qcs.A FB HB 3 (compReq E EC Rp'.chDone)
      Δ qTot qTot 250000 (compLen E EC Rp'.chDone) (35 * Rp'.chDone.cost + 250000)
      (compNatTDC w) compNatTSC (Hmax HB Δ (qTot + qTot + 1) + compNatTSC)
      (compileComp w E EC Rp'.chDone rc.cd.offs rc.cd.dst rc.cd.pre.length)
      (hgC.1 _ _ _) Rp'.chDone ws.cAOut ws.cCh rfl rfl hm hW_c hLay.2.2.1
      hDeltaC le_rfl (by decide) hI1 (compNat_inOK hw0 hFitsIO (hb_len_fn bOut)) le_rfl).toDesSerOKG
  have hDS_cd : ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.cd (compilePhase w E EC rc.cd Rp'.chDone) (compLen E EC Rp'.chDone)
        (35 * Rp'.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp'.chDone
        (.cons s (.cons bOut .nil)) id
        (fun p ch => ws.cCh.decodeOut p.1 = ch ∧ Inv2 qTot p.2 s) := fun m snap s bOut hm hI1 _ =>
    desSerOKG_mono_gsupp (hDS_cd_strong m snap s bOut hm hI1) fun _ _ _ h => ⟨h.1.2.2.2, h.2⟩
  have hDS_res : ∀ snap pv s t (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO →
      InvP t snap pv s → ReachP t pv s →
      DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.res (compilePhase w E EC rc.res Rp'.resume) (compLen E EC Rp'.resume)
        (35 * Rp'.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) Rp'.resume
        (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
          ws.game.decR t p.1 = q.1 ∧
          (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t q.1 ∧ BhAnsWordWFSat w S ℓ t q.1) ∧
          Inv2 qTot p.2 q.2) := by
    intro snap pv s t y hpau _ hIP hRP
    rw [sEnc_eq_aEnc ℓ Pt]
    have hStr := compResPair_dsRes_strong hw0 RAMMacros.none qcs.A FB HB 4
      (compReq E EC Rp'.resume) Δ qTot qTot 0 (compLen E EC Rp'.resume)
      (35 * Rp'.resume.cost + 0) (compNatTDR w) guardedTSR
      (compileComp w E EC Rp'.resume rc.res.offs rc.res.dst rc.res.pre.length)
      (hgR.1 _ _ _) Rp'.resume ws.cIn₂ rfl
      (hResSerA t pv s y hpau hRP) hW_r hLay.2.2.2.1 (by decide)
      hDeltaR le_rfl hIP (compNat_inOK hw0 hFitsIO (hy_len_fn y))
    refine desSerOKG_mono_gsupp hStr fun v hv pr ⟨⟨hEnc, _, hDec⟩, hI2⟩ => ?_
    exact ⟨hDec.symm ▸ hEnc, hDec, hResAnsA t pv s y hpau hRP v hv, hI2⟩
  have hDS_post : ∀ m t snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
      Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      rc.post.tPre + (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t ∧
        DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.post
          (compilePhase w E EC rc.post Rp'.handlePost) (compLen E EC Rp'.handlePost)
          (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
            ws.game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2) := by
    intro m t snap s ht hm hI2 hR2
    refine ⟨hfO_le m t s ht hm hR2, ?_⟩
    rw [sEnc_eq_aEnc ℓ Pt]
    exact compHandle_dsPost_tight hw4 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.handlePost) Δ qTot qTot xPO (compLen E EC Rp'.handlePost)
      (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
      (guardedTDS w nIO) (guardedTSO nIO)
      (compileComp w E EC Rp'.handlePost rc.post.offs rc.post.dst rc.post.pre.length)
      (hgO.1 _ _ _) Rp'.handlePost hm (hPostSerA m t s ht hm hR2) hW_o hLay.2.2.2.2.1
      (delta_handler_le_w (compCostAtL_le_cost Rp'.handlePost _)
        (le_max_right Rp'.handlePre.cost Rp'.handlePost.cost) (hXS2_le m t s ht hm hR2) rfl)
      hI2 (compNat_inOK hw0 hFitsIO ht) (guardedTDS_mono_w ht)
  have hDS_fin_tch : ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s →
      DesSerOKGT (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (aEnc ℓ Pt) qcs.A rc.fin
        (compilePhase w E EC rc.fin Rp'.finish) (compLen E EC Rp'.finish)
        (35 * Rp'.finish.cost + rc.fin.xMax) snap
        (ws.cAOut.encode bOut ++ ws.cIn₂.encode y) Rp'.finish
        (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => p.1 = BitCodec.encode o ∧ p.1 ≠ [] ∧ ws.cOut.decode p.1 = some (o, []) ∧
          ws.cOut.decodeOut p.1 = o) S_R := by
    intro m snap s bOut y hm hI2
    exact compFin2_dsFin_touched_add hw0 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.finish) Δ qTot qTot xF (compLen E EC Rp'.finish)
      (35 * Rp'.finish.cost + xF) (compNatTDF w) compNatTSF S_R
      (compileComp w E EC Rp'.finish rc.fin.offs rc.fin.dst rc.fin.pre.length)
      (hgF.1 _ _ _) Rp'.finish ws.cAOut ws.cIn₂ ws.cOut rfl rfl rfl hm
      (fits_mono_w hFitsSR hFin_le) hLay.2.2.2.2.2 (by decide) le_rfl (by decide) hI2
      (compNat_inOK hw0 hFitsIO (hby_len_fn bOut y)) hFin_le
  have hTch6 := prefixWords_touched6_at_w S ℓ MP_args qep w n nAns nIO qTot S_R xPO xF Δ Δ_tch
    hWin rfl hnAns_le hLaw hPtWidth hP hSpqr twoOps rfl qcs rfl Rp' hOps hAct E rfl EC rfl rc rfl
    hLay Reach1 Reach2 ReachP XI XS₁ XC XR XS₂ XF
    ⟨hXBI, hXBP, hXBC, hXBR, hXBO, hXBF⟩
    ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩
    (fun hlen => compNat_inOK hw0 hFitsIO hlen) hFitsSR hHB_le hDeltaLe rfl
    hDeltaI_tch hDeltaC hDeltaR hXC_le hXR_0 hFinX_rp hXS1_le hXS2_le
    ⟨hB_i, hB_c, hB_r, hB_p, hB_o, hFin_le⟩
    hPreAnsA hResSerA hPostSerA hb_len_fn hy_len_fn hby_len_fn
  have hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt) P_wire w RAMMacros.none (aEnc ℓ Pt)
      qcs.A 35 e2eActiveTag qcs.qc := by
    exact prefixLiftQueryCode_cleanOn P_wire hLaw hPtEq hw4
      (fun g x y _ hSh => prefixLiftShortAns_of_wireShortAns MP_args hw0 hnAns_le g x y hSh)
  have hqc_canon := fun (Q : ∀ g : (prefixLiftIface ℓ Pt MP_args w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP_args w hw0).dom g).denote → Prop) =>
    prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps ℓ Pt) (capM := 9 * ℓ + 2 ^ 23)
      (capS := nIO) (B := 35) P_wire Q (prefixLiftExactBuf MP_args hw0 Q)
      hLaw hPtEq hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩)
      (fun o => qfree_rrGuardBlk w nIO o)
  have hPow8 : QueriesIn (@isPow8Tag ℓ Pt _ MP_args w hw0) Rp'.init ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP_args w hw0) Rp'.chDone ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP_args w hw0) Rp'.resume ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP_args w hw0) Rp'.finish := by
    exact haltedPurePrefixRed2Guarded_queriesIn_isPow8Tag_for_w S ℓ MP_args qep w hw0 b qStart
      qDR qInst k Rp' hRpEq
  have hqCaps_gen : Rp'.init.cost ≤ qInit ∧ Rp'.chDone.cost ≤ qCD ∧ Rp'.resume.cost ≤ qRes ∧
      Rp'.finish.cost ≤ qFin ∧
      (∀ (s : Rp'.σ.denote) (t : (BhG S ℓ).Domain) (ki : Fin 2),
        ws.game.kind t = ki.val →
        compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤ qPreK ki ∧
        compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤ qPostK ki) := by
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun s t ki hki => ?_⟩
    have hcP := compCostAtL_le_cost Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))
    have hcO := compCostAtL_le_cost Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · have hk_val : ki.val = 0 := by
        have hg : ws.game.kind t = 0 := by change (bhQueryKind t).val = 0; rw [hk0]; rfl
        rw [← hki, hg]
      have hP0 : qPreK ki = Rp'.handlePre.cost := by dsimp only [qPreK]; rw [hk_val]; rfl
      have hO0 : qPostK ki = Rp'.handlePost.cost := by dsimp only [qPostK]; rw [hk_val]; rfl
      rw [hP0, hO0]; exact ⟨hcP, hcO⟩
    · have hk_ne : ki.val ≠ 0 := by
        have hg : ws.game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
        rw [← hki, hg]; decide
      have hRo := hRoCost_rp s sec
      have hP1 : qPreK ki = min Rp'.handlePre.cost (122 * 1690) := by
        simp only [qPreK, hk_ne, ↓reduceIte]
      have hO1 : qPostK ki = min Rp'.handlePost.cost (122 * 1690) := by
        simp only [qPostK, hk_ne, ↓reduceIte]
      rw [hP1, hO1]
      exact ⟨le_min hcP hRo.1, le_min hcO hRo.2⟩
  have hfPO_bounds : (∀ t, (ws.game.encQ t).length ≤ nIO →
        fP t ≤ stepFuel w (phaseFuel 35 rc.pre Rp'.handlePre) [a₁, b₁] ws.game t) ∧
      (∀ t, (ws.game.encQ t).length ≤ nIO →
        fO t ≤ stepFuel w (phaseFuel 35 rc.post Rp'.handlePost) [a₂, b₂] ws.game t) :=
    ⟨fun t _ => (prefixRC2_stepFuel_bounds S ℓ w rc.pre rc.post Rp'.handlePre Rp'.handlePost
        b₁ b₂ t).1,
     fun t _ => (prefixRC2_stepFuel_bounds S ℓ w rc.pre rc.post Rp'.handlePre Rp'.handlePost
        b₁ b₂ t).2⟩
  obtain ⟨hQFit1, hQFit2⟩ :=
    guarded_qfit12_for_w S ℓ MP_args qep w n hWin b qStart qDR qInst k qcs.A Rp' hRpEq
  have hHalt := phases_halt_of_desSerOK_and_touched_gen S ℓ MP_args w nAns nIO qTot S_R hWin
    hnAns_le hnAns_pos hPtWidth hP hSpqr twoOps qcs rfl hqc_clean hqc_canon Rp' hOps hAct hPow8
    rc a₁ b₁ a₂ b₂ qInit qCD qRes qFin qPreK qPostK PausedT Inv1 InvP Inv2 Reach1 ReachP Reach2
    XI XS₁ XC XR XS₂ XF fP fO hRoom
    ⟨hXBI, hXI_0, hXBP, hXBC, hXBR, hXBO, hXBF⟩
    ⟨fun _ _ s bOut _ _ _ => hXC_le s bOut,
     fun _ _ pv s y _ _ _ _ => hXR_0 s pv y,
     fun m _ s bOut y hm _ hR2 => hFinX_rp m s bOut y hm hR2⟩
    ⟨hfI,
     fun m t _ s ht hm _ hR1 => hfP_w m t s ht hm hR1,
     fun m _ s bOut hm _ hR1 => hfC m s bOut hm hR1,
     fun t _ pv s y hp ht _ hRP => hfR t pv s y hp ht hRP,
     fun m t _ s ht hm _ hR2 => hfO_w m t s ht hm hR2,
     fun m _ s bOut y hm _ hR2 => hfF m s bOut y hm hR2⟩
    hqCaps_gen hfPO_bounds
    (fun _ t _ s _ _ _ _ => hQFit1 t s)
    (fun _ t _ s ht _ _ _ => hQFit2 t s ht)
    ⟨hReach_rp.1,
     fun m t s ht hm hR1 =>
       ⟨fun r s' hr => hReach_rp.2.1 m s hm hR1 t ht (.inl (r, s')) hr,
        fun ch pv s' hr => hReach_rp.2.1 m s hm hR1 t ht (.inr (ch, pv, s')) hr⟩,
     fun m s _ hm hR1 _ _ => hReach_rp.2.2.1 m s hm hR1,
     fun t pv s y hp ht hRP z hz => hReach_rp.2.2.2.1 t pv s hp ht hRP y z hz,
     fun m t s ht hm hR2 z hz => hReach_rp.2.2.2.2 m s hm hR2 t ht z hz⟩
    (desSerOK_mono_w
      (fun p _ ⟨_, hI1⟩ => ⟨⟨(), p.1, rfl⟩, hI1⟩) hDS_init)
    (fun m t snap s ht hm hI1 hR1 => by
      obtain ⟨hfle, hds⟩ := hDS_pre_strong m t snap s ht hm hI1 hR1
      refine ⟨hfle, desSerOKG_mono_gsupp hds fun v _ _ hRel => ?_⟩
      rcases v with ⟨r, s'⟩ | ⟨c0, pv, s'⟩
      · obtain ⟨resp, hp1, hEnc, hDec, hAns, hI1'⟩ := hRel
        have hLenB : resp.length ≤ bhAnsBudgetTight S ℓ t := by
          have h0 := encode_bh_range_le_of_shortAnsAt_w t (Cd.rdec t r) hAns.1
          rwa [← hDec, ← hEnc] at h0
        exact ⟨resp, hp1, hEnc, hLenB, hI1'⟩
      · obtain ⟨hpau, chBits, hp1, _, hdec, _, hIP⟩ := hRel
        exact ⟨hpau, chBits, hp1, ⟨c0, [], hdec⟩, hIP⟩)
    (fun m snap s bOut hm hI1 _ =>
      desSerOKG_mono_gsupp (hDS_cd_strong m snap s bOut hm hI1) fun ch _ _ h =>
        ⟨⟨ch, [], h.1.2.2.1⟩, h.2⟩)
    (fun snap pv s t y hp ht hIP hRP =>
      desSerOKG_mono_gsupp (hDS_res snap pv s t y hp ht hIP hRP) fun _ _ _ h =>
        ⟨h.1, by
          have h0 := encode_bh_range_le_of_shortAnsAt_w t _ h.2.2.1.1
          rwa [← h.2.1, ← h.1] at h0,
         h.2.2.2⟩)
    (fun m t snap s ht hm hI2 hR2 => by
      obtain ⟨hfle, hds⟩ := hDS_post m t snap s ht hm hI2 hR2
      have hEnvFit : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons (Cd.qenc t) .nil)) := by
        rw [sEnc_eq_aEnc ℓ Pt] at hds
        exact envFitsW_of_desSerOKG_w hds
      have hCFit : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePost
          (.cons s (.cons (Cd.qenc t) .nil)) := by
        rw [← sEnc_eq_aEnc ℓ Pt]
        exact hfO_w m t s ht hm hR2
      refine ⟨hfle, desSerOKG_mono_gsupp hds fun z hz _ h => ⟨h.1, fun hDI => ?_, h.2.2⟩⟩
      have hVFit := Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt)
        qcs.A Rp'.handlePost _ hEnvFit hCFit z hz
      have hDecZ := h.2.1
      dsimp only at hDecZ
      have h0 := encode_rdec_dlIj_le_of_valFitsW hw192 t hDI z.1 hVFit.1
      rwa [← hDecZ, ← h.1] at h0)
    (fun m snap s bOut y hm hI2 _ => by
      rw [sEnc_eq_aEnc ℓ Pt]
      exact desSerOKG_mono_gsupp (hDS_fin_tch m snap s bOut y hm hI2).toDesSerOKG
        fun o _ _ h => ⟨o, [], h.2.2.1⟩)
    hTch6
  have hDS_fin : ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.fin (compilePhase w E EC rc.fin Rp'.finish) (compLen E EC Rp'.finish)
        (35 * Rp'.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
        Rp'.finish (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => ws.cOut.decodeOut p.1 = o) := by
    intro m snap s bOut y hm hI2 _
    rw [sEnc_eq_aEnc ℓ Pt]
    exact desSerOKG_mono_gsupp (hDS_fin_tch m snap s bOut y hm hI2).toDesSerOKG
      fun _ _ _ h => h.2.2.2
  -- 4. Assemble `PrefixChainWithin`, `hChainHalt`, `hChainHonest`, `hQB_slack`, & `hJoint`
  have hSim_rp : PrefixRed2SimHyp S ℓ MP_args w nIO qTot hw0 Rp' extraTbl qcs.qc qcs.A
      rc a₁ b₁ a₂ b₂ PausedT Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂ :=
    ⟨⟨XI, hXBI, hXI_0⟩,
     ⟨XC, hXBC, fun _ _ s bOut _ _ _ => hXC_le s bOut⟩,
     ⟨XR, hXBR, fun _ _ pv s y _ _ _ _ => hXR_0 s pv y⟩,
     ⟨XF, hXBF, fun m _ s bOut y hm _ hR2 => hFinX_rp m s bOut y hm hR2⟩,
     hRoom,
     ⟨hfI,
      fun m t _ s ht hm _ hR1 => hfP_w m t s ht hm hR1,
      fun m _ s bOut hm _ hR1 => hfC m s bOut hm hR1,
      fun t _ pv s y hp ht _ hRP => hfR t pv s y hp ht hRP,
      fun m t _ s ht hm _ hR2 => hfO_w m t s ht hm hR2,
      fun m _ s bOut y hm _ hR2 => hfF m s bOut y hm hR2⟩,
     hfPO_bounds.1, hfPO_bounds.2,
     hDS_init, hDS_pre, hDS_cd, hDS_res, hDS_post, hDS_fin⟩
  obtain ⟨hChainWords, hW6⟩ :=
    prefixWords_chainWithin_of_red2_memOK_w S ℓ MP_args w nAns nIO qTot counts xPO xF
      hw0 hw4 hw64 hw192 hnAns_le hLaw hPtEq Rp' hOps hAct extraTbl
      (extraTblOfTwoOps_ok twoOps) rc ⟨rfl, rfl, rfl, rfl⟩ a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT
      Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂ hXBP hXBO
      (fun s sec hLen => (hRoX_rp s sec).1.trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 hLen) _) _))
      (fun s sec hLen => (hRoX_rp s sec).2.trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 hLen) _) _))
      hXS1_le hXS2_le hb_len_fn hy_len_fn hSim_rp hHalt
  obtain ⟨hChainHalt, hChainHonest, hK1, hK2⟩ :=
    guarded_chain_honest_kernels_of_red2_memOK_w S ℓ MP_args w nAns nIO qTot counts
      hw0 hw64 hw192 Rp' hOps hAct extraTbl (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A
      qcs.qc_ok (qcs.honest_to_A_sessionIO hw0) rc a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT
      Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂ hXBP hXBO
      hReach_rp hPostResp_rp hSim_rp hHalt
  have hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2) :=
    nInst_succ_le_two_pow_of_ramWidthOK hWin hW
  let B_bij := prefixWireBij ℓ Pt MP_args w hw0
  have hHonest := qcs.honest_to_A_sessionIO hw0
  have hAHonest :
      let J := prefixLiftIface ℓ Pt MP_args w hw0
      ∀ g z u,
        u ∈ support (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ)
          (MPrimSessHonest ℓ) (J.enc g z)) →
          qcs.A g z (J.dec g z u) := by
    refine wireBij_impl_to_ans_w B_bij
      (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
      qcs.A fun g z a ha => ?_
    simp only [restrictAnsPred, support_map, Set.mem_image] at ha
    obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha
    exact hHonest g z a' ha'
  let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
  let RelM := MidRelQPausedT Rp' Q_in PausedT
    (fun snap s => Inv2 qTot snap s ∧ Reach2 qTot s)
    (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s)
  let s_dflt := cast (congrArg Ty.denote
      ((haltedPurePrefixRed2Sat_sigma_eq S ℓ MP_args qep w hw0 b qStart qDR qInst k).trans hσ.symm))
    (haltedPurePrefixRed2Sat_stateDflt S ℓ MP_args qep w hw0 b qStart qDR qInst k)
  obtain ⟨hQB, hJoint⟩ :=
    haltedPrefixGuardedKernel_qb_and_joint S ℓ MP_args hP qep w n hWin b qStart qs hk
      hwInst R Rp' hRpEq s_dflt qcs.A RelM
      (qcs.A_dflt (eight_ell_add_1024_le_sessionIOBound ℓ qep n))
      (qcs.A_stage1 (nine_ell_add_23_le_sessionIOBound ℓ qep n))
      hAHonest
      (qcs.simHonest_sessionIO hw0 hPt hP hSpqr)
      (fun oa _ hFit => hK1 (fun _ => oa) (fun _ => allGameQueries_of_fit_w oa hFit))
      (fun mid m hm flip => hK2 mid m hm flip)
  have hQB_slack :=
    kernel_qb_min_of_coup S ℓ MP_args qep w n hWin b qStart qs hk
      R Rp' hRpEq s_dflt qcs.A RelM hAHonest
      (fun oa hFit => hK1 (fun _ => oa) (fun _ => allGameQueries_of_fit_w oa hFit))
      (fun mid m hm flip => hK2 mid m hm flip) hQB
  have hQLe6 := compileRed2B_qle6_w S ℓ w E EC Rp' rc b₁ b₂
    (Nat.le_trans (by decide : 122 * 1690 ≤ 35 * (122 * 1690))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    (Nat.le_trans (by decide : 122 * 1690 ≤ 35 * (122 * 1690))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
  obtain ⟨hCountChain, hChainFlat, hPack, hHonestPause⟩ :=
    prefixCounts_and_flatQBuf_of_red2_memOK_w S ℓ MP_args qep w nAns nIO qTot b qStart qs hk rfl
      hw0 hw4 hw64 hw192 hnAns_le hLaw hPtEq Rp' hRpEq hOps hAct hPow8 extraTbl
      (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A rfl rfl rc a₁ b₁ a₂ b₂ S_R qInit qCD qRes qFin qPreK qPostK
      PausedT (fun _ ⟨_, hEq⟩ => by rw [hEq]; rfl) Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO
      XS₁ XS₂ hXBP hXBO hb_len_fn hy_len_fn
      (fun t s => wireQDom_of_compQFit (prefixLiftIface ℓ Pt MP_args w hw0) _ _ (hQFit1 t s))
      (fun t s ht => wireQDom_of_compQFit (prefixLiftIface ℓ Pt MP_args w hw0) _ _ (hQFit2 t s ht))
      qcs.qc_ok
      (qcs.honest_to_A_sessionIO hw0)
      ⟨hReach_rp.1, hReach_rp.2.1⟩
      (fun m t snap s ht hm hI1 hR1 => by
        obtain ⟨hfle, hds⟩ := hDS_pre_strong m t snap s ht hm hI1 hR1
        exact ⟨hfle, desSerOKG_mono_gsupp hds fun v _ _ hRel => by
          rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hRel⟩)
      hSim_rp
      hHalt xPO xF hQLe6 hW6
  refine ⟨R, 2 * c_min, 2 * c_min, W_R_exec, hDesc50, hAdvB, hrLe, le_rfl, le_rfl,
    hChainWords, hCountChain,
    ⟨S_R, T_unif_tight, T_split_tight, qInit, qCD, qRes, qFin, qPreK, qPostK,
      le_rfl, h3Unif, h3Split, hSlack4, hSlack4_split, hPreLe, hPostLe, hTotTime, hKB2,
      hChainHalt, hChainFlat, hPack⟩,
    hChainHonest, hHonestPause, hQB_slack, ?_⟩
  clear_value R rc a₁ a₂ b₁ b₂
  intro B_A hBh hFit flip _ oa_raw oa_rs
  exact hJoint B_A hBh hFit flip

private theorem compiledHaltedPrefixWordsForNativeGen_of_trackATight {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P_desc : TwoStageRAMTransducer → Prop) (S : Setup) (ℓ : ℕ)
    (hTrackA : PrefixTrackATightFam Pt S ℓ)
    (hB_tight : PrefixTrackABTight hTrackA)
    (hDescTight : PrefixTrackADescTight Pt S ℓ P_desc) :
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
          R.descBits ≤ 2 ^ 50 ∧
          P_desc R ∧
          R.r ≤ 256 ∧
          c_R1 ≤ 2 * c_min ∧
          c_R2 ≤ 2 * c_min ∧
          PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
            W_R_exec R ∧
          (∃ (S_R T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
            S_R ≤
              2 * (modelRAMTime S ℓ qep b qStart qs nIO +
                modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
            2 * T_unif +
              16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
                qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
              3 * modelRAMTime S ℓ qep b qStart qs nIO +
                2 ^ 17 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ∧
            2 * T_split +
              16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
                counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
              3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO +
                2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
            2 * min T_unif T_split +
              16 * min
                (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
                  qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
                (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
                  counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
              600 * (c_R1 + c_R2) + 12 * W_R_exec + 64 ≤
              4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
            R.tPre ≤ T_unif ∧
            R.tPost ≤ T_unif ∧
            RAMTwoStageTotalTime R qTot T_unif ∧
            RAMKindBudget2 R w nIO 2 counts T_split ∧
            RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
              qInit qCD qRes qFin qPreK qPostK nIO nIO
              S_R ansChal ansChal (fun _ => True)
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
                    (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip)) := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
    w n hWin hn nAns nIO hW qDR qInst qTot counts c c_min MP_args ansChal Re k hk
  obtain ⟨R, c1, c2, Wx, h50, hP_d, hr, hc1, hc2, hWCh, _,
      ⟨SR, Tu, Ts, qI, qC, qR, qF, qP, qO, h1, h2, h3, h4, _, h5, h6, h7, h8, hH, _, _⟩,
      hHon, _, hQB, hJ⟩ :=
    compiledHaltedPrefixFlatGen_of_trackATight P_desc S ℓ hTrackA hB_tight hDescTight
      hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
      w n hWin hn hW k hk
  exact ⟨R, c1, c2, Wx, h50, hP_d, hr.trans (by decide), hc1, hc2, hWCh,
    ⟨SR, Tu, Ts, qI, qC, qR, qF, qP, qO, h1, h2, h3,
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left 600 (Nat.add_le_add hc1 hc2)) _) _) _) h4,
      h5, h6, h7, h8, hH⟩,
    hHon, hQB, hJ⟩

/-- **Flat-link `#67` B2b Closer (`compiledHaltedPrefixFlatForNative_of_trackATight`):**
discharges `CompiledHaltedPrefixFlatForNative (Pt := Pt) S ℓ` (with `PrefixCountChainWithin`,
exact `flatPrefixQBufOK1`/`flatPrefixQBufOK2`, and `PrefixChainHonestPauseOK`) for the
flat-linked session prologues. -/
theorem compiledHaltedPrefixFlatForNative_of_trackATight {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hTrackA : PrefixTrackATightFam Pt S ℓ)
    (hB_tight : PrefixTrackABTight hTrackA)
    (hDescTight : PrefixTrackADescTight Pt S ℓ (fun R => R.descBits ≤ 229691774 ∧ PrefRelocLinearOK R (2 ^ 28))) :
    CompiledHaltedPrefixFlatForNative (Pt := Pt) S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
    w n hWin hn nAns nIO hW qDR qInst qTot counts c c_min MP_args ansChal Re k hk
  obtain ⟨R, c1, c2, Wx, _, ⟨hDesc, hLin⟩, hr, hc1, hc2, hWCh, hCCh,
      ⟨SR, Tu, Ts, qI, qC, qR, qF, qP, qO, h1, h2, h3, h4, h4s, h5, h6, h7, h8, _, hFlat, hPack⟩,
      hHon, hPause, hQB, hJ⟩ :=
    compiledHaltedPrefixFlatGen_of_trackATight
      (fun R => R.descBits ≤ 229691774 ∧ PrefRelocLinearOK R (2 ^ 28)) S ℓ
      hTrackA hB_tight hDescTight
      hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
      w n hWin hn hW k hk
  exact ⟨R, c1, c2, Wx, hDesc, hLin, hr, hc1, hc2, hWCh, hCCh,
    ⟨SR, Tu, Ts, qI, qC, qR, qF, qP, qO, h1, h2, h3, h4, h4s, h5, h6, h7, h8, hFlat, hPack⟩,
    hHon, hPause, hQB, hJ⟩

/-- **Advice-budget-parametric `#67` B2b Word-Slack Closer (`compiledHaltedPrefixWordsForNativeAt_of_trackATight`):**
generalizes `compiledHaltedPrefixWordsForNative_of_trackATight` to an arbitrary composition advice
budget `D_comp` discharged by an external `hDescTight` bound on the compiled guarded 2-stage
transducer `R`, closing `PrefixSessExecSlack.CompiledHaltedPrefixWordsForNative D_comp S ℓ` across
**all** `RAMWordWindow w` (`64 ≤ w ≤ 192`, Regimes A & B, zero `ramWireMax` or `h8Q` assumption)! -/
theorem compiledHaltedPrefixWordsForNativeAt_of_trackATight {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ)
    (hTrackA : PrefixTrackATightFam Pt S ℓ)
    (hB_tight : PrefixTrackABTight hTrackA)
    (hDescTight : PrefixTrackADescTight Pt S ℓ (fun R => 250 * R.descBits + 2 ^ 21 ≤ D_comp)) :
    CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ :=
  compiledHaltedPrefixWordsForNativeGen_of_trackATight
    (fun R => 250 * R.descBits + 2 ^ 21 ≤ D_comp) S ℓ hTrackA hB_tight hDescTight

/-- **Linear-relocation `#67` B2b Word-Slack Closer (`compiledHaltedPrefixWordsForNativeLinear_of_trackATight`):**
discharges `PrefixSessExecSlack.CompiledHaltedPrefixWordsForNativeLinear D_comp S ℓ` from an
external `PrefRelocLinearOK R D_comp` bound on the compiled guarded 2-stage transducer `R`. -/
theorem compiledHaltedPrefixWordsForNativeLinear_of_trackATight {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ)
    (hTrackA : PrefixTrackATightFam Pt S ℓ)
    (hB_tight : PrefixTrackABTight hTrackA)
    (hDescTight : PrefixTrackADescTight Pt S ℓ (fun R => PrefRelocLinearOK R D_comp)) :
    CompiledHaltedPrefixWordsForNativeLinear (Pt := Pt) D_comp S ℓ :=
  compiledHaltedPrefixWordsForNativeGen_of_trackATight
    (fun R => PrefRelocLinearOK R D_comp) S ℓ hTrackA hB_tight hDescTight

/-- **Master `#67` B2b Word-Slack Closer (`compiledHaltedPrefixWordsForNative_of_trackATight`):**
generalizes `compiledHaltedPrefixWordsForNative_of_trackA` to arbitrary `m`-indexed reachability
invariants `(Reach1, ReachP, Reach2)` (reusing the exact `HaltedPrefixGuardedClose` 2-stage
transducer `R` on `Rp' := haltedPurePrefixRed2Guarded` at `(B_orig ≤ 22000, cXF ≤ 2000)`) to prove
`PrefixSessExecSlack.CompiledHaltedPrefixWordsForNative modelAdviceBudget S ℓ` across **all**
`RAMWordWindow w` (`64 ≤ w ≤ 192`, Regimes A & B, zero `ramWireMax` or `h8Q` assumption)! -/
theorem compiledHaltedPrefixWordsForNative_of_trackATight {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hTrackA : PrefixTrackATightFam Pt S ℓ)
    (hB_tight : PrefixTrackABTight hTrackA := by intros; exact ⟨by decide, by decide⟩) :
    CompiledHaltedPrefixWordsForNative (Pt := Pt) (2 ^ 58) S ℓ :=
  compiledHaltedPrefixWordsForNativeAt_of_trackATight (2 ^ 58) S ℓ hTrackA hB_tight
    fun hLaw hPtWidth _hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr _hSess
        b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂ => by
      dsimp only
      have hDesc50 := (guardedRC2_desc50_and_layout_w S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
        qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs hk hW xP xO xF a₁ b₁ a₂ b₂).1
      refine ⟨hDesc50, ?_⟩
      have h58 : 250 * 2 ^ 50 + (2 : ℕ) ^ 21 ≤ 2 ^ 58 := by norm_num
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left 250 hDesc50) (2 ^ 21)).trans h58

/-! ## §5. Closed Unconditional Word-Slack Certificate & Zero-Binder `X25519Pt` Regime A/B Witnesses -/

/-- Unconditional `#67` B2b word-slack & static compiler certificate on
`Rp' := haltedPurePrefixRed2Guarded` at `(B_orig := 22000, cXF := 2000)`. -/
structure PrefixWordsSlackClosedCert {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : Prop where
  static_cert : PrefixGuardedStaticClosedCert S ℓ MP qep w n hWin b qStart qs k
  slack_headroom :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let MO := max R_orig.handlePre.cost R_orig.handlePost.cost
    let xPO := 22000 * MO + 486 * (nIO + 1)
    let xF := 2000 * min c_K c
    let T_u := 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let T_s := 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let W_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64
    2 * min T_u T_s + 16 * min (246 * c) (245 * c_K) + 600 * (2 * c_min + 2 * c_min) +
        12 * W_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min

theorem prefixWordsSlackClosedCert {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    PrefixWordsSlackClosedCert S ℓ MP qep w n hWin b qStart qs k := by
  refine ⟨prefixGuardedStaticClosedCert S ℓ MP qep w n hWin b qStart qs hk hW, ?_⟩
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let counts := bhKindCounts b qStart qDR
  have hn268 : 268435456 ≤ nIO :=
    (by norm_num : 268435456 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n)
  have hcnt0_q : counts 0 ≤ qTot := by
    dsimp only [counts]; rw [bhKindCounts_zero]; dsimp only [qTot]; omega
  have hcnt1_q : counts 1 ≤ qTot := by
    dsimp only [counts]; rw [bhKindCounts_one]; dsimp only [qTot]; omega
  have hCostO_U :=
    redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
      MP.sp.decT MP.sp.encT b qStart qs k
  dsimp only at hCostO_U
  have hqMO := (Nat.le_add_right _ _).trans ((red2_totalCost_bounds_w _ qTot).1.trans hCostO_U)
  have hCostO_full := redsHalted_prefixRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P
    MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qs hk
  have hkMO := ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans hCostO_full
  exact slack_words_ineq_scalar (B_orig := 22000) (cXF := 2000) le_rfl le_rfl hWin.2 hn268
    hcnt0_q hcnt1_q hqMO hkMO rfl rfl rfl rfl rfl le_rfl le_rfl rfl

/-- **Regime A `ℓ = 999999` `X25519Pt` (`w = 64, n = 2 ^ 20, ℓ = 999999`)** closed word-slack
witness (zero binders). -/
theorem haltedPrefixWordsClose_witness_regimeA_lmax :
    let w := 64
    let n := 2 ^ 20
    let ℓ := 999999
    let qep := 64
    let S : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b : QueryBudget := { q_ro := 8, q_roRoot := 8, q_total := 16, q_on := 16 }
    let qStart := 4
    let qs : ℕ → ℕ := fun _ => 4
    let MP : ModelPrimArgs ℓ CryptoGames.RFC7748.X25519Pt := adapterBaseMP ℓ
    RAMWordWindow w ∧
    modelWireMin ≤ n ∧
    PrefixWordsSlackClosedCert S ℓ MP qep w n ⟨by decide, by decide⟩ b qStart qs 2 := by
  intro w n ℓ qep S b qStart qs MP
  exact ⟨⟨by decide, by decide⟩, by decide,
    prefixWordsSlackClosedCert S ℓ MP qep w n ⟨by decide, by decide⟩ b qStart qs (by decide)
      (by
        unfold RAMWidthOK
        exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by decide)).2 (by decide)))⟩

/-- **Regime B `ℓ = 999999` `X25519Pt` (`w = 192, n = 2 ^ 130, ℓ = 999999`, no `n ≤ ramWireMax`)**
closed word-slack witness (zero binders). -/
theorem haltedPrefixWordsClose_witness_regimeB_lmax :
    let w := 192
    let n := 2 ^ 130
    let ℓ := 999999
    let qep := 2 ^ 30
    let S : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b : QueryBudget := { q_ro := 64, q_roRoot := 64, q_total := 256, q_on := 256 }
    let qStart := 8
    let qs : ℕ → ℕ := fun _ => 16
    let MP : ModelPrimArgs ℓ CryptoGames.RFC7748.X25519Pt := adapterBaseMP ℓ
    RAMWordWindow w ∧
    modelWireMin ≤ n ∧
    PrefixWordsSlackClosedCert S ℓ MP qep w n ⟨by decide, by decide⟩ b qStart qs 2 := by
  intro w n ℓ qep S b qStart qs MP
  exact ⟨⟨by decide, by decide⟩, by decide,
    prefixWordsSlackClosedCert S ℓ MP qep w n ⟨by decide, by decide⟩ b qStart qs (by decide)
      (by
        unfold RAMWidthOK
        exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by decide)).2 (by decide)))⟩

end SlackCloserAndWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
