/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFTable
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBounds
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps

/-!
# Canonicalized `KeyInd` & `Auth` Macro-Free `RedGenOK`, `KernelSim` Bridges, and Form-1 Assembly (`KeyIndKernelSim`, L5)

Untrusted, proofs only (`Computational/Proofs/`). Bridges the canonicalized macro-free PQXDH
compiler reductions (`CanonComp` / `CanonCompInst` at `tightWidths` and `RAMMacros.none`) to the
advantage links (`Pqxdh/Link.lean`), unbounded resource certificates (`Pqxdh/UnboundedAssembly.lean`),
and signed Phase-1 abstract word-RAM Lemma 1 statements (`Pqxdh/AbstractBridge.lean`):

1. **`implA` answer-predicate monotonicity (§1):**
   * `mapImplA`, `mapImplA_comp_implA`, `kernelSim1_mono_ans`, and `kernelSim2_mono_ans` transport
     1-stage `KernelSim1` and 2-stage `KernelSim2` along any pointwise implication
     `∀ g x y, A₂ g x y → A₁ g x y` via a lossless subtype-map `QueryImpl` (`OptionT`-free).
   * `keyIndNativeSigDdhAns` and `keyIndNativePrimAns` agree definitionally with `PqAnsBridge`'s
     `nativeAnsA cap` on all `KeyInd` query tags (`PTag` and `sig`/`ddh`) and are implied pointwise
     by `Link`'s `keyIndSigDdhAnsPred` / `keyIndPrimAnsPred` whenever `w ≤ cap` and `nAns ≤ cap`
     (automatic at `nAns := n`, `cap := keyIndNIO n = n + 2 ^ 18`).
2. **Macro-free `RedGenOK1` / `RedGenOK` (`B = 35`, `RAMMacros.none`) for all 10 canonicalized
   PQXDH reductions (§2):**
   * Defines the 3 canonicalized `KeyInd` reductions (`canonKiSigR`, `canonKiGdhR`, `canonKiShcrR2`)
     and 7 canonicalized `Auth` reductions (`canonAuSigR`, `canonAuGdhR`, `canonAuShcrR2`,
     `canonAuCkR`, `canonAuMkR`, `canonAuCpaR2`, `canonAuHmR`) over `reSampI _ (pqBaseSampFn w hw)`.
   * Proves `pqMFOpB` invariance across `pqPrimToAuthC`, `pqSigDdhToAuthC`, `canon*`, and
     `reSampR` / `reSampR2`, reducing `RedGenOK1 35 w RAMMacros.none` / `RedGenOK 35 w RAMMacros.none`
     across all 10 canonicalized reductions (`canonKi*_redGenOK*`, `canonAu*_redGenOK*`) directly to
     the static boolean op check `redOpsB pqMFOpB` / `redOps2B pqMFOpB` on the base DSL programs.
3. **Canonical `CanonKeyIndKernelSim` → `KeyIndAdvLink` & `KeyIndAdvLinkSpqr` (§3):**
   * `CanonKeyIndKernelSim` states `KernelSim1`/`KernelSim2` directly against the canonicalized
     reductions `canonAuthSigDdhR tightWidths (pqSigDdhToAuthR ...)` and
     `canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b))` under
     `pqAuthSigDdhWireSecW tightWidths` / `pqAuthPrimWireSecW tightWidths` and `nativeAnsA` on
     `KeyInd` tags (`implA` cannot rewrite `canon*R` before `wireBridge`; rewriting happens after
     `runEqD_wire_of_kernelSim*` via `CanonCompInst.reSampR*_canon_*_eval`).
   * `keyIndAdvLink_of_canonKernelSim` and `keyIndAdvLink_of_canonUnboundedSide` close
     `KeyIndAdvLink` (and `KeyIndAdvLinkSpqr`) **unconditionally** from `CanonKeyIndKernelSim`.
4. **End-to-end packaging (`CanonKeyIndCompiled`) → `PqxdhKeyIndAbstractδ` (§4):**
   * Packages the concrete transducer phase/resource obligations into `CanonKeyIndCompiled` (with
     explicit satisfiability docstring) and chains them directly to `KeyIndUnboundedRAMHyps`,
     `Form1KeyIndForAbstract`, and `PqxdhKeyIndAbstractδ`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMMacros
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec capQ capQ₀)
open _root_.MainSecurity.RAMBound (unifAssocBridge unifBridge)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface TwoStageCostedReduction
  pqAtomicOps pqAtomicSig pqPrimIface pqSigAndDdhIface)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary PrimBaseSpec
  PrimQuery Primitives QueryBudget Setup isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery
  prfHmacSpec prfMsgKeysSpec primBaseImpl primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface)
open _root_.SignalPqxdh.Security (authPrimIfacePrimQueryWeight gdhPrimQueryBudget gdhQueryBudget
  keyIndKindCounts primQueryBudget samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame ramWireMin shcrWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhKeyIndAbstractδ keyIndAdviceBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims shcrKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBounds
  (shcrKeyInd1KeyKindAtomicProg_q_prim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
  (sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
  (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (absorb_primBaseImpl_add absorb_primBaseImpl_liftTarget_add primBaseImpl_inr primElimL primVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
  (sigKeyInd1KeyKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
  (fgKeyInd1KeyGapDhKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
  (fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap fgKeyInd1KeyGapDhKindAtomicProgH_sigCap
   sigKeyInd1KeyKindAtomicProgH_ddhCap sigKeyInd1KeyKindAtomicProgH_sigCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireBridge wireSpec)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA queryA wireSpecA)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR
  reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif liftImpl run_liftImpl)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge layEnc_length_le_wordCodec
  pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer pqAuthSigDdhQuerySer
  pqPrfHmacQuerySer pqPrfMkQuerySer)
open Computational.Proofs.WordRAM.Form1.PqTagCap (fsWordAg)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBg (primBg)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (sigBg)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (capDefault)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim (PrimFree PrimOnly)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_primL
  implS_prim_liftTarget_add runEqD2_reSampR2 runEqD_capQ_primElim)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2 gdhReal shcrYOK
  sigReal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqPrimToAuthC pqPrimToAuthR2
  pqSigDdhQueryToAuth pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndAdvLink KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  GdhInHonest KeyIndAdvOK KeyIndUnboundedRAMHyps Res1ForAbstract Res2ForAbstract ShcrIn₁Honest
  ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedSide gdhChalPreds keyIndNIO pqChalAnsBudget
  pqxdhKeyIndForAbstract_of_kindHyps sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (KeyIndTransducerLinks
  pqxdhKeyIndAbstractδ_of_form1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim1Aux KernelSim2
  WireCompat answersInSInv_keyIndGdhReal answersInSInv_keyIndPrim_capChalS answersInSInv_keyIndSigReal
  capQ₀_eq_capQ coinUnif_gdhReal coinUnif_primBaseImpl coinUnif_sigReal keyIndPrimAnsPred
  keyIndPrimAnsPred_default keyIndPrimAnsPred_primBaseImpl keyIndSigDdhAnsPred pqBaseSampFn
  pqBaseSampFn_deq pqPrimToAuthR2_totalQueries primBaseImpl_inl reSampR2_authPrim_primBounded
  runEqD2_pqPrimToAuthR2 runEqD2_wire_of_kernelSim2 runEqD_of_coinDropRel_primElimL
  runEqD_pqSigDdhToAuthR runEqD_reSampR runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonAuthSigDdhTag CanonWidths QueriesArgIn ansBridgeReSamp canonAuthPTag canonAuthPTagQuery canonAuthPrimC canonAuthPrimC_pqMFOpB canonAuthPrimC_queries canonAuthPrimR canonAuthPrimR2 canonAuthPrimR2_queriesIn canonAuthPrimR_queriesIn canonAuthSigDdhC canonAuthSigDdhC_pqMFOpB canonAuthSigDdhQuery canonAuthSigDdhR canonAuthSigDdhR_queriesIn canonPrfHmacC canonPrfHmacC_pqMFOpB canonPrfHmacR canonPrfHmacR_queriesIn canonPrfMkC canonPrfMkC_pqMFOpB canonPrfMkR canonPrfMkR_queriesArgIn mapQueryComp pqAuthPrimW_bridgeCompat pqAuthPrimWireSecW pqAuthSigDdhW_bridgeCompat pqAuthSigDdhWireSecW pqPrfHmacW_bridgeCompat pqPrfHmacWireSecW pqPrfMkW_bridgeCompat pqPrfMkWireSecW querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  reSampR2_canon_shcrK_eval1 reSampR2_canon_shcrK_eval2 reSampR_canonAuthSigDdhR_eval
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded_gdh
  clampFixedBounded_sig clampIn1 clampIn1_eval clampIn2 pqSigDdhToAuthR_clampIn1
  redOps2B_pqMFOpB_clampIn2 redOpsB_pqMFOpB_clampIn1 redQueriesIn_clampIn1)

/-! ## 1. `implA` answer-predicate monotonicity & native `KeyInd` answer predicates -/

section ImplAMono

/-- Lossless `QueryImpl` pushing `wireSpecA J A₁` into `wireSpecA J A₂` whenever `A₂ → A₁`. -/
@[expose] def mapImplA {ι : Type} {T : OracleSpec ι} (J : Iface pqAtomicSig T)
    {A₁ A₂ : AnsPred J} (h : ∀ g x y, A₂ g x y → A₁ g x y) :
    QueryImpl (unifSpec + wireSpecA J A₁) (OracleComp (unifSpec + wireSpecA J A₂))
  | .inl u => (query (spec := unifSpec + wireSpecA J A₂) (.inl u) :
      OracleComp (unifSpec + wireSpecA J A₂) (unifSpec.Range u))
  | .inr ⟨g, x⟩ =>
      (fun z : {y : (J.cod g).denote // A₂ g x y} =>
        (⟨z.1, h g x z.1 z.2⟩ : {y : (J.cod g).denote // A₁ g x y})) <$> queryA J A₂ g x

theorem mapImplA_comp_implA {ι : Type} {T : OracleSpec ι} (J : Iface pqAtomicSig T)
    {A₁ A₂ : AnsPred J} (h : ∀ g x y, A₂ g x y → A₁ g x y) :
    mapImplA J h ∘ₛ implA J A₁ = implA J A₂ := by
  funext q
  rcases q with u | ⟨g, x⟩
  · simp [QueryImpl.apply_compose, implA, mapImplA]
  · have hq : simulateQ (mapImplA J h) (queryA J A₁ g x) = mapImplA J h (.inr ⟨g, x⟩) :=
      simulateQ_spec_query (impl := mapImplA J h) (Sum.inr ⟨g, x⟩)
    simp only [QueryImpl.apply_compose, implA]
    change simulateQ (mapImplA J h) (Subtype.val <$> queryA J A₁ g x) =
      Subtype.val <$> queryA J A₂ g x
    rw [simulateQ_map, hq]
    show Subtype.val <$> ((fun z : {y : (J.cod g).denote // A₂ g x y} =>
        (⟨z.1, h g x z.1 z.2⟩ : {y : (J.cod g).denote // A₁ g x y})) <$> queryA J A₂ g x) =
      Subtype.val <$> queryA J A₂ g x
    rw [Functor.map_map]

private theorem support_simulateQ_subset {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type} {P : α → Prop}
    (mx : OracleComp spec₁ α) :
    (∀ a ∈ support mx, P a) → ∀ a ∈ support (simulateQ impl mx), P a := by
  induction mx using OracleComp.inductionOn with
  | pure x =>
      intro hP z hz
      rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      cases hz
      exact hP _ (by simp)
  | query_bind q k ih =>
      intro hP z hz
      rw [simulateQ_query_bind, mem_support_bind_iff] at hz
      obtain ⟨u, _, hzu⟩ := hz
      exact ih u (fun w hw => hP w (by
        rw [mem_support_bind_iff]
        exact ⟨u, by simp; trivial, hw⟩)) z hzu

private theorem coup_liftImpl_mapImplA {ι : Type} {T : OracleSpec ι} (J : Iface pqAtomicSig T)
    {A₁ A₂ : AnsPred J} (h : ∀ g x y, A₂ g x y → A₁ g x y) {α β : Type} {R : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec J) α} {Y : OracleComp (unifSpec + wireSpec J) β}
    (hC : Coup R
      (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl (implA J A₁)) X)
      (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl (implA J A₁)) Y)) :
    Coup R
      (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl (implA J A₂)) X)
      (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl (implA J A₂)) Y) := by
  obtain ⟨K, hK1, hK2, hKR⟩ := hC
  rw [simulateQ_liftImpl] at hK1 hK2 ⊢
  rw [simulateQ_liftImpl]
  have hLift : ∀ {γ : Type} (Z : OracleComp (unifSpec + wireSpecA J A₁) γ),
      simulateQ (mapImplA J h) (OptionT.lift Z).run =
        (OptionT.lift (simulateQ (mapImplA J h) Z)).run := by
    intro γ Z
    simp [OptionT.run_lift]
  let POpt : Option (α × β) → Prop := fun o =>
    match o with
    | none => True
    | some q => R q.1 q.2
  refine ⟨OptionT.mk (simulateQ (mapImplA J h) K.run), ?_, ?_, ?_⟩
  · apply OptionT.ext
    have h1 := congrArg (fun z : OptionT _ α => simulateQ (mapImplA J h) z.run) hK1
    simp only [OptionT.run_mk, OptionT.run_map, simulateQ_map] at h1 ⊢
    rw [h1, hLift, ← QueryImpl.simulateQ_compose, mapImplA_comp_implA J h]
  · apply OptionT.ext
    have h2 := congrArg (fun z : OptionT _ β => simulateQ (mapImplA J h) z.run) hK2
    simp only [OptionT.run_mk, OptionT.run_map, simulateQ_map] at h2 ⊢
    rw [h2, hLift, ← QueryImpl.simulateQ_compose, mapImplA_comp_implA J h]
  · intro p hp
    have hSub : ∀ o ∈ support K.run, POpt o := by
      rintro (_ | q) ho
      · trivial
      · exact hKR q ho
    exact support_simulateQ_subset (mapImplA J h) K.run hSub (some p) hp

/-- `KernelSim1` weakens along `∀ g x y, A₂ g x y → A₁ g x y`. -/
theorem kernelSim1_mono_ans {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) (f : SampFn I) {A₁ A₂ : AnsPred I}
    (h : ∀ g x y, A₂ g x y → A₁ g x y)
    {Cd : GameCodec pqAtomicSig G} {rIn out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B f A₁ Rd wire R w qFuel oa x) :
    KernelSim1 B f A₂ Rd wire R w qFuel oa x :=
  letI := (B.reSamp f).domCodec
  letI := (B.reSamp f).pairCodec
  by
    unfold KernelSim1 KernelSim1Aux at hSim ⊢
    rw [← mapImplA_comp_implA (reSampI I f) h, QueryImpl.simulateQ_compose,
      QueryImpl.simulateQ_compose, hSim]

/-- `KernelSim2` weakens along `∀ g x y, A₂ g x y → A₁ g x y`. -/
theorem kernelSim2_mono_ans {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) (f : SampFn I) {A₁ A₂ : AnsPred I}
    (h : ∀ g x y, A₂ g x y → A₁ g x y)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim2 B f A₁ Rd YOK wire R w qFuel oa x) :
    KernelSim2 B f A₂ Rd YOK wire R w qFuel oa x :=
  letI := (B.reSamp f).domCodec
  letI := (B.reSamp f).pairCodec
  by
    obtain ⟨RelMid, hK₁, hK₂⟩ := hSim
    refine ⟨RelMid, coup_liftImpl_mapImplA (reSampI I f) h hK₁, fun mid m hRel y hy => ?_⟩
    rw [← mapImplA_comp_implA (reSampI I f) h, QueryImpl.simulateQ_compose,
      QueryImpl.simulateQ_compose, hK₂ mid m hRel y hy]

/-- Native `KeyInd` answer cap on `pqAuthPrimIface`: checks `pqAuthPrimAnsBridge.nativeAnsA cap`
on the 11 handshake `PTag`s (`.inl t`) and holds vacuously on `.inr _` (never queried by `KeyInd`). -/
@[expose] def keyIndNativePrimAns (cap : ℕ) : AnsPred pqAuthPrimIface
  | .inl t, x, y => pqAuthPrimAnsBridge.nativeAnsA cap (.inl t) x y
  | .inr _, _, _ => True

/-- Native `KeyInd` answer cap on `pqAuthSigAndDdhIface`: checks
`pqAuthSigDdhAnsBridge.nativeAnsA cap` on `.inl (.inl t)` and `.inr c`, and holds vacuously on
`.inl (.inr _)` (never queried by `KeyInd`). -/
@[expose] def keyIndNativeSigDdhAns (cap : ℕ) : AnsPred pqAuthSigAndDdhIface
  | .inl (.inl t), x, y => pqAuthSigDdhAnsBridge.nativeAnsA cap (.inl (.inl t)) x y
  | .inl (.inr _), _, _ => True
  | .inr c, x, y => pqAuthSigDdhAnsBridge.nativeAnsA cap (.inr c) x y

theorem keyIndNativePrimAns_of_ansPred {w nAns cap : ℕ} (hw : 0 < w) (hwc : w ≤ cap)
    (hnc : nAns ≤ cap) {g : pqAuthPrimIface.Tag} {x : (pqAuthPrimIface.dom g).denote}
    {y : (pqAuthPrimIface.cod g).denote} (hy : keyIndPrimAnsPred w nAns g x y) :
    keyIndNativePrimAns cap g x y := by
  rcases g with t | _
  · dsimp only [keyIndPrimAnsPred, fsWordAg] at hy
    dsimp only [keyIndNativePrimAns, PqIfaceAnsBridge.nativeAnsA]
    refine (layEnc_length_le_wordCodec hw (pqAuthPrimAnsBridge.codLay (.inl t))
      (pqAuthPrimAnsBridge.noNat (.inl t)) y).trans (hy.trans ?_)
    cases t <;> simp only [primBg] <;> omega
  · trivial

theorem keyIndNativeSigDdhAns_of_ansPred {w nAns cap : ℕ} (hw : 0 < w) (hwc : w ≤ cap)
    (hnc : nAns ≤ cap) {g : pqAuthSigAndDdhIface.Tag} {x : (pqAuthSigAndDdhIface.dom g).denote}
    {y : (pqAuthSigAndDdhIface.cod g).denote} (hy : keyIndSigDdhAnsPred w nAns g x y) :
    keyIndNativeSigDdhAns cap g x y := by
  rcases g with (t | _) | (m | ⟨⟩)
  · dsimp only [keyIndSigDdhAnsPred, fsWordAg] at hy
    dsimp only [keyIndNativeSigDdhAns, PqIfaceAnsBridge.nativeAnsA]
    refine (layEnc_length_le_wordCodec hw (pqAuthSigDdhAnsBridge.codLay (.inl (.inl t)))
      (pqAuthSigDdhAnsBridge.noNat (.inl (.inl t))) y).trans (hy.trans ?_)
    cases t <;> simp only [sigBg] <;> omega
  · trivial
  · dsimp only [keyIndSigDdhAnsPred, fsWordAg] at hy
    dsimp only [keyIndNativeSigDdhAns, PqIfaceAnsBridge.nativeAnsA]
    refine (layEnc_length_le_wordCodec hw (pqAuthSigDdhAnsBridge.codLay (.inr (.inl m)))
      (pqAuthSigDdhAnsBridge.noNat (.inr (.inl m))) y).trans (hy.trans ?_)
    simp only [sigBg]; exact hnc
  · dsimp only [keyIndSigDdhAnsPred, fsWordAg] at hy
    dsimp only [keyIndNativeSigDdhAns, PqIfaceAnsBridge.nativeAnsA]
    refine (layEnc_length_le_wordCodec hw (pqAuthSigDdhAnsBridge.codLay (.inr (.inr ())))
      (pqAuthSigDdhAnsBridge.noNat (.inr (.inr ()))) y).trans (hy.trans ?_)
    simp only [sigBg]; exact hwc

end ImplAMono

/-! ## 2. Unconditional `RedGenOK1` / `RedGenOK` (`B = 35`, `RAMMacros.none`) for all 10 reductions -/

section MacroFreeRedGenAll10

theorem pqAuthPrim_tight_wireCompat :
    WireCompat (pqAuthPrimWireSecW tightWidths) (unifBridge primSpec) :=
  pqAuthPrimW_bridgeCompat tightWidths

theorem pqAuthSigDdh_tight_wireCompat :
    WireCompat (pqAuthSigDdhWireSecW tightWidths) (unifAssocBridge primSpec sigAndDdhSpec) :=
  pqAuthSigDdhW_bridgeCompat tightWidths

theorem compOpsB_pqPrimToAuthC (p : pqAtomicOps.Op → Bool)
    {Γ : List (_root_.ReductionDsl.Ty pqAtomicSig)} {t : _root_.ReductionDsl.Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) :
    compOpsB p (pqPrimToAuthC c) = compOpsB p c := by
  induction c <;> simp_all [pqPrimToAuthC, compOpsB]

theorem compOpsB_pqSigDdhToAuthC (p : pqAtomicOps.Op → Bool)
    {Γ : List (_root_.ReductionDsl.Ty pqAtomicSig)} {t : _root_.ReductionDsl.Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    compOpsB p (pqSigDdhToAuthC c) = compOpsB p c := by
  induction c with
  | query g e => rcases g with _ | (_ | ⟨⟩) <;> rfl
  | _ => simp_all [pqSigDdhToAuthC, compOpsB]

private theorem compOpsB_reSampC' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (p : pqAtomicOps.Op → Bool)
    {Γ : List (_root_.ReductionDsl.Ty pqAtomicSig)} {t : _root_.ReductionDsl.Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    compOpsB p (reSampC f c) = compOpsB p c := by
  induction c <;> simp_all [reSampC, compOpsB] <;> rfl

theorem redOpsB_reSampR {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (p : pqAtomicOps.Op → Bool) {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : _root_.ReductionDsl.Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    redOpsB p (reSampR f R) = redOpsB p R := by
  simp [redOpsB, reSampR, compOpsB_reSampC']

theorem redOps2B_reSampR2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (p : pqAtomicOps.Op → Bool) {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B p (reSampR2 f R) = redOps2B p R := by
  simp [redOps2B, reSampR2, compOpsB_reSampC']

theorem redOps2B_canonAuthPrimR2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig} (W : CanonWidths)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B pqMFOpB (canonAuthPrimR2 W R) = redOps2B pqMFOpB R := by
  show (compOpsB pqMFOpB (canonAuthPrimC W R.init) &&
      (compOpsB pqMFOpB (canonAuthPrimC W R.handlePre) &&
        (compOpsB pqMFOpB (canonAuthPrimC W R.chDone) &&
          (compOpsB pqMFOpB (canonAuthPrimC W R.resume) &&
            (compOpsB pqMFOpB (canonAuthPrimC W R.handlePost) &&
              compOpsB pqMFOpB (canonAuthPrimC W R.finish)))))) = _
  simp [redOps2B, canonAuthPrimC_pqMFOpB]

theorem redOpsB_pqSigDdhToAuthR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : _root_.ReductionDsl.Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out) :
    redOpsB pqMFOpB (pqSigDdhToAuthR R) = redOpsB pqMFOpB R := by
  simp [redOpsB, pqSigDdhToAuthR, compOpsB_pqSigDdhToAuthC]

theorem redOps2B_pqPrimToAuthR2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B pqMFOpB (pqPrimToAuthR2 R) = redOps2B pqMFOpB R := by
  simp [redOps2B, pqPrimToAuthR2, compOpsB_pqPrimToAuthC]

private theorem queriesArgIn_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (U : (g : I.Tag) → (I.dom g).denote → Prop) :
    ∀ {Γ : List (_root_.ReductionDsl.Ty pqAtomicSig)} {t : _root_.ReductionDsl.Ty pqAtomicSig}
      (c : Comp pqAtomicOps I Γ t),
      QueriesArgIn U c → QueriesArgIn (I := reSampI I f) U (reSampC f c)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, h => h
  | _, _, .bind c k, h => ⟨queriesArgIn_reSampC f U c h.1, queriesArgIn_reSampC f U k h.2⟩
  | _, _, .ite _ c d, h => ⟨queriesArgIn_reSampC f U c h.1, queriesArgIn_reSampC f U d h.2⟩
  | _, _, .caseOpt _ n s, h => ⟨queriesArgIn_reSampC f U n h.1, queriesArgIn_reSampC f U s h.2⟩
  | _, _, .caseSum _ l r, h => ⟨queriesArgIn_reSampC f U l h.1, queriesArgIn_reSampC f U r h.2⟩
  | _, _, .iter _ _ b, h => queriesArgIn_reSampC f U b h
  | _, _, .findM _ _ p, h => queriesArgIn_reSampC f U p h
  | _, _, .anyM _ _ p, h => queriesArgIn_reSampC f U p h
  | _, _, .mapM _ _ g, h => queriesArgIn_reSampC f U g h
  | _, _, .consumeFirstM _ _ p _, h => queriesArgIn_reSampC f U p h
  | _, _, .foldM _ _ _ g, h => queriesArgIn_reSampC f U g h

/-- The 3 canonicalized re-sampled `KeyInd` reductions at `tightWidths`. -/
@[expose] def canonKiSigR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw)
    (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))

@[expose] def canonKiGdhR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw)
    (canonAuthSigDdhR tightWidths
      (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))

@[expose] def canonKiShcrR2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR2 (pqBaseSampFn w hw)
    (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)))

/-- The 7 canonicalized re-sampled `Auth` reductions at `tightWidths`. -/
@[expose] def canonAuSigR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b)))

@[expose] def canonAuGdhR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b)))

@[expose] def canonAuShcrR2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b)))

@[expose] def canonAuCkR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))

@[expose] def canonAuMkR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))

@[expose] def canonAuCpaR2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))

@[expose] def canonAuHmR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))

end MacroFreeRedGenAll10

/-! ## 3. Canonical `CanonKeyIndKernelSim` → `KeyIndAdvLink` & `KeyIndAdvLinkSpqr` -/

section CanonKeyIndLink

/-- **Canonical `KeyInd` kernel simulation contract (`CanonKeyIndKernelSim`):**
states `KernelSim1` / `KernelSim2` directly against the canonicalized `tightWidths` reductions
(`canonAuthSigDdhR tightWidths (pqSigDdhToAuthR ...)` and
`canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b))`) under
`pqAuthSigDdhWireSecW tightWidths` / `pqAuthPrimWireSecW tightWidths` and `keyIndNativeSigDdhAns cap`
/ `keyIndNativePrimAns cap` (matching `canonKi*_redGenOK*` verbatim!). -/
structure CanonKeyIndKernelSim (S : Setup) (b : QueryBudget) (w cap : ℕ) (hw : 0 < w)
    (R : KeyIndReds) (A : BoundedAdv (KeyIndAdversary S) b) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (keyIndNativeSigDdhAns cap)
        (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
        (sigWire (keyIndGame S)) R.sig w b.q_total A.1.run pk
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (keyIndNativeSigDdhAns cap)
        (canonAuthSigDdhR tightWidths
          (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
        (gdhWire (keyIndGame S)) R.gdh w b.q_total A.1.run (U, V)
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
        (keyIndNativePrimAns cap)
        (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)))
        (shcrYOK P) (shcrWire (keyIndGame S)) R.shcr w b.q_total A.1.run (pk, sk)

/-- Shared Arm-1 (`KeyInd.sig`) `RunEqD` from canonical `KernelSim1`. -/
theorem keyIndSig_runEqD_canon {S : Setup} {b : QueryBudget} {w nAns cap : ℕ}
    (hw : 0 < w) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    {R : OracleRAMTransducer} {A : BoundedAdv (KeyIndAdversary S) b}
    {pk : Bytes} (hpkLen : SigInHonest pk)
    (hSigK : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (keyIndNativeSigDdhAns cap)
      (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (sigWire (keyIndGame S)) R w b.q_total A.1.run pk) :
    let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
    RunEqD (fun _ chal s => CoinUnif (fun m => Js.fwdU m) chal ∧
        ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s)
      (R.eval w RAMMacros.none (sigWire (keyIndGame S)) (fun _ => A.1.run) pk b.q_total)
      ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk) := by
  let fs : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw
  let Js := reSampI pqAuthSigAndDdhIface fs
  let RdSig := canonAuthSigDdhR tightWidths
    (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)))
  let Good₁ : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ chal s =>
    CoinUnif (fun m => Js.fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s
  have hK := kernelSim1_mono_ans (pqAuthSigDdhWireSecW tightWidths) fs
    (fun _ _ _ => keyIndNativeSigDdhAns_of_ansPred hw hwc hnc) RdSig (sigWire (keyIndGame S))
    R w b.q_total A.1.run pk hSigK
  have hWire0 : RunEqD Good₁
      (R.eval w RAMMacros.none (sigWire (keyIndGame S)) (fun _ => A.1.run) pk b.q_total)
      ((reSampR fs RdSig).eval (fun _ => A.1.run) pk) :=
    runEqD_wire_of_kernelSim1 (pqAuthSigDdhWireSecW tightWidths) pqAuthSigDdh_tight_wireCompat
      fs (keyIndSigDdhAnsPred w nAns) RdSig (sigWire (keyIndGame S)) rfl R w b.q_total
      A.1.run pk hK (Good := Good₁) (fun _ _ _ hg => hg.2)
  dsimp only [RdSig] at hWire0
  rw [reSampR_canonAuthSigDdhR_eval tightWidths fs
    (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)))
    (by rw [pqSigDdhToAuthR_clampIn1]; exact redQueriesIn_clampIn1 _ _ (sigKH_toAuth_inRange S b))]
    at hWire0
  have h0 : RunEqD Good₁
      ((reSampR fs (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)))).eval
        (fun _ => A.1.run) pk)
      ((clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)).eval (fun _ => A.1.run) pk) :=
    (runEqD_reSampR fs (pqBaseSampFn_deq w hw)
        (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))) A.1.run pk
        (fun _ _ _ hg => hg.1)).trans
      (runEqD_pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)) A.1.run pk)
  rw [clampIn1_eval _ _ (clampFixedBounded_sig hpkLen)] at h0
  exact hWire0.trans h0

/-- Shared Arm-3 (`KeyInd.gdh`) `RunEqD` from canonical `KernelSim1`. -/
theorem keyIndGdh_runEqD_canon {S : Setup} {b : QueryBudget} {w nAns cap : ℕ}
    (hw : 0 < w) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    {R : OracleRAMTransducer} {A : BoundedAdv (KeyIndAdversary S) b}
    {U V : Bytes} (hUVLen : GdhInHonest (U, V))
    (hGdhK : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (keyIndNativeSigDdhAns cap)
      (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
      (gdhWire (keyIndGame S)) R w b.q_total A.1.run (U, V)) :
    let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
    RunEqD (fun _ chal s => CoinUnif (fun m => Js.fwdU m) chal ∧
        ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s)
      (R.eval w RAMMacros.none (gdhWire (keyIndGame S)) (fun _ => A.1.run) (U, V) b.q_total)
      ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)) := by
  let fs : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw
  let Js := reSampI pqAuthSigAndDdhIface fs
  let RdGdh := canonAuthSigDdhR tightWidths
    (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)))
  let Good₁ : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ chal s =>
    CoinUnif (fun m => Js.fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s
  have hK := kernelSim1_mono_ans (pqAuthSigDdhWireSecW tightWidths) fs
    (fun _ _ _ => keyIndNativeSigDdhAns_of_ansPred hw hwc hnc) RdGdh (gdhWire (keyIndGame S))
    R w b.q_total A.1.run (U, V) hGdhK
  have hWire0 : RunEqD Good₁
      (R.eval w RAMMacros.none (gdhWire (keyIndGame S)) (fun _ => A.1.run) (U, V) b.q_total)
      ((reSampR fs RdGdh).eval (fun _ => A.1.run) (U, V)) :=
    runEqD_wire_of_kernelSim1 (pqAuthSigDdhWireSecW tightWidths) pqAuthSigDdh_tight_wireCompat
      fs (keyIndSigDdhAnsPred w nAns) RdGdh (gdhWire (keyIndGame S)) rfl R w b.q_total
      A.1.run (U, V) hK (Good := Good₁) (fun _ _ _ hg => hg.2)
  dsimp only [RdGdh] at hWire0
  rw [reSampR_canonAuthSigDdhR_eval tightWidths fs
    (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)))
    (by rw [pqSigDdhToAuthR_clampIn1]; exact redQueriesIn_clampIn1 _ _ (gdhKH_toAuth_inRange S b))]
    at hWire0
  have h0 : RunEqD Good₁
      ((reSampR fs (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)))).eval
        (fun _ => A.1.run) (U, V))
      ((clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)).eval (fun _ => A.1.run) (U, V)) :=
    (runEqD_reSampR fs (pqBaseSampFn_deq w hw)
        (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))) A.1.run (U, V)
        (fun _ _ _ hg => hg.1)).trans
      (runEqD_pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)) A.1.run (U, V))
  rw [clampIn1_eval _ _ (clampFixedBounded_gdh (uv := (U, V)) hUVLen)] at h0
  exact hWire0.trans h0

/-- **Unconditional `KeyIndAdvLink` from `CanonKeyIndKernelSim`:**
discharges `kernelSim*_mono_ans` (`keyInd*AnsPred w nAns → keyIndNative*Ans cap`),
`CanonCompInst.reSampR*_canon_*_eval`, `reSampR`/`reSampR2`, `capQ₀`, and `primElimL`. -/
theorem keyIndAdvLink_of_canonKernelSim {S : Setup} {b : QueryBudget} {w nAns cap : ℕ}
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (hSim : CanonKeyIndKernelSim S b w cap hw R A) :
    KeyIndAdvLink S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  let fp : SampFn pqAuthPrimIface := pqBaseSampFn w hw
  let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
  let GoodS : Primitives → ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ _ chal s =>
    CoinUnif (fun m => Js.fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s
  refine Link.keyIndAdvLink_of_armRunEq GoodS GoodS ?_ ?_ ?_ ?_ ?_
  · intro P hP pk hpk
    have hpkLen : SigInHonest pk := by
      obtain ⟨sk0, hsk0⟩ := hpk; exact hsk0 ▸ (hP.x25519Base_len sk0).le
    exact keyIndSig_runEqD_canon hw hwc hnc hpkLen (hSim.sig_kernel pk hpkLen)
  · intro P hP sk
    exact ⟨coinUnif_capChalS_primL _ _ Link.sigCap_coin_false _
        (coinUnif_sigReal P P.isValidDhTriple sk),
      fun _ => True, answersInSInv_keyIndSigReal hP P.isValidDhTriple sk hw h12 h16 _, trivial⟩
  · intro P hP pk sk hkp
    let RdC := canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b))
    obtain ⟨hY₁, hY₂⟩ := reSampR2_authPrim_primBounded (q := b.q_total)
      (q_prim := primQueryBudget S b) fp RdC
      ((CanonComp.canonAuthPrimR2_totalQueries tightWidths (fun _ => rfl) _ b.q_total).le.trans
        ((pqPrimToAuthR2_totalQueries (shcrKeyInd1KeyKindAtomicProg S b) b.q_total).le.trans
          (shcrKeyInd1KeyKindAtomicProg_q_prim S b)))
    have hK := kernelSim2_mono_ans (pqAuthPrimWireSecW tightWidths) fp
      (fun _ _ _ => keyIndNativePrimAns_of_ansPred hw hwc hnc) RdC (shcrYOK P)
      (shcrWire (keyIndGame S)) R.shcr w b.q_total A.1.run (pk, sk) (hSim.shcr_kernel pk sk hkp P hP)
    have hStage := runEqD2_wire_of_kernelSim2
      (Good₁ := fun impl => impl = primBaseImpl P)
      (Good₂ := fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
      (pqAuthPrimWireSecW tightWidths)
      pqAuthPrim_tight_wireCompat fp (keyIndPrimAnsPred w nAns) RdC (shcrYOK P)
      (shcrWire (keyIndGame S)) rfl rfl R.shcr w b.q_total A.1.run (pk, sk) hK ![isPrimQuery₀]
      ![primQueryBudget S b] ![primQueryBudget S b] (capDefault PrimBaseSpec)
      (keyIndPrimAnsPred_default hw h12 h16)
      (fun impl himpl g x u hu => by
        subst himpl; exact keyIndPrimAnsPred_primBaseImpl hP hw h12 h16 g x u hu)
      (fun σ impl₂ s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs
        exact ⟨fun _ => True, answersInSInv_keyIndPrim_capChalS hP hw h12 h16 _, trivial⟩)
      (fun j => by fin_cases j; exact hY₁ _ _)
      (fun m y _ j => by fin_cases j; exact hY₂ m y)
    have hEq1 := reSampR2_canon_shcrK_eval1 S b fp (fun _ => A.1.run) (pk, sk) b.q_total false
    have hEq2 : (fun m y => (reSampR2 fp RdC).eval2 m y b.q_total false) =
        (fun m y => (reSampR2 fp (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b))).eval2
          m y b.q_total false) :=
      funext fun m => funext fun y => reSampR2_canon_shcrK_eval2 S b fp m y b.q_total false
    change RunEqD2 _ _ _ _ _ ((reSampR2 fp RdC).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (reSampR2 fp RdC).eval2 m y b.q_total false) at hStage
    dsimp only [RdC] at hStage hEq1 hEq2
    rw [hEq1, hEq2] at hStage
    have hSamp2 := runEqD2_reSampR2
      (Good₁ := fun impl => impl = primBaseImpl P)
      (Good₂ := fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
      (YOK := shcrYOK P) fp (pqBaseSampFn_deq w hw)
      (fun impl himpl m => by
        subst himpl; dsimp only
        have hsq : simulateQ (primBaseImpl P) (query (Sum.inl m)) =
            primBaseImpl P (Sum.inl m) := by
          change simulateQ (primBaseImpl P) (liftM (OracleSpec.query (Sum.inl m))) = _; simp
        rw [hsq, primBaseImpl_inl])
      (fun σ impl s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs; exact coinUnif_primBaseImpl P)
      (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)) (fun _ => A.1.run) (pk, sk)
      b.q_total b.q_total false
    exact (hStage.trans hSamp2).trans
      (runEqD2_pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b) A.1.run (pk, sk)
        b.q_total b.q_total false)
  · intro P hP U V hUV
    have hUVLen : GdhInHonest (U, V) := by
      obtain ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩⟩ := hUV
      exact ⟨hu0 ▸ (hP.x25519Base_len u0).le, hv0 ▸ (hP.x25519Base_len v0).le⟩
    exact keyIndGdh_runEqD_canon hw hwc hnc hUVLen (hSim.gdh_kernel U V hUVLen)
  · intro P hP sc
    exact ⟨coinUnif_capChalS_primL _ _ Link.gdhCap_coin_false _
        (coinUnif_gdhReal P P.isValidDhTriple sc),
      fun _ => True, answersInSInv_keyIndGdhReal hP P.isValidDhTriple sc hw h12 h16 _, trivial⟩

/-- `UnboundedSide S b w n` specialization of `keyIndAdvLink_of_canonKernelSim` at
`cap := keyIndNIO n = n + 2 ^ 18`. -/
theorem keyIndAdvLink_of_canonUnboundedSide {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (hSim : CanonKeyIndKernelSim S b w (keyIndNIO n) (by have := hs.1.1; omega) R A) :
    KeyIndAdvLink S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  have hw := hs.1.1
  have hw' := hs.1.2
  have hn := hs.2.1
  unfold ramWireMin keyIndNIO at *
  exact keyIndAdvLink_of_canonKernelSim (nAns := n) (by omega) (by omega) (by omega)
    (by omega) (by omega) hSim

end CanonKeyIndLink

/-! ## 4. Canonical `CanonKeyIndCompiled` → `KeyIndUnboundedRAMHyps` / `Form1KeyIndForAbstract` /
`PqxdhKeyIndAbstractδ` -/

section CanonCompiledAssembly

/-- **Named canonicalized `KeyInd` compiler phase & resource package (`CanonKeyIndCompiled`):**
packages a concrete `KeyIndReds` family (whose `RedGenOK1 35` / `RedGenOK 35` on `RAMMacros.none`
are given by `canonKiSig_redGenOK1`, `canonKiGdh_redGenOK1`, and `canonKiShcr_redGenOK2`) together
with `Res1ForAbstract` / `Res2ForAbstract` at `(n, keyIndNIO n)` and `CanonKeyIndKernelSim` at
`cap := keyIndNIO n`.

**Satisfiability witness:** `canonKiSigR`, `canonKiGdhR`, `canonKiShcrR2` compiled via `compileRedB`
/ `compileRed2B` with `listPhaseCodec w 0 0` (`PqMFDescTight` gives `256 * R.descBits ≤ 2 ^ 42 =
keyIndAdviceBudget` on `RAMWordWindow w`; `KindFuelSim` / `KindFuelSim2` yield `CanonKeyIndKernelSim`
from phase codecs, closing `KeyIndAdvLinkSpqr` unconditionally via
`keyIndAdvLink_of_canonUnboundedSide`). -/
structure CanonKeyIndCompiled (D_red : ℕ) (S : Setup) where
  reds : QueryBudget → ℕ → ℕ → KeyIndReds
  sigRes : ∀ b w n, UnboundedSide S b w n →
    Res1ForAbstract D_red S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) (reds b w n).sig (KeyIndAdvOK S b)
  gdhRes : ∀ b w n, UnboundedSide S b w n →
    Res1ForAbstract D_red S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) (reds b w n).gdh (KeyIndAdvOK S b)
  shcrRes : ∀ b w n, UnboundedSide S b w n →
    Res2ForAbstract D_red S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S)) (reds b w n).shcr
      (fun _ => True) (KeyIndAdvOK S b)
  kernelSim : ∀ b w n (hs : UnboundedSide S b w n) (A : BoundedAdv (KeyIndAdversary S) b),
    AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSim S b w (keyIndNIO n) (by have := hs.1.1; omega) (reds b w n) A

/-- Assembles `KeyIndUnboundedRAMHyps D_red S (pqxdhKeyInd1KeyKindCostedSims S).eval` from
`CanonKeyIndCompiled D_red S`, closing the `.link` field (`KeyIndAdvLinkSpqr`) unconditionally. -/
def keyIndUnboundedRAMHyps_of_canonCompiled {D_red : ℕ} {S : Setup}
    (C : CanonKeyIndCompiled D_red S) :
    KeyIndUnboundedRAMHyps D_red S (pqxdhKeyInd1KeyKindCostedSims S).eval (KeyIndAdvOK S) where
  reds := C.reds
  sigRes := C.sigRes
  gdhRes := C.gdhRes
  shcrRes := C.shcrRes
  link b w n hs A hFit := fun P hP _ =>
    keyIndAdvLink_of_canonUnboundedSide hs (C.kernelSim b w n hs A hFit) P hP

/-- Assembles `Form1KeyIndForAbstract D_red S` from `CanonKeyIndCompiled D_red S`. -/
theorem form1KeyIndForAbstract_of_canonCompiled {D_red : ℕ} {S : Setup}
    (C : CanonKeyIndCompiled D_red S) :
    Form1KeyIndForAbstract D_red S :=
  pqxdhKeyIndForAbstract_of_kindHyps D_red S (keyIndUnboundedRAMHyps_of_canonCompiled C)

/-- Assembles trusted `PqxdhKeyIndAbstractδ S` (`keyIndAdviceBudget = 2 ^ 42`) from
`CanonKeyIndCompiled` and `KeyIndTransducerLinks`. -/
theorem pqxdhKeyIndAbstractδ_of_canonCompiled {S : Setup}
    (C : CanonKeyIndCompiled keyIndAdviceBudget S)
    (TL : KeyIndTransducerLinks S keyIndAdviceBudget) :
    PqxdhKeyIndAbstractδ S :=
  pqxdhKeyIndAbstractδ_of_form1 (form1KeyIndForAbstract_of_canonCompiled C) TL

end CanonCompiledAssembly

end Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim
