/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.MainSecurity.BitCodecProofs

/-!
# Foundational `ImplAnsOK` Transport & Restriction Bridges (`PqCanonAuthQueryCapsBase`)

Untrusted proof helper module (`std3` axioms only) extracted from `PqCanonAuthQueryCaps`.
Provides CPS `reSampR_eval_isQueryBoundP`, `restrictAssoc`, `ImplAnsOK`, 1-stage & reachable
2-stage `ImplAnsOK` transport (`res1_assoc_queryCaps_along`, `res2_prim_queryCaps_along`),
and `auSigDdhRestrictImpl` / `auPrimRestrictImpl` / `PrimMid2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRAMTransducer RAMMacros RAMWidthOK
  ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec instBitCodecList natToBits
  ramWireMax restrictAnsAt specAnsAt)
open _root_.MainSecurity.RAMBound (unifAssocBridge)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_uint8_length)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort Comp CostedReduction Env Expr
  GameCodec Iface Mid Ops PB PTag PU32 Sig TwoStageCostedReduction Ty UniformSamplerTag Var
  anyML atomicBaseSamplers consumeFirstML findML foldML handlerImpl iterM mapML pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery AuthResponse BoundedAdv Bytes
  CryptoWellFormedPrimitivesδ HandshakeHdr PreKeyBundleInput PreKeyMsg PrimBaseSpec PrimQuery
  Primitives QueryBudget Setup authMaxMsgLen authMaxWireLen authSpec gdhPrimQueryBudget
  isAuthOnlineQuery isAuthRecvQuery isAuthRoQuery isAuthRoRootQuery isAuthSendQuery isDdhChalQuery
  isGameQuery isPrimQuery isSigChalQuery primQueryBudget primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec authQT authQenc msgKeysT
  pqAuthPrimIface pqAuthSigAndDdhIface preKeyMsgT preKeyMsgV)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts authPrimIfacePrimQueryWeight
  authQueryKind samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin cpaWire gdhWire pqxdhRAMTime shcrWire
  sigWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH cpaKindHandlePostC cpaKindHandlePreC shcrAuth1KeyKindProgH
   shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindHandleH a1g2KindProgH a1s2KindHandleH a1s2KindProgH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireBridge wireCoins
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA unguard unguard_compose)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl map_some_inj simulateQ_liftImpl
  simulateQ_wireRedR wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireChDone wireEval1 wireEval2 wireRun1
  wireRun1_inl wireRun1_inr_succ wireRun1_inr_zero wireRun1_pure wireRunFuel wireRunFuel_inl
  wireRunFuel_inr_succ wireRunFuel_inr_zero wireRunFuel_pure)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin WireQueriesWithin
  compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr wireEval_queriesWithin
  wireRedR_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY simOpt)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2
  totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval1Kernel_transport
  eval2Kernel_transport simulateQ_evalKernel_transport)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay layEnc layEncList tagPay)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc pbLay ptagLay ptagLay_layEnc
  ptagLay_layEnc_hkdf)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagAnsFwd authPTagLay authPTag_ansFwd_dec
  fmTagLay fmTagLay_layEnc_primAnswer msgKeysLay pbLay_layEnc pqAuthPrimAnsBridge
  pqAuthSigDdhAnsBridge sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (mem_support_simOpt' simOpt_lift'
  simOpt_map')
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  Form1Auth1KeyForAbstract GdhInHonest ShcrIn₁Honest ShcrIn₂Honest SigInHonest UnboundedAuthSide
  authNIO gdhChalPreds isGameKind isQueryBoundP_mono_pred liftChalPred pqChalAnsBudget
  pqPrimAnsBudget pqxdhRAMTimeMin sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2 WireCompat pqBaseSampFn
  pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  CanonWidths canonAuthPTag canonAuthPTagQuery canonAuthPrimC canonAuthPrimC_queries canonAuthPrimR2
  canonAuthSigDdhC canonAuthSigDdhQuery canonAuthSigDdhR mapQueryComp pqAuthPrimWireSecW
  pqAuthSigDdhWireSecW tightWidths widenPBE widenPBE_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange a1s2H_inRange
  cpaH_inRange reSampR_canonAuthSigDdhR_eval shcrAH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampIn1
  clampIn1_eval_eq_clamped clampIn2 redQueriesIn2_clampIn2 redQueriesIn_clampIn1
  totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (RedNonStepHoles2NYB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim (CompiledSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (pqAuthSigDdh_tight_wireCompat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG
  auAuthSigDdhCapG_of_shortAnsAt auPTagCapG_of_shortAnsAt isVarAuthPTag layEnc_le_of_shortAnsAt
  nativeAnsAG pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps (isQueryBoundP_simulateQ_restrictAssoc isQueryBoundP_simulateQ_restrictPrim liftStateless restrictAnsAt_eq_restrictAssoc_comp simulateQ_run'_liftStateless wireEval_bind_isRight_queryBound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthChainHonestHyps AuthCkQC AuthCpaQC AuthGdhQC AuthIntQC AuthMkQC AuthQueryCapHyps AuthShcrQC AuthSigQC AuthSimHoleHyps canonAuthHeadlineFuels canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64)

/-! ## 1. CPS `reSampR` Query-Bound Preservation & Along-`restrictAnsAt` `ImplAnsOK` Engine -/

section ImplAnsOKTransport

theorem isQueryBoundP_query_zero {ι : Type} (spec : OracleSpec ι)
    (P : ι → Prop) [DecidablePred P] (q : ι) (hq : ¬ P q) :
    IsQueryBoundP (query (spec := spec) q : OracleComp spec (spec.Range q)) P 0 :=
  PqCanonQueryCaps.isQueryBoundP_query_zero spec P q hq

theorem isQueryBoundP_query_one {ι : Type} (spec : OracleSpec ι)
    (P : ι → Prop) [DecidablePred P] (q : ι) :
    IsQueryBoundP (query (spec := spec) q : OracleComp spec (spec.Range q)) P 1 :=
  PqCanonQueryCaps.isQueryBoundP_query_one spec P q

abbrev restrictAssoc {ιX : Type} {X : OracleSpec ιX}
    [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)] :
    QueryImpl (PrimBaseSpec + X)
      (OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)) :=
  PqCanonQueryCaps.restrictAssoc

abbrev assocPred {ιX : Type} {X : OracleSpec ιX}
    (p : (primSpec + X).Domain → Bool) : (PrimBaseSpec + X).Domain → Bool :=
  PqCanonQueryCaps.assocPred p

/-- Along `impl`, `ansGuard I A` never faults (`none ∉ support`). -/
@[expose] def ImplAnsOK {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι} {spec' : OracleSpec ι'}
    (I : Iface S_sig T) (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (A : AnsPred I) {α : Type} (Z : OracleComp (unifSpec + wireSpec I) α) : Prop :=
  ∀ o ∈ support (simulateQ impl (simulateQ (ansGuard I A) Z).run), o.isSome = true

theorem implAnsOK_pure {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι} {spec' : OracleSpec ι'}
    (I : Iface S_sig T) (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (A : AnsPred I) {α : Type} (a : α) :
    ImplAnsOK I impl A (pure a) := by
  intro o ho
  simp only [simulateQ_pure, OptionT.run_pure, support_pure, Set.mem_singleton_iff] at ho
  subst ho; rfl

/-- View `Ans : AnsPred I` as an `AnsPred (reSampI I f)` (tags, domains, codomains agree by `rfl`). -/
abbrev reSampAns {S_sig : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
    (f : SampFn I) (Ans : AnsPred I) : AnsPred (reSampI I f) :=
  Ans

open Classical in
/-- Every outcome in `support (simulateQ impl Z)` lies in `gsupp I ShortY Z` whenever `impl` emits
only `ShortY`-satisfying answers on `.inr` queries and valid coins on `.inl` queries. -/
theorem support_simulateQ_subset_gsupp {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} (I : Iface S_sig T)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (ShortY : AnsPred I)
    (hShort : ∀ g x y, y ∈ support (impl (.inr ⟨g, x⟩)) → ShortY g x y)
    {α : Type} (Z : OracleComp (unifSpec + wireSpec I) α) :
    support (simulateQ impl Z) ⊆ gsupp I ShortY Z := by
  induction Z using OracleComp.inductionOn with
  | pure a =>
    intro x hx
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simp [gsupp]
  | query_bind t mx ih =>
    intro z hz
    rcases t with u | ⟨g, x⟩
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        mem_support_bind_iff] at hz
      obtain ⟨v, _, hz'⟩ := hz
      simp only [gsupp, Set.mem_ofPred_eq]
      rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
      exact ⟨v, by simp only [support_liftM]; exact ⟨v, rfl⟩, ih v hz'⟩
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz'⟩ := hz
      have hyS : ShortY g x y := hShort g x y hy
      simp only [gsupp, Set.mem_ofPred_eq]
      change some z ∈ support (simulateQ (ansGuard I ShortY)
        (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx)).run
      rw [run_simulateQ_ansGuard_inr, mem_support_bind_iff]
      refine ⟨y, by simp only [support_liftM]; exact ⟨y, rfl⟩, ?_⟩
      have hih := ih y hz'
      simp only [gsupp, Set.mem_ofPred_eq] at hih
      simpa only [hyS, ↓reduceIte] using hih

open Classical in
/-- Derive `ImplAnsOK I impl A Z` from `GuardedQueriesWithin I ShortY Q (fun _ => 0) rem Z` whenever
`impl` unconditionally satisfies `ShortY` and `Q g x → ShortY g x y → A g x y`. -/
theorem implAnsOK_of_shortQ {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} (I : Iface S_sig T)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (ShortY A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hShort : ∀ g x y, y ∈ support (impl (.inr ⟨g, x⟩)) → ShortY g x y)
    (hQA : ∀ g x y, Q g x → ShortY g x y → A g x y)
    {α : Type} (Z : OracleComp (unifSpec + wireSpec I) α) {rem : ℕ}
    (hQ : GuardedQueriesWithin I ShortY Q (fun _ => 0) rem Z) :
    ImplAnsOK I impl A Z := by
  induction Z using OracleComp.inductionOn generalizing rem with
  | pure a => exact implAnsOK_pure I impl A a
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · unfold GuardedQueriesWithin at hQ
      rw [run_simulateQ_ansGuard_inl] at hQ
      simp only [WireQueriesWithin, construct_query_bind] at hQ
      intro o ho
      have hStep : simulateQ impl (simulateQ (ansGuard I A)
            (liftM ((unifSpec + wireSpec I).query (Sum.inl u)) >>= mx)).run =
          impl (.inl u) >>= fun v => simulateQ impl (simulateQ (ansGuard I A) (mx v)).run := by
        simp [ansGuard]
      rw [hStep, mem_support_bind_iff] at ho
      obtain ⟨v, _, ho'⟩ := ho
      exact ih v (hQ v) o ho'
    · unfold GuardedQueriesWithin at hQ
      rw [run_simulateQ_ansGuard_inr] at hQ
      simp only [WireQueriesWithin, construct_query_bind] at hQ
      obtain ⟨_, hqx, hcont⟩ := hQ
      intro o ho
      have hStep : simulateQ impl (simulateQ (ansGuard I A)
            (liftM ((unifSpec + wireSpec I).query (Sum.inr ⟨g, x⟩)) >>= mx)).run =
          impl (.inr ⟨g, x⟩) >>= fun y =>
            if A g x y then simulateQ impl (simulateQ (ansGuard I A) (mx y)).run
            else pure none := by
        rw [run_simulateQ_ansGuard_inr, simulateQ_bind, simulateQ_spec_query]
        refine bind_congr fun y => ?_
        by_cases hAy : A g x y <;> simp [hAy]
      rw [hStep, mem_support_bind_iff] at ho
      obtain ⟨y, hy, ho'⟩ := ho
      have hyS : ShortY g x y := hShort g x y hy
      have hAy : A g x y := hQA g x y hqx hyS
      simp only [hAy, ↓reduceIte] at ho'
      have hcy : GuardedQueriesWithin I ShortY Q (fun _ => 0) (rem - 0) (mx y) := by
        have := hcont y; simp only [hyS, ↓reduceIte] at this; exact this
      exact ih y hcy o ho'

open Classical in
theorem simulateQ_ansGuard_of_implAnsOK {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} (I : Iface S_sig T)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (A : AnsPred I) {α : Type} (Z : OracleComp (unifSpec + wireSpec I) α)
    (hOK : ImplAnsOK I impl A Z) :
    simulateQ impl (simulateQ (ansGuard I A) Z).run = Option.some <$> simulateQ impl Z := by
  induction Z using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    unfold ImplAnsOK at hOK
    rcases t with u | ⟨g, x⟩
    · have hStep : simulateQ impl (simulateQ (ansGuard I A)
            (liftM ((unifSpec + wireSpec I).query (Sum.inl u)) >>= mx)).run =
          impl (.inl u) >>= fun v => simulateQ impl (simulateQ (ansGuard I A) (mx v)).run := by
        simp [ansGuard]
      rw [hStep] at hOK ⊢
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, map_bind]
      refine bind_congr_of_forall_mem_support _ fun v hv => ih v fun o ho => ?_
      exact hOK o (by rw [mem_support_bind_iff]; exact ⟨v, hv, ho⟩)
    · have hStep : simulateQ impl (simulateQ (ansGuard I A)
            (liftM ((unifSpec + wireSpec I).query (Sum.inr ⟨g, x⟩)) >>= mx)).run =
          impl (.inr ⟨g, x⟩) >>= fun y =>
            if A g x y then simulateQ impl (simulateQ (ansGuard I A) (mx y)).run
            else pure none := by
        rw [run_simulateQ_ansGuard_inr, simulateQ_bind, simulateQ_spec_query]
        refine bind_congr fun y => ?_
        by_cases hAy : A g x y <;> simp [hAy]
      rw [hStep] at hOK ⊢
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, map_bind]
      refine bind_congr_of_forall_mem_support _ fun y hy => ?_
      by_cases hAy : A g x y
      · simp only [hAy, ↓reduceIte]
        exact ih y fun o ho => hOK o (by
          rw [mem_support_bind_iff]
          exact ⟨y, hy, by simpa only [hAy, ↓reduceIte] using ho⟩)
      · exfalso
        have := hOK none (by
          rw [mem_support_bind_iff]
          exact ⟨y, hy, by simp [hAy]⟩)
        simp at this

theorem eq_of_implA_along {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι} {spec' : OracleSpec ι'}
    {I : Iface S_sig T} (A : AnsPred I)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    {α : Type} (d : α) {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I A) X = simulateQ (implA I A) Y)
    (hOK : ImplAnsOK I impl A Y) :
    simulateQ impl X = simulateQ impl Y := by
  have h1 : (simulateQ (ansGuard I A) X).run = (simulateQ (ansGuard I A) Y).run := by
    have h1' : simulateQ (ansGuard I A) X = simulateQ (ansGuard I A) Y := by
      rw [← unguard_compose A, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, h]
    exact congrArg OptionT.run h1'
  have hOKX : ImplAnsOK I impl A X := by
    unfold ImplAnsOK at hOK ⊢
    rwa [h1]
  have h2 := congrArg (simulateQ impl) h1
  rw [simulateQ_ansGuard_of_implAnsOK I impl A X hOKX,
    simulateQ_ansGuard_of_implAnsOK I impl A Y hOK] at h2
  exact map_some_inj d h2

theorem bind_eq_of_coup_implA_along {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} {I : Iface S_sig T} (A : AnsPred I)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (hOK : ImplAnsOK I impl A Y)
    (f : α → OracleComp spec' γ) (g : β → OracleComp spec' γ)
    (hfg : ∀ a b, b ∈ support (simulateQ impl Y) → Rel a b → f a = g b) :
    (simulateQ impl X >>= f) = (simulateQ impl Y >>= g) := by
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  let K : OracleComp (unifSpec + wireSpec I) (Option (α × β)) := (simOpt (unguard I A) J).run
  have hproj : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      Option.map pr <$> K = (simulateQ (ansGuard I A) Z0).run := by
    intro δ pr Z0 hpr
    have h1 : pr <$> simOpt (unguard I A) J = simulateQ (ansGuard I A) Z0 := by
      rw [simOpt_map', hpr, simOpt_lift', ← QueryImpl.simulateQ_compose, unguard_compose]
    have h2 := congrArg OptionT.run h1
    rwa [OptionT.run_map] at h2
  have hYMap : Option.map Prod.snd <$> simulateQ impl K =
      simulateQ impl (simulateQ (ansGuard I A) Y).run := by
    rw [← simulateQ_map, hproj Prod.snd Y hJ2]
  have hXMap : Option.map Prod.fst <$> simulateQ impl K =
      simulateQ impl (simulateQ (ansGuard I A) X).run := by
    rw [← simulateQ_map, hproj Prod.fst X hJ1]
  have hNoNoneK : ∀ z ∈ support (simulateQ impl K), z.isSome = true := by
    intro z hz
    rcases z with _ | ⟨a, b⟩
    · exfalso
      have hm : (none : Option β) ∈ support (Option.map Prod.snd <$> simulateQ impl K) := by
        rw [support_map]
        exact ⟨none, hz, rfl⟩
      rw [hYMap] at hm
      have := hOK none hm
      simp at this
    · rfl
  have hOKX : ImplAnsOK I impl A X := by
    intro o ho
    rw [← hXMap, support_map] at ho
    obtain ⟨z, hz, rfl⟩ := ho
    rcases z with _ | ⟨a, b⟩
    · have := hNoNoneK none hz; simp at this
    · rfl
  have hZX : Option.map Prod.fst <$> simulateQ impl K = Option.some <$> simulateQ impl X := by
    rw [hXMap, simulateQ_ansGuard_of_implAnsOK I impl A X hOKX]
  have hZY : Option.map Prod.snd <$> simulateQ impl K = Option.some <$> simulateQ impl Y := by
    rw [hYMap, simulateQ_ansGuard_of_implAnsOK I impl A Y hOK]
  let D : OracleComp spec' γ := simulateQ impl X >>= f
  have hrw : ∀ {δ : Type} (Z0 : OracleComp (unifSpec + wireSpec I) δ)
      (h : δ → OracleComp spec' γ),
      simulateQ impl Z0 >>= h =
        (Option.some <$> simulateQ impl Z0) >>= fun o : Option δ => o.elim D h := by
    intro δ Z0 h
    rw [bind_map_left]
    rfl
  rw [hrw X f, hrw Y g, ← hZX, ← hZY, bind_map_left, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  rcases z with _ | ⟨a, b⟩
  · have := hNoNoneK none hz; simp at this
  · have hbSome : some b ∈ support (Option.map Prod.snd <$> simulateQ impl K) := by
      rw [support_map]
      exact ⟨some (a, b), hz, rfl⟩
    rw [hZY, support_map] at hbSome
    obtain ⟨b', hbY, hbEq⟩ := hbSome
    cases hbEq
    have hzK : some (a, b) ∈ support K := by
      rw [← simulateQ_run'_liftStateless impl K] at hz
      exact support_simulateQ_run'_subset (n := OracleComp spec') (liftStateless impl) K () hz
    exact hfg a b hbY (hJR (a, b) (mem_support_simOpt' (unguard I A) J hzK))

theorem res1_assoc_queryCaps_along {ιG ιX : Type} {G : OracleSpec.{0, 0} ιG}
    {X : OracleSpec.{0, 0} ιX} [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)]
    {I : Iface pqAtomicSig (PrimBaseSpec + X)}
    (B_ws : WireSec (primSpec + X) (PrimBaseSpec + X) I)
    (hCompat : WireCompat B_ws (unifAssocBridge primSpec X))
    (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G (primSpec + X) (PrimBaseSpec + X) rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    {numClasses : ℕ} (ps : Fin numClasses → (primSpec + X).Domain → Bool)
    (caps : Fin numClasses → ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B_ws f Ans Rd wire R w qFuel oa x)
    (hOK : ImplAnsOK (reSampI I f) (restrictAssoc (X := X) ∘ₛ wireBridge (reSampI I f))
      (reSampAns f Ans) (wireRedR (reSampR f Rd) (fun _ => oa) x))
    (hEval : ∀ j : Fin numClasses,
      IsQueryBoundP ((reSampR f Rd).eval (fun _ => oa) x)
        (fun t => assocPred (ps j) t = true) (caps j))
    (j : Fin numClasses) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + X) pqChalAnsBudget)
        (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) (ps j) q = true)
      (caps j) :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    let J := reSampI I f
    let e := (B_ws.reSamp f).wireIso
    let impl₀ := restrictAnsAt (spec := primSpec + X) pqChalAnsBudget
    rw [simulateQ_evalKernel_transport e R w RAMMacros.none wire (wireBridgeT J)
      (fun _ => oa) x qFuel]
    have hBr : impl₀ ∘ₛ e.impl = restrictAssoc (X := X) ∘ₛ wireBridge J := by
      funext q
      show simulateQ impl₀ (e.impl q) = simulateQ (restrictAssoc (X := X)) (wireBridge J q)
      rw [show impl₀ = restrictAssoc (X := X) ∘ₛ (unifAssocBridge primSpec X).toQueryImpl from
            restrictAnsAt_eq_restrictAssoc_comp,
          QueryImpl.simulateQ_compose,
          show simulateQ (unifAssocBridge primSpec X).toQueryImpl (e.impl q) = wireBridge J q from
            B_ws.reSamp_bridgeCompat f hCompat q]
    have hOK' : ImplAnsOK J (impl₀ ∘ₛ e.impl) (reSampAns f Ans)
        (wireRedR (reSampR f Rd) (fun _ => oa) x) := by
      rwa [hBr]
    have hEq := eq_of_implA_along (I := J) (reSampAns f Ans) (impl₀ ∘ₛ e.impl)
      wire.cOut.defaultVal hSim hOK'
    rw [hEq, hBr, QueryImpl.simulateQ_compose, simulateQ_wireRedR]
    exact isQueryBoundP_simulateQ_restrictAssoc (ps j) _ (hEval j)

theorem res2_prim_queryCaps_along {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    (B_ws : WireSec primSpec PrimBaseSpec pqAuthPrimIface) (f : SampFn pqAuthPrimIface)
    (Ans : AnsPred pqAuthPrimIface)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn .unit .bool ch rIn2 out)
    {YOK : rIn2.denote → Prop}
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec rIn.denote ch.denote rIn2.denote
      Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (w qFuel q_prim : ℕ)
    (hTot : (reSampR2 f Rd).totalQueries (I := reSampI pqAuthPrimIface f)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight qFuel ≤ q_prim)
    (oa : OracleComp (unifSpec + G) Bool) (hqOa : oa.IsQueryBoundP (fun q => q.isRight = true) qFuel)
    (x₁ : rIn.denote) (x₂ : rIn2.denote) (hx₂ : YOK x₂)
    (hSim : KernelSim2 B_ws f Ans Rd YOK wire R w qFuel oa x₁)
    (hOK₁ : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ImplAnsOK (reSampI pqAuthPrimIface f)
        (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ (B_ws.reSamp f).wireIso.impl)
        (reSampAns f Ans)
        (wireEval1 (reSampR2 f Rd) (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal))
    (hOK₂ : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ∀ cm ∈ support (simulateQ
        (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ (B_ws.reSamp f).wireIso.impl)
        (wireEval1 (reSampR2 f Rd) (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal)),
        ImplAnsOK (reSampI pqAuthPrimIface f)
          (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ (B_ws.reSamp f).wireIso.impl)
          (reSampAns f Ans)
          (wireEval2 (reSampR2 f Rd) cm.2 x₂ qFuel wire.cAOut.defaultVal)) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true)
      q_prim :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    let J := reSampI pqAuthPrimIface f
    let e := (B_ws.reSamp f).wireIso
    let impl₀ := restrictAnsAt (spec := primSpec) pqPrimAnsBudget
    obtain ⟨RelMid, hC, hStage2⟩ := hSim
    have hLHS : simulateQ impl₀
        (do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
          R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel) =
        (simulateQ (impl₀ ∘ₛ e.impl)
          (R.eval1Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
            (fun _ => oa) x₁ qFuel) >>= fun p =>
          simulateQ (impl₀ ∘ₛ e.impl)
            (R.eval2Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
              p.2 x₂ qFuel)) := by
      rw [simulateQ_bind, eval1Kernel_transport e R w RAMMacros.none wire (wireBridgeT J)
        (wireBridgeT J), ← QueryImpl.simulateQ_compose]
      refine bind_congr fun p => ?_
      rcases p with ⟨_, mid⟩
      dsimp only
      rw [eval2Kernel_transport e R w RAMMacros.none wire (wireBridgeT J) (wireBridgeT J),
        ← QueryImpl.simulateQ_compose]
    rw [hLHS]
    have hEq := bind_eq_of_coup_implA_along (I := J) Ans (impl₀ ∘ₛ e.impl) hC hOK₁
      (fun p => simulateQ (impl₀ ∘ₛ e.impl)
        (R.eval2Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
          p.2 x₂ qFuel))
      (fun q => simulateQ (impl₀ ∘ₛ e.impl)
        (wireEval2 (reSampR2 f Rd) q.2 x₂ qFuel wire.cAOut.defaultVal))
      (fun p q hqSup hRel =>
        eq_of_implA_along (I := J) Ans (impl₀ ∘ₛ e.impl) wire.cOut.defaultVal
          (hStage2 p.2 q.2 hRel.2 x₂ hx₂) (hOK₂ q hqSup))
    rw [hEq]
    have hRHS : (simulateQ (impl₀ ∘ₛ e.impl)
        (wireEval1 (reSampR2 f Rd) (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal) >>= fun q =>
        simulateQ (impl₀ ∘ₛ e.impl)
          (wireEval2 (reSampR2 f Rd) q.2 x₂ qFuel wire.cAOut.defaultVal)) =
        simulateQ (impl₀ ∘ₛ e.impl) (do
          let (_, m) ← wireEval1 (reSampR2 f Rd) (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal
          wireEval2 (reSampR2 f Rd) m x₂ qFuel wire.cAOut.defaultVal) := by
      rw [simulateQ_bind]
    rw [hRHS]
    exact (isQueryBoundP_simulateQ_restrictPrim e _
      (wireEval_bind_isRight_queryBound (reSampR2 f Rd) authPrimIfacePrimQueryWeight
        samplerZeroQueryWeight (fun _ => le_rfl) (fun _ => oa) (fun _ => hqOa) x₁ x₂
        wire.cAOut.defaultVal)).mono hTot

end ImplAnsOKTransport

/-! ## 2. Parametric-`cap` `ShortAnsAt` Abstract Interpretation Across All 4 Real `Auth` Reductions -/

/-- Variable-tag answer-budget guard on `pqAuthSigAndDdhIface` (trivial on all 15 fixed `AuthPTag`s
and on all `sig`/`ddh` challenger queries; requires `pqChalAnsBudget ≤ cap` on the 4 variable
SPQR/AEAD tags). -/
@[expose] def AuSigVarBudLe (cap : ℕ) (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) : Prop :=
  (match g with | .inl t => isVarAuthPTag t | .inr _ => false) = true →
    pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ g x) ≤ cap

/-- Variable-tag answer-budget guard on `pqAuthPrimIface` (trivial on all 15 fixed `AuthPTag`s;
requires `pqPrimAnsBudget (t.enc x) ≤ cap` on the 4 variable SPQR/AEAD tags). -/
@[expose] def AuPrimVarBudLe (cap : ℕ) (t : AuthPTag) (x : t.dom.denote) : Prop :=
  isVarAuthPTag t = true → pqPrimAnsBudget (t.enc x) ≤ cap

/-- Exact `ShortAnsAt primSpec pqPrimAnsBudget` pullback on `pqAuthPrimIface`. -/
@[expose] def AuPrimShortY : AnsPred pqAuthPrimIface :=
  fun t x y => ShortAnsAt primSpec pqPrimAnsBudget
    (pqAuthPrimAnsBridge.toQ t x) (pqAuthPrimAnsBridge.ansFwd t x y)

/-- Exact `ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget` pullback on `pqAuthSigAndDdhIface`. -/
@[expose] def AuSigDdhShortY : AnsPred pqAuthSigAndDdhIface :=
  fun g x y => ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
    (pqAuthSigDdhAnsBridge.toQ g x) (pqAuthSigDdhAnsBridge.ansFwd g x y)

/-- Parametric answer-bit cap sufficient for all 4 `Auth` reductions under `AllGameQueriesFit n`
(`≤ authAnsCap = 2 ^ 23` whenever `n ≤ ramWireMax = 2 ^ 20`, and `≤ 2 ^ 133` at `n = 2 ^ 130 + 2 ^ 18`
with **zero** `n ≤ ramWireMax` assumption). -/
@[expose] def authMinAnsCap (n : ℕ) : ℕ := 4 * n + 3952178

theorem authMinAnsCap_le_authAnsCap {n : ℕ} (hn : n ≤ ramWireMax) :
    authMinAnsCap n ≤ authAnsCap := by
  unfold authMinAnsCap authAnsCap ramWireMax at *; omega

theorem authMinAnsCap_le_regimeB : authMinAnsCap (2 ^ 130 + 2 ^ 18) ≤ 2 ^ 133 := by
  unfold authMinAnsCap; norm_num

theorem auSide_w_pos {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : 0 < w := by
  have := hs.1.1; omega

theorem encode_bytes_length (bs : Bytes) : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  change (instBitCodecList.encodeList bs).length = 9 * bs.length + 1
  induction bs with
  | nil => rfl
  | cons _ bs ih =>
    simp only [instBitCodecList.encodeList, List.length_cons, List.length_append,
      encode_uint8_length, ih]
    omega

section SigDdhRestrictImpl
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface

@[expose] def auSigDdhRestrictImpl (w : ℕ) (hw : 0 < w) :
    QueryImpl (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)))
      (OracleComp (unifSpec + specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)) :=
  restrictAssoc (X := sigAndDdhSpec) ∘ₛ
    wireBridge (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))

theorem auSigDdhRestrictImpl_shortY {w : ℕ} (hw : 0 < w)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hy : y ∈ support (auSigDdhRestrictImpl w hw (.inr ⟨g, x⟩))) :
    AuSigDdhShortY g x y := by
  let J := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
  have h1 : auSigDdhRestrictImpl w hw (.inr ⟨g, x⟩) =
      J.dec g x <$> restrictAssoc (X := sigAndDdhSpec) (J.enc g x) := by
    change simulateQ (restrictAssoc (X := sigAndDdhSpec))
      (J.dec g x <$> liftM ((PrimBaseSpec + sigAndDdhSpec).query (J.enc g x))) = _
    rw [simulateQ_map, simulateQ_spec_query]
  have hy' : y ∈ support (J.dec g x <$> restrictAssoc (X := sigAndDdhSpec) (J.enc g x)) :=
    h1 ▸ hy
  rw [support_map] at hy'
  obtain ⟨a, ha, rfl⟩ := hy'
  clear h1 hy
  rcases g with t | (m | ⟨⟩)
  · dsimp only [J, reSampI, pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface] at a ha ⊢
    change a ∈ support (Subtype.val <$> _) at ha
    rw [support_map] at ha
    obtain ⟨⟨u, hu⟩, -, rfl⟩ := ha
    unfold AuSigDdhShortY
    change ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget (.inl (t.enc x))
      (authPTagAnsFwd t x (t.dec x u))
    rw [authPTag_ansFwd_dec t x u]
    exact hu
  · dsimp only [J, reSampI, pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface,
      SignalPqxdh.Costed.sigAndDdhOracle] at a ha ⊢
    change a ∈ support (Subtype.val <$> _) at ha
    rw [support_map] at ha
    obtain ⟨⟨u, hu⟩, -, rfl⟩ := ha
    exact hu
  · dsimp only [J, reSampI, pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface,
      SignalPqxdh.Costed.sigAndDdhOracle] at a ha ⊢
    change a ∈ support (Subtype.val <$> _) at ha
    rw [support_map] at ha
    obtain ⟨⟨u, hu⟩, -, rfl⟩ := ha
    exact hu

end SigDdhRestrictImpl

@[expose] def auPrimRestrictImpl (w : ℕ) (hw : 0 < w) :
    QueryImpl (unifSpec + wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
      (OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget)) :=
  letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw)).domCodec
  letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw)).pairCodec
  restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ
    ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw)).wireIso.impl

theorem auPrimRestrictImpl_shortY {w : ℕ} (hw : 0 < w)
    (t : AuthPTag) (x : t.dom.denote) (y : t.cod.denote)
    (hy : y ∈ support (auPrimRestrictImpl w hw (.inr ⟨t, x⟩))) :
    AuPrimShortY t x y :=
  letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw)).domCodec
  letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw)).pairCodec
  by
    let e := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw)).wireIso
    have h1 : auPrimRestrictImpl w hw (.inr ⟨t, x⟩) =
        (fun v : { a : primSpec.Range (e.toQ ⟨t, x⟩) //
          ShortAnsAt primSpec pqPrimAnsBudget (e.toQ ⟨t, x⟩) a } =>
            e.ansBack ⟨t, x⟩ v.1) <$>
          (query (spec := unifSpec + specAnsAt primSpec pqPrimAnsBudget)
            (.inr (e.toQ ⟨t, x⟩)) :
            OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget) _) := by
      change simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (e.ansBack ⟨t, x⟩ <$>
          (liftM ((unifSpec + primSpec).query (Sum.inr (e.toQ ⟨t, x⟩))) :
            OracleComp (unifSpec + primSpec) (primSpec.Range (e.toQ ⟨t, x⟩)))) = _
      rw [simulateQ_map, simulateQ_spec_query]
      simp [restrictAnsAt, Functor.map_map]
    rw [h1, support_map] at hy
    obtain ⟨⟨a, ha⟩, -, rfl⟩ := hy
    unfold AuPrimShortY
    change ShortAnsAt primSpec pqPrimAnsBudget (t.enc x) (authPTagAnsFwd t x (t.dec x a))
    rw [authPTag_ansFwd_dec t x a]
    exact ha

@[expose, reducible] def PrimMid2 (S : Setup) (w : ℕ) (hw : 0 < w) {rIn ch rIn2 out : Ty pqAtomicSig}
    (R0 : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      rIn .unit .bool ch rIn2 out) : Type :=
  ch.denote × Mid (authSpec S) Bool
    (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0)).π.denote
    (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0)).σ.denote
    ch.denote

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase
