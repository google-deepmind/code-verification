/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts

/-!
# Shared Base Bridges & `LegWP` State Invariants for `PQ-AU-RES-ck` (`AuthCkResBase`)
Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only). Conjoined-guard
`PhaseOKG` halting/honest-run/`evalKernel` bridges, `CkHonestSt`, `ckHonestSt_raw_init`, and `LegWP`
combinators for `AuthCkRes`.
-/

public section
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase

open Classical (propDecidable)
open OracleComp (IsQueryBoundP construct_query_bind)
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMMacros RAMProgram RAMSnapshot
  ShortAnsAt TransducerWireSpec evalRAMPhase ramLoad ramRunPhase restrictAnsAt specAnsAt wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops PB Sig Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery AuthResponse Bytes PreKeyMsg QueryBudget Setup authSpec
  kyberCtLen kyberPkLen primImpl primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec msgKeysOfV pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B PTag authRT authRdec pqPrimIface pqSig pqxdhOps preKeyMsgV)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext RSF RSH aRecvUnfresh ahsBase ahsUpd
  ahsfHybrid asOpkEntries asPrincipals asRoCache asRootRoCache asSpkBundles authHybridStateFixedTy
  authHybridStateTy authRespTy authStateTy bindV bytesLen caseOptV caseSumV drKeyTy eCaseOpt eMap
  emptyAuthHybridStFixedE finishAuthHybridSendHC finishAuthRecvCkC finishSendArgsTy handshakeHdrTy
  hdrKemCt hkdfRoC iasCk1_1 iasDrKey iasRk1 idealAuthSessionTy idealShadowTy letV natEq opkEntryTy
  peIkAPk pkmAeadCt pkmHdr pkmPqRatchetMsg preKeyMsgTy prepareAuthHybridRecvHC preparedAuthRecvTy
  prfCkInitDslK prfCkStTy principalEntryTy queryPrim recvFinishResTy recvFinishTagRunC
  recvFinishTagTy recvQTy rootRoC sampAtCkC sampCkPairC samplePrim spkBundleEntryTy stUpd v)
open Computational.Proofs.SignalPqxdh.AtomicLift (authRdec_embedVal embedEnv embedTy
  embedVal_projVal mapComp projVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  roBothAvlTy roListAtomicTy roRootListAtomicTy syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowFstC
  shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCk1KeyKindProgH
  prfCkKindFinishC prfCkKindHandleC prfCkKindInitC shA)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ansGuard gsupp guardRun
  numRegs wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.Simulation (map_some_inj wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA unguard_compose)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInQ GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr
  simulateQ_ansGuard_run_q wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso simulateQ_evalKernel_transport)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (aeadDec_byte_len_le aeadEnc_byte_len_le
  authResponse_shortAns_of_queryFit chainKdf_byte_lens shortAnsAt_singleOracleSigma_iff
  sigSign_byte_len)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere supportWhere
  supportWhere_eq_support_simulateQ supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPrimC
  canonAuthPrimR tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE_eval clampFixedVal
  clampIn1 clampPhase1 needsClamp queriesIn_clampPhase1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (PrimAnsHonest RAMPhaseHaltsAt
  liftChalPred supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_where
  ramPhaseHaltsAt_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  answersInQ_implWhere compQFit_true evalRAMPhase_honest_wireIso guardedQueriesWithin_of_compOK_eq
  ramPhaseHaltsAt_wireIso ramRunPhase_where_queries_le rightQueriesWithin_map_iff
  rightQueriesWithin_query_inl rightQueriesWithin_query_inr rightQueriesWithin_simulateQ_of_guarded
  shortAnsAt_wireIso_iff simulateQ_of_compOK_eq_q touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (answersInQ_restrictAnsAt_wireSec
  isQueryBoundP_simulateQ_restrictAnsAt_wireSec wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32
  RoBothAvlInv mem_gsupp_pure_iff roBothAvlInv_empty syncRoBothC_preserves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (DrKey32 NoVarLenPrimB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2 (CanonGuardOK
  gsupp_canonPrimReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG (pqBaseSampFn_support_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegDomShort LegWP SampOk legWP_prf_hkdfRoC
  legWP_prf_rootRoC legWP_sound legWP_triv_of_noVarLen pullAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (supportWhere_sub_ans_of_guardedQueriesWithin
  wireAnsPred)

attribute [local instance] propDecidable

/-! ## 1. Conjoined-Guard (`P ∧ Ans`) Phase Halting, Honest-Run, & `evalKernel` Bridges -/
section GuardAndBridge
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}

private theorem guardRun_pure_none {I : Iface S₀ T} (P : AnsPred I) {α : Type} :
    guardRun I P (pure none : OracleComp (unifSpec + wireSpec I) (Option α)) = pure none := by
  unfold guardRun; simp
private theorem guardRun_inl {I : Iface S₀ T} (B : AnsPred I) {α : Type} (u : unifSpec.Domain)
    (mx : (unifSpec + wireSpec I).Range (.inl u) → OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I B (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inl u)) >>= fun z => guardRun I B (mx z) := by
  unfold guardRun; rw [run_simulateQ_ansGuard_inl, bind_assoc]
private theorem guardRun_inr {I : Iface S₀ T} (B : AnsPred I) {α : Type} (g : I.Tag) (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) → OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I B (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= fun y =>
        if B g x y then guardRun I B (mx y) else pure none := by
  unfold guardRun; rw [run_simulateQ_ansGuard_inr, bind_assoc]
  exact congrArg (_ >>= ·) (funext fun y => by by_cases hy : B g x y <;> simp [hy])
private theorem guardRun_and (I : Iface S₀ T) (P A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I (fun g x y => P g x y ∧ A g x y) oa = guardRun I P (guardRun I A oa) := by
  induction oa using OracleComp.inductionOn with
  | pure o => cases o <;> simp [guardRun]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [guardRun_inl, guardRun_inl, guardRun_inl]; exact congrArg (_ >>= ·) (funext ih)
      · rw [guardRun_inr, guardRun_inr, guardRun_inr]; refine congrArg (_ >>= ·) (funext fun y => ?_)
        by_cases hP : P g x y <;> by_cases hA : A g x y
        · simp [hP, hA, ih y]
        · simp only [hP, hA, and_false, ↓reduceIte, guardRun_pure_none]
        · simp [hP, hA]
        · simp [hP, hA]
private theorem map_option_guardRun (I : Iface S₀ T) (P : AnsPred I) {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    Option.map f <$> guardRun I P oa = guardRun I P (Option.map f <$> oa) := by
  induction oa using OracleComp.inductionOn with
  | pure o => cases o <;> simp [guardRun]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [map_bind, guardRun_inl, guardRun_inl, map_bind]; exact congrArg (_ >>= ·) (funext ih)
      · rw [map_bind, guardRun_inr, guardRun_inr, map_bind]; refine congrArg (_ >>= ·) (funext fun y => ?_)
        by_cases hP : P g x y <;> simp [hP, ih y]
private theorem run_ansGuard_eq_guardRun_some (I : Iface S₀ T) (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    (simulateQ (ansGuard I A) oa).run = guardRun I A (some <$> oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [guardRun]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [map_bind, guardRun_inl, run_simulateQ_ansGuard_inl]; exact congrArg (_ >>= ·) (funext ih)
      · rw [map_bind, guardRun_inr, run_simulateQ_ansGuard_inr]
        exact congrArg (_ >>= ·) (funext fun y => by by_cases hA : A g x y <;> simp [hA, ih y])
private theorem wireEvalA_and (I : Iface S₀ T) (P A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (ρ : Env Γ) :
    wireEvalA I (fun g x y => P g x y ∧ A g x y) cm ρ = guardRun I P (wireEvalA I A cm ρ) := by
  unfold wireEvalA; rw [run_ansGuard_eq_guardRun_some, run_ansGuard_eq_guardRun_some, guardRun_and]
private theorem compOK_guardRun_and {I : Iface S₀ T} {P A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {Fz : OracleComp (unifSpec + wireSpec I) (Option (t.denote × β))}
    (hEqA : Option.map Prod.fst <$> guardRun I A Fz = wireEvalA I A cm ρ) :
    Option.map Prod.fst <$> guardRun I (fun g x y => P g x y ∧ A g x y) Fz =
      wireEvalA I (fun g x y => P g x y ∧ A g x y) cm ρ := by
  rw [guardRun_and, map_option_guardRun, hEqA, wireEvalA_and]
private theorem run_ansGuard_and_eq {I : Iface S₀ T} {P A : AnsPred I} {α : Type}
    {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : (simulateQ (ansGuard I A) X).run = (simulateQ (ansGuard I A) Y).run) :
    (simulateQ (ansGuard I (fun g x y => P g x y ∧ A g x y)) X).run =
      (simulateQ (ansGuard I (fun g x y => P g x y ∧ A g x y)) Y).run := by
  rw [run_ansGuard_eq_guardRun_some, run_ansGuard_eq_guardRun_some, guardRun_and, guardRun_and,
    ← run_ansGuard_eq_guardRun_some, ← run_ansGuard_eq_guardRun_some, h]

section PhaseShortBridge
variable {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem phase3_sim_eq_guarded {r : ℕ} {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (w : ℕ) (M : RAMMacros)
    (p : RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r}
    (hload : ramLoad w snap bs = some c0) {lP lB lS tP tB tS hw : ℕ}
    {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop} {gP gS : RAMCfg r → RAMCfg r}
    (hP : BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c0) PostP tP (fun c => pure (some (gP c))))
    {V : Type} (Fz : OracleComp (unifSpec + wireSpec I) (Option (V × RAMCfg r)))
    (hB : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) PostB tB (fun _ => Option.map Prod.snd <$> Fz))
    (PreS : RAMCfg r → Prop) (hPreS : ∀ z, some z ∈ support Fz → z.2.pc = lP + lB → PreS z.2)
    (hS : BlockSpec (spec := wireSpec I) w M p (lP + lB) lS PreS PostS tS (fun c => pure (some (gS c))))
    (ptr len : Fin r) (hhalt : p[lP + lB + lS]? = some (.halt ptr len)) (hF : tP + tB + tS + 1 + hw ≤ fuel)
    (hnn : none ∉ support (simulateQ impl Fz))
    (hfit : ∀ z, some z ∈ support Fz → Fits w ((gS z.2).data.regs ptr + wordsFor w ((gS z.2).data.regs len)))
    (hwords : ∀ z, some z ∈ support Fz → wordsFor w ((gS z.2).data.regs len) ≤ hw) :
    simulateQ impl (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) =
      Option.map (fun z : V × RAMCfg r => (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2))) <$>
        simulateQ impl Fz := by
  have hB0 : BlockSpec (spec := wireSpec I) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => PostB c c' ∧ some c' ∈ support (Option.map Prod.snd <$> Fz)) tB
      (fun _ => Option.map Prod.snd <$> Fz) := by rw [Nat.zero_add]; exact blockSpec_supp hB
  have hPB := BlockSpec.seq (blockSpec_supp hP) hB0 (by rintro c c' - rfl - ⟨-, hs⟩; simpa [eq_comm] using hs)
  have hS0 : BlockSpec (spec := wireSpec I) w M p (0 + (lP + lB)) lS PreS PostS tS
      (fun c => pure (some (gS c))) := by rw [Nat.zero_add]; exact hS
  have hPBS := BlockSpec.seq (blockSpec_supp hPB) hS0 (by
    rintro c c' - rfl hc' ⟨-, hsupp⟩; simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
    rcases hsupp with ⟨_ | z, ho, he⟩ <;> cases he; exact hPreS z ho (by simpa using hc'))
  have hBlk := hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> Fz) (by
    rintro c ⟨-, rfl⟩; simp only [obind_pure_some]; exact obind_map_det Fz Prod.snd gS)
  have hsim := fun c' hc' => (mem_support_sim_map_some impl (gS ∘ Prod.snd) Fz c').mp hc'
  rw [ramRunPhase_sim_eq impl w M p fuel snap bs hload hBlk (c0 := c0) rfl ptr len hhalt
    ((none_mem_support_sim_map impl _ Fz).not.mpr hnn)
    (fun c' hc' => by obtain ⟨z, hz, rfl⟩ := hsim c' hc'; exact hfit z (support_simulateQ_subset impl _ hz))
    (fun c' hc' => by obtain ⟨z, hz, rfl⟩ := hsim c' hc'; exact hwords z (support_simulateQ_subset impl _ hz))
    (hw := hw) (by omega), simulateQ_map, simulateQ_map, Functor.map_map]
  congr 1; funext o; cases o <;> rfl

private theorem phaseOKG_where_halts_and_sub_guarded (w : ℕ) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I (fun g x y => P ⟨g, x⟩ y ∧ Ans g x y) Q_dom (fun _ => 1) Q (wireEval cm ρ)) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      o ∈ supportWhere (wireAnsPred (I := I) Ans) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) ∧
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧ c.queries ≤ Q ∧
        ∃ vr ∈ supportWhere P (wireEval cm ρ), vr ∈ gsupp I Ans (wireEval cm ρ) ∧
          Rel (out, ⟨c.data, c.touched⟩) (m vr) := by
  set PA : AnsPred I := fun g x y => P ⟨g, x⟩ y ∧ Ans g x y
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hEqPA := compOK_guardRun_and (P := fun g x y => P ⟨g, x⟩ y) (hEqA (gP c0))
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h' => ⟨h'.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz; ⟨hp.1, hp.2.2⟩
  have hAQ : AnswersInQ (implWhere (spec := wireSpec I) P) Q_dom PA :=
    answersInQ_implWhere PA Q_dom P (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩)
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom (fun _ => 1) PA hAQ cm ρ (F (gP c0)) hEqPA hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := fun hn => by
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hval : ∀ z, some z ∈ support (simulateQ (implWhere P) (F (gP c0))) →
      z.1 ∈ support (simulateQ (implWhere P) (wireEval cm ρ)) := fun z hz => by
    have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨vr, hvr, he⟩ := h1; cases he; exact hvr
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := phase3_sim_eq_guarded (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1
    PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hAQ_ans := answersInQ_implWhere Ans (fun _ _ => True) (wireAnsPred (I := I) Ans) (fun _ _ _ _ hy => hy)
  have hGQ_ans := wireEval_queriesWithin Ans (fun _ _ => True) (fun _ => 1) (fun _ => 0) cm ρ (compQFit_true Ans cm ρ)
  have hEq_ans := simulateQ_of_compOK_eq_q (implWhere (wireAnsPred (I := I) Ans)) (fun _ _ => True)
    (fun _ => 1) Ans hAQ_ans cm ρ (F (gP c0)) (hEqA (gP c0)) hGQ_ans
  have hnn_ans : none ∉ support (simulateQ (implWhere (wireAnsPred (I := I) Ans)) (F (gP c0))) := fun hn => by
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere (wireAnsPred (I := I) Ans)) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq_ans, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hPhaseEq_ans := phase3_sim_eq_guarded (implWhere (wireAnsPred (I := I) Ans)) w M p fuel snap
    bs hload hP (F (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega)
    hnn_ans (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hSubPA := supportWhere_sub_ans_of_guardedQueriesWithin PA Q_dom (fun _ => 1)
    (guardedQueriesWithin_of_compOK_eq hEqPA hGQ) P (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩)
  have hSubAns := supportWhere_mono (spec := wireSpec I) (P := wireAnsPred PA)
    (P' := wireAnsPred Ans) (fun _ _ hpa => hpa.2) (F (gP c0))
  have hRQ_wire : RightQueriesWithin (simulateQ (implWhere P) (wireEval cm ρ)) Q := by
    refine rightQueriesWithin_simulateQ_of_guarded (implWhere P)
      (fun u => rightQueriesWithin_query_inl u 0) (fun g x => ?_) Q_dom PA hAQ _ hGQ
    simp only [implWhere]; rw [rightQueriesWithin_map_iff]
    exact rightQueriesWithin_query_inr (spec := specWhere (wireSpec I) P) ⟨g, x⟩ 0
  have hRQ_phase : RightQueriesWithin
      (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) Q := by
    rw [hPhaseEq, rightQueriesWithin_map_iff, ← rightQueriesWithin_map_iff (Option.map Prod.fst),
      hEq, rightQueriesWithin_map_iff]; exact hRQ_wire
  intro o ho
  have ho_sim : o ∈ support (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) := by
    rwa [← supportWhere_eq_support_simulateQ]
  have ho_ans : o ∈ supportWhere (wireAnsPred (I := I) Ans)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) := by
    rw [supportWhere_eq_support_simulateQ, hPhaseEq_ans, support_map]
    have ho_sim' := ho_sim; rw [hPhaseEq, support_map] at ho_sim'; obtain ⟨oz, hoz, rfl⟩ := ho_sim'
    rw [← supportWhere_eq_support_simulateQ] at hoz ⊢; exact ⟨oz, hSubAns (hSubPA hoz), rfl⟩
  obtain ⟨z, hz, rfl, htime⟩ := phase3_sim_halts (implWhere P) w M p fuel snap bs hload hP (F (gP c0))
    hB1 PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho_sim
  have hzr := support_simulateQ_subset (implWhere P) _ hz
  refine ⟨ho_ans, _, _, rfl, by omega, ramRunPhase_where_queries_le P w M p fuel snap bs Q hRQ_phase ho,
    z.1, ?_, (hexit z hzr).2.2, (hsufz z hzr).2.2.2⟩
  rw [supportWhere_eq_support_simulateQ]; exact hval z hz

theorem ramPhaseHaltsAt_of_phaseOKG_short_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (p : RAMProgram numRegs) (fuel Q Sp : ℕ)
    (ansW : W.Domain → ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y) Q_dom (fun _ => 1) Q (wireEval cm ρ))
    (hTouch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) → ∀ a ∈ c_end.touched, a < Sp)
    (hPost : ∀ out (c : RAMCfg numRegs) vr,
      some (out, c) ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      (∀ a ∈ c.touched, a < Sp) → vr ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, ⟨c.data, c.touched⟩) (m vr) → post out ⟨c.data, c.touched⟩) :
    RAMPhaseHaltsAt W w M p fuel Q Sp ansW post snap bs := by
  refine ramPhaseHaltsAt_wireIso e (ramPhaseHaltsAt_of_where w M p fuel Q Sp (ansW ∘ e.toQ) post snap bs
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun _ _ h => h) fun o ho => ?_)
  obtain ⟨ho_ans, out, c, rfl, htime, hq, vr, -, hvg, hrel⟩ :=
    phaseOKG_where_halts_and_sub_guarded w M enc Ans Q_dom p fuel Q snap bs cm ρ m Rel hOK
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA hGQ o ho
  have ht := hTouch ho_ans
  exact ⟨out, c, rfl, htime, hq, touched_card_le_of_lt ht le_rfl, hPost out c vr ho_ans ht hvg hrel⟩

private theorem wireQueriesWithin_guardRun_anti {I₁ : Iface S₀ T} {A₁ A₂ : AnsPred I₁}
    (hImp : ∀ g x y, A₁ g x y → A₂ g x y) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (wt : I₁.Tag → ℕ) {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) (Option α)) {rem : ℕ}
    (h : WireQueriesWithin I₁ Q wt (guardRun I₁ A₂ oa) rem) :
    WireQueriesWithin I₁ Q wt (guardRun I₁ A₁ oa) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure o => cases o <;> simp [guardRun, WireQueriesWithin]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [guardRun_inl] at h ⊢; simp only [WireQueriesWithin, construct_query_bind] at h ⊢
        exact fun z => ih z (h z)
      · rw [guardRun_inr] at h ⊢; simp only [WireQueriesWithin, construct_query_bind] at h ⊢
        refine ⟨h.1, h.2.1, fun (y : (I₁.cod g).denote) => ?_⟩
        have hy : WireQueriesWithin I₁ Q wt (if A₂ g x y then guardRun I₁ A₂ (mx y) else pure none) (rem - wt g) := h.2.2 y
        change WireQueriesWithin I₁ Q wt (if A₁ g x y then guardRun I₁ A₁ (mx y) else pure none) (rem - wt g)
        by_cases h1 : A₁ g x y
        · have h2 := hImp g x y h1; simp only [h1, h2, ↓reduceIte] at hy ⊢; exact ih y hy
        · simp only [h1, ↓reduceIte]; trivial

private theorem guardedQueriesWithin_anti_ans {I₁ : Iface S₀ T} {A₁ A₂ : AnsPred I₁}
    (hImp : ∀ g x y, A₁ g x y → A₂ g x y) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (wt : I₁.Tag → ℕ) {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) {rem : ℕ}
    (h : GuardedQueriesWithin I₁ A₂ Q wt rem oa) : GuardedQueriesWithin I₁ A₁ Q wt rem oa := by
  unfold GuardedQueriesWithin at h ⊢; rw [run_ansGuard_eq_guardRun_some] at h ⊢
  exact wireQueriesWithin_guardRun_anti hImp Q wt (some <$> oa) h

theorem evalRAMPhase_honest_of_phaseOKG_short_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (p : RAMProgram numRegs) (fuel Q : ℕ)
    (ansW : W.Domain → ℕ) (honestW : (q : W.Domain) → W.Range q → Prop)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hHShort : ∀ q a, honestW q a → ShortAnsAt W ansW q a)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y) Q_dom (fun _ => 1) Q (wireEval cm ρ))
    (hPost : ∀ out (c : RAMCfg numRegs) vr,
      some (out, c) ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      vr ∈ supportWhere (fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y) (wireEval cm ρ) →
      vr ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, ⟨c.data, c.touched⟩) (m vr) → post out ⟨c.data, c.touched⟩) :
    ∀ pr ∈ supportHonest honestW (evalRAMPhase (spec := W) w M p fuel snap bs), post pr.1 pr.2 := by
  let P_hon : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop :=
    fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y
  have hHonToShort : ∀ g x y, P_hon ⟨g, x⟩ y → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y := by
    rintro g x _ ⟨a, ha, rfl⟩; exact (shortAnsAt_wireIso_iff e ansW ⟨g, x⟩ a).mp (hHShort _ a ha)
  have hGQ_hon : GuardedQueriesWithin I (fun g x y => P_hon ⟨g, x⟩ y ∧ Ans g x y)
      Q_dom (fun _ => 1) Q (wireEval cm ρ) :=
    guardedQueriesWithin_anti_ans (fun g x y ⟨hp, ha⟩ => ⟨hHonToShort g x y hp, ha⟩)
      Q_dom (fun _ => 1) (wireEval cm ρ) hGQ
  refine evalRAMPhase_honest_wireIso e P_hon honestW (fun _ a h => ⟨a, h, rfl⟩)
    (evalRAMPhase_honest_of_where w M p fuel snap bs P_hon P_hon (fun _ _ h => h) post fun o ho => ?_)
  obtain ⟨ho_ans, out, c, rfl, -, -, vr, hvW, hvg, hrel⟩ :=
    phaseOKG_where_halts_and_sub_guarded w M enc Ans Q_dom p fuel Q snap bs cm ρ m Rel hOK
      P_hon (fun g x y hq hp => hPA g x y hq (hHonToShort g x y hp)) hGQ_hon o ho
  exact ⟨out, c, rfl, hPost out c vr ho_ans hvW hvg hrel⟩
end PhaseShortBridge

private theorem eq_of_implA_short_q {I : Iface S₀ T} (P Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → ℕ) (rem : ℕ)
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hP : AnswersInQ impl Q P) (hA : AnswersInQ impl Q Ans) {α : Type} (d : α)
    {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I Ans) X = simulateQ (implA I Ans) Y)
    (hQY : GuardedQueriesWithin I (fun g x y => P g x y ∧ Ans g x y) Q wt rem Y) :
    simulateQ impl X = simulateQ impl Y := by
  set PA : AnsPred I := fun g x y => P g x y ∧ Ans g x y
  have h1A : (simulateQ (ansGuard I Ans) X).run = (simulateQ (ansGuard I Ans) Y).run :=
    congrArg OptionT.run (by rw [← unguard_compose Ans, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, h])
  have h1 := run_ansGuard_and_eq (P := P) h1A
  have hPA : AnswersInQ impl Q PA := fun g x hqx y hy => ⟨hP g x hqx y hy, hA g x hqx y hy⟩
  have hQX : GuardedQueriesWithin I PA Q wt rem X := by unfold GuardedQueriesWithin at hQY ⊢; rwa [h1]
  have h2 := congrArg (simulateQ impl) h1
  rw [simulateQ_ansGuard_run_q impl Q wt PA hPA X hQX, simulateQ_ansGuard_run_q impl Q wt PA hPA Y hQY] at h2
  exact map_some_inj d h2

set_option linter.style.haveILetI false in
theorem isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short {ιG ιW ιT : Type}
    {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW} {T' : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T'} (B_ws : WireSec W T' I) (f : SampFn I) (Ans : AnsPred I)
    (AnsR : AnsPred (reSampI I f)) (hAnsR : ∀ g x y, Ans g x y → AnsR g x y)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (ansW : W.Domain → ℕ) (p : W.Domain → Bool) {m : ℕ}
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T' rIn.denote Unit Bool out.denote) (R : OracleRAMTransducer)
    (w qFuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hAns : ∀ g x' (a : W.Range (B_ws.toQ g x')), Q g x' →
      ShortAnsAt W ansW (B_ws.toQ g x') a → Ans g x' (B_ws.ansBack g x' a))
    (hSim : KernelSim1 B_ws f Ans Rd wire R w qFuel oa x)
    (hDom : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      GuardedQueriesWithin (reSampI I f)
        (fun g x' y => ShortAnsAt (wireSpec (reSampI I f)) (ansW ∘ (B_ws.reSamp f).wireIso.toQ) ⟨g, x'⟩ y ∧ AnsR g x' y)
        Q (fun _ => 0) 0 (wireRedR (reSampR f Rd) (fun _ => oa) x))
    (hBound : IsQueryBoundP (wireRedR (reSampR f Rd) (fun _ => oa) x)
      (fun q => wirePred (B_ws.reSamp f) p q = true) m) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
      (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun q => liftChalPred (W := specAnsAt W ansW) p q = true) m :=
  letI : BitCodec (wireSpec (reSampI I f)).Domain := (B_ws.reSamp f).domCodec
  letI : BitCodec (Σ g : (reSampI I f).Tag, ((reSampI I f).dom g).denote) := (B_ws.reSamp f).domCodec
  letI : BitCodec (Σ q : (wireSpec (reSampI I f)).Domain, (wireSpec (reSampI I f)).Range q) := (B_ws.reSamp f).pairCodec
  letI : BitCodec (Σ q : (Σ g : (reSampI I f).Tag, ((reSampI I f).dom g).denote), (wireSpec (reSampI I f)).Range q) := (B_ws.reSamp f).pairCodec
  by
    set P_short : AnsPred (reSampI I f) :=
      fun g x' y => ShortAnsAt (wireSpec (reSampI I f)) (ansW ∘ (B_ws.reSamp f).wireIso.toQ) ⟨g, x'⟩ y
    have hImplP := answersInQ_restrictAnsAt_wireSec B_ws f P_short Q ansW fun g x' a _ ha =>
      (shortAnsAt_wireIso_iff (B_ws.reSamp f).wireIso ansW ⟨g, x'⟩ a).mp ha
    have hDom' : GuardedQueriesWithin (reSampI I f) (fun g x' y => P_short g x' y ∧ Ans g x' y)
        Q (fun _ => 0) 0 (wireRedR (reSampR f Rd) (fun _ => oa) x) :=
      guardedQueriesWithin_anti_ans (I₁ := reSampI I f)
        (fun g x' y ⟨hs, ha⟩ => ⟨hs, hAnsR g x' y ha⟩) Q (fun _ => 0) _ hDom
    have hEq : simulateQ (restrictAnsAt (spec := W) ansW)
          (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel) =
        simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl)
          (wireRedR (reSampR f Rd) (fun _ => oa) x) := by
      rw [simulateQ_evalKernel_transport (B_ws.reSamp f).wireIso R w RAMMacros.none wire
        (wireBridgeT (reSampI I f)) (fun _ => oa) x qFuel]
      exact eq_of_implA_short_q P_short Ans Q (fun _ => 0) 0
        (restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl)
        hImplP (answersInQ_restrictAnsAt_wireSec B_ws f Ans Q ansW hAns) wire.cOut.defaultVal hSim hDom'
    rw [hEq]; exact isQueryBoundP_simulateQ_restrictAnsAt_wireSec (B_ws.reSamp f) ansW p _ hBound

private theorem compQFit_zero_aux {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      cm.queries (fun _ => 1) (fun _ => 0) = 0 → compQFit A Q cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, _, hq => by simp [Comp.queries] at hq
  | _, _, .bind c k, ρ, hq => by
      simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
      exact ⟨compQFit_zero_aux A Q c ρ hq.1, fun x _ => compQFit_zero_aux A Q k (.cons x ρ) hq.2⟩
  | _, _, .ite _ c d, ρ, hq => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [compQFit]
      split_ifs <;> [exact compQFit_zero_aux A Q c ρ hq.1; exact compQFit_zero_aux A Q d ρ hq.2]
  | _, _, .caseOpt e n s, ρ, hq => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [compQFit]
      cases e.eval ρ <;> [exact compQFit_zero_aux A Q n ρ hq.1; exact compQFit_zero_aux A Q s _ hq.2]
  | _, _, .caseSum e l r, ρ, hq => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [compQFit]
      cases e.eval ρ <;> [exact compQFit_zero_aux A Q l _ hq.1; exact compQFit_zero_aux A Q r _ hq.2]
  | _, _, .iter _ _ body, ρ, hq => by
      simp only [Comp.queries, Nat.mul_eq_zero] at hq; intro _ _ a _
      rcases hq with rfl | hb <;> [omega; exact compQFit_zero_aux A Q body (.cons a ρ) hb]
  | _, _, .findM _ _ p, ρ, hq | _, _, .anyM _ _ p, ρ, hq | _, _, .mapM _ _ p, ρ, hq
  | _, _, .consumeFirstM _ _ p _, ρ, hq => by
      simp only [Comp.queries, Nat.mul_eq_zero] at hq; intro x hx
      rcases hq with rfl | hp <;> [simp at hx; exact compQFit_zero_aux A Q p (.cons x ρ) hp]
  | _, _, .foldM _ _ _ f, ρ, hq => by
      simp only [Comp.queries, Nat.mul_eq_zero] at hq; intro _ _ x _ acc _
      rcases hq with rfl | hf <;> [omega; exact compQFit_zero_aux A Q f (.cons x (.cons acc ρ)) hf]

private theorem wireQueriesWithin_mono {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (wt : I₁.Tag → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (h : WireQueriesWithin I₁ Q wt oa r₁) : WireQueriesWithin I₁ Q wt oa r₂ := by
  induction oa using OracleComp.inductionOn generalizing r₁ r₂ with
  | pure _ => trivial
  | query_bind t mx ih =>
      simp only [WireQueriesWithin, construct_query_bind] at h ⊢; rcases t with u | ⟨g, x⟩
      · exact fun z => ih z hle (h z)
      · exact ⟨h.1.trans hle, h.2.1, fun y => ih y (Nat.sub_le_sub_right hle _) (h.2.2 y)⟩

theorem guardedQueriesWithin_of_queries_zero {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (Q_cap : ℕ) {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hz : cm.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) := by
  have h0 := wireEval_queriesWithin A Q (fun _ => 1) (fun _ => 0) cm ρ (compQFit_zero_aux A Q cm ρ hz)
  rw [hz] at h0; exact wireQueriesWithin_mono Q (fun _ => 1) _ (Nat.zero_le Q_cap) h0

theorem guardedQueriesWithin_of_compQFit_le {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    {Q_cap : ℕ} {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) (hQ : compQFit A Q cm ρ) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  wireQueriesWithin_mono Q (fun _ => 1) _ hle (wireEval_queriesWithin A Q (fun _ => 1) (fun _ => 0) cm ρ hQ)
end GuardAndBridge

/-! ## 2. Honest-Run State Invariant `CkHonestSt`, `ckHonestSt_init`, & `LegWP` Combinators -/
section HonestStateAndLegWP
set_option linter.unusedSimpArgs false

@[expose] def HonestPrimAns : AnsPred pqAuthPrimIface :=
  fun g x y => ∃ a : primSpec.Range (g.enc x), PrimAnsHonest (g.enc x) a ∧ g.dec x a = y

theorem supportWhere_sub_gsupp {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (A : AnsPred I₁) {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) :
    supportWhere (wireAnsPred (I := I₁) A) oa ⊆ gsupp I₁ A oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro y hy; simp only [supportWhere] at hy; subst hy; exact (mem_gsupp_pure_iff A).mpr rfl
  | query_bind t mx ih =>
      intro y hy; rcases t with u | ⟨g, x⟩
      · change y ∈ ⋃ v, supportWhere (wireAnsPred (I := I₁) A) (mx v) at hy
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hy
        have hy' := ih z hz
        simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hy' ⊢
        exact ⟨z, by simp, hy'⟩
      · change y ∈ ⋃ (a : (wireSpec I₁).Range ⟨g, x⟩) (_ : A g x a),
            supportWhere (wireAnsPred (I := I₁) A) (mx a) at hy
        simp only [Set.mem_iUnion, exists_prop] at hy; obtain ⟨a, ha, hv⟩ := hy
        have hy' := ih a hv
        simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr, mem_support_bind_iff] at hy' ⊢
        exact ⟨a, by simp, by simpa [ha] using hy'⟩

theorem gsupp_canonAuCk_subset {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hc : QueriesIn (AuthPTagInRange tightWidths) c) (ρ : Env Γ) :
    gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths c)) ρ) ⊆
      gsupp pqAuthPrimIface HonestPrimAns (wireEval c ρ) := by
  refine gsupp_canonPrimReSamp_subset (pqBaseSampFn w hw) (pqBaseSampFn_support_subset w hw)
    tightWidths HonestPrimAns HonestPrimAns c ?_ ρ
  have hG : ∀ g : AuthPTag, CanonGuardOK tightWidths HonestPrimAns HonestPrimAns g :=
    fun g => by rcases g with t0 | t0 <;> cases t0 <;> exact fun _ _ h => h
  clear ρ; induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => exact ⟨hc, hG g⟩
  | bind m k ihm ihk | ite _ m k ihm ihk | caseOpt _ m k ihm ihk | caseSum _ m k ihm ihk =>
      exact ⟨ihm hc.1, ihk hc.2⟩
  | iter _ _ b ih | findM _ _ b ih | anyM _ _ b ih | mapM _ _ b ih
  | consumeFirstM _ _ b _ ih | foldM _ _ _ b ih => exact ih hc

theorem honest_x25519Base {x y : Bytes} (h : pullAns HonestPrimAns .x25519Base x y) : y.length = 32 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.x25519Base x := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, hw] using hP.x25519Base_len x
theorem honest_sigSign {m : ℕ+} {x : (PTag.sigSign m).dom.denote} {y : Bytes}
    (h : pullAns HonestPrimAns (.sigSign m) x y) : y.length = 64 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.sigSign x.1 x.2.1 x.2.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, hw] using sigSign_byte_len hP x.1 x.2.1 x.2.2
theorem honest_kemKeyGen {x : Bytes} {y : Bytes × Bytes}
    (h : pullAns HonestPrimAns .kemKeyGen x y) : y.1.length = 1568 ∧ y.2.length = 3168 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes × Bytes) = P.kemKeyGen x := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, kyberPkLen, hw] using hP.kemKeyGen_valid x
theorem honest_kemEncaps {x : Bytes × Bytes} {y : Option (Bytes × Bytes)}
    (h : pullAns HonestPrimAns .kemEncaps x y) {ss ct : Bytes} (hy : y = some (ss, ct)) :
    ss.length = 32 ∧ ct.length = 1568 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Option (Bytes × Bytes)) = P.kemEncaps x.1 x.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  exact hP.kemEncaps_len x.1 x.2 ss ct (by simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, hw] using hy)
theorem honest_kemDecaps {x : Bytes × Bytes} {y : Option Bytes}
    (h : pullAns HonestPrimAns .kemDecaps x y) {ss : Bytes} (hy : y = some ss) : x.2.length = kyberCtLen := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Option Bytes) = P.kemDecaps x.1 x.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  have hy' : P.kemDecaps x.1 x.2 = some ss := by simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, hw] using hy
  by_contra hne; rw [hP.kemDecaps_len_reject x.1 x.2 hne] at hy'; cases hy'
theorem honest_chainKdfSeed {x y : Bytes} (h : pullAns HonestPrimAns .chainKdfSeed x y) : y.length = 32 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.chainKdfSeed x := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using (chainKdf_byte_lens hP x).1
theorem honest_chainKdfNext {x y : Bytes} (h : pullAns HonestPrimAns .chainKdfNext x y) : y.length = 32 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.chainKdfNext x := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using (chainKdf_byte_lens hP x).2
theorem honest_spqrInitSend {p c : ℕ+} {x : Bytes × Bytes} {y : Option (Bytes × Option Bytes × Bytes)}
    (h : pullAns HonestPrimAns (.spqrInitSend p c) x y) (hk : x.1.length ≤ 32) (hr : x.2.length ≤ 32)
    {stA : Bytes} {salt? : Option Bytes} {pqMsg : Bytes} (hy : y = some (stA, salt?, pqMsg)) : pqMsg.length ≤ 8192 := by
  obtain ⟨w, ⟨P, _, hSpqr, hu⟩, rfl⟩ := h
  have hw : (w : Option (Bytes × Option Bytes × Bytes)) = P.spqrInitSend x.1 x.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  have hy' : P.spqrInitSend x.1 x.2 = some (stA, salt?, pqMsg) := by
    simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using hy
  have hm := (hSpqr.1 x.1 x.2 stA salt? pqMsg hy').2; omega
theorem honest_aeadEnc {a m c : ℕ+} {x : (PTag.aeadEnc a m c).dom.denote} {y : Bytes}
    (h : pullAns HonestPrimAns (.aeadEnc a m c) x y) : y.length ≤ x.2.2.length + 24 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.aeadEnc (msgKeysOfV x.1) x.2.1 x.2.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using aeadEnc_byte_len_le hP _ x.2.1 x.2.2
theorem honest_aeadDec {a c m : ℕ+} {x : (PTag.aeadDec a c m).dom.denote} {y : Option Bytes}
    (h : pullAns HonestPrimAns (.aeadDec a c m) x y) {pt : Bytes} (hy : y = some pt) : pt.length ≤ x.2.2.length := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Option Bytes) = P.aeadDec (msgKeysOfV x.1) x.2.1 x.2.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  exact aeadDec_byte_len_le hP _ x.2.1 x.2.2 pt (by simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using hy)

abbrev CkSt : Ty pqAtomicSig := .prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA
abbrev prinListV (st : authStateTy.denote) : List (ℕ × principalEntryTy.denote) := st.2.2.1
abbrev spkListV (st : authStateTy.denote) : List ((ℕ × ℕ) × spkBundleEntryTy.denote) := st.2.2.2.1
abbrev opkListV (st : authStateTy.denote) : List ((ℕ × ℕ × ℕ) × opkEntryTy.denote) := st.2.2.2.2.1
abbrev roListV (st : authStateTy.denote) : List (Bytes × drKeyTy.denote) := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rootListV (st : authStateTy.denote) : List ((Bytes × Bytes) × (Bytes × Bytes)) := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev iasDrKeyV (s : idealAuthSessionTy.denote) : drKeyTy.denote := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev iasRk1V (s : idealAuthSessionTy.denote) : Bytes := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev iasCk11V (s : idealAuthSessionTy.denote) : Bytes := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

@[expose] def PrinEntryOK (pe : principalEntryTy.denote) : Prop :=
  pe.1.length ≤ 32 ∧ pe.2.1.length ≤ 32 ∧ pe.2.2.1.length ≤ 32 ∧ pe.2.2.2.1.length ≤ 32
@[expose] def SpkEntryOK (sb : spkBundleEntryTy.denote) : Prop :=
  sb.1.length ≤ 32 ∧ sb.2.1.length ≤ 32 ∧ sb.2.2.1.length ≤ 64 ∧
    sb.2.2.2.1.length ≤ 3168 ∧ sb.2.2.2.2.1.length ≤ 1568 ∧ sb.2.2.2.2.2.1.length ≤ 64
@[expose] def OpkEntryOK (oe : opkEntryTy.denote) : Prop := oe.1.length ≤ 32 ∧ oe.2.1.length ≤ 32
structure CkBaseInv (st : authStateTy.denote) : Prop where
  prin_ok : ∀ e ∈ prinListV st, PrinEntryOK e.2
  spk_ok : ∀ e ∈ spkListV st, SpkEntryOK e.2
  opk_ok : ∀ e ∈ opkListV st, OpkEntryOK e.2
  ro_ok : ∀ e ∈ roListV st, DrKeyBytes32 e.2
  root_ok : ∀ e ∈ rootListV st, Pair32Bytes32 e.2
abbrev CkFhstInv (fhst : authHybridStateFixedTy.denote) : Prop := CkBaseInv fhst.1.1
@[expose] def CkShadowInv (sh : idealShadowTy.denote) : Prop :=
  ∀ p ∈ sh, DrKeyBytes32 (iasDrKeyV p.1) ∧ (iasRk1V p.1).length ≤ 32 ∧ (iasCk11V p.1).length ≤ 32
@[expose] def CkHonestSt (s : CkSt.denote) : Prop :=
  (s.1.1.2.2.1.1.length ≤ 32 ∧ s.1.1.2.2.1.2.length ≤ 32) ∧
  CkFhstInv (projVal authHybridStateFixedTy s.1.1.2.2.2) ∧ CkShadowInv (projVal idealShadowTy s.2) ∧
  (∃ L m hBnd, RoBothAvlInv L m hBnd s.1.2)

@[expose] def RespFitR {S : Setup} (q : AuthQuery S) (r : AuthResponse) : Prop :=
  match q, r with
  | _, .noneResp | _, .recvHonestResp => True
  | _, .initPrinResp a b | _, .corrResp a b | _, .rootKdfResp a b => a.length ≤ 32 ∧ b.length ≤ 32
  | _, .pkResp pk => pk.length ≤ 32
  | _, .drKeyResp dk => dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
  | _, .bundleResp b =>
      b.ikB.length ≤ 32 ∧ b.spkB.length ≤ 32 ∧ b.spkSig.length ≤ 64 ∧
      (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧ b.pqspkSig.length ≤ 64
  | .sendOPK _ _ _ m0 m1, .sendFreshResp m | .sendNoOPK _ _ _ m0 m1, .sendFreshResp m =>
      m0.length = m1.length ∧ m.hdr.ikAPk.length ≤ 32 ∧ m.hdr.ekAPk.length ≤ 32 ∧
      m.hdr.kemCt.length ≤ 1568 ∧ m.ephAPk.length ≤ 32 ∧ m.pqRatchetMsg.length ≤ 8192 ∧
      m.aeadCt.length ≤ m0.length + 24
  | .sendOPK _ _ _ m0 m1, .sendUnfreshResp dk rk ck m | .sendNoOPK _ _ _ m0 m1, .sendUnfreshResp dk rk ck m =>
      m0.length = m1.length ∧ dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧
      dk.pqrKey.length ≤ 32 ∧ rk.length ≤ 32 ∧ ck.length ≤ 32 ∧
      m.hdr.ikAPk.length ≤ 32 ∧ m.hdr.ekAPk.length ≤ 32 ∧ m.hdr.kemCt.length ≤ 1568 ∧
      m.ephAPk.length ≤ 32 ∧ m.pqRatchetMsg.length ≤ 8192 ∧ m.aeadCt.length ≤ m0.length + 24
  | .recvOPK _ _ _ msg, .recvUnfreshResp dk rk ck pt | .recvNoOPK _ _ _ msg, .recvUnfreshResp dk rk ck pt =>
      msg.hdr.kemCt.length = kyberCtLen ∧
      dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
      rk.length ≤ 32 ∧ ck.length ≤ 32 ∧ pt.length ≤ msg.aeadCt.length
  | _, _ => False
abbrev RespFit {S : Setup} (q : AuthQuery S) (r : authRespTy.denote) : Prop := RespFitR q (authRdec r)

theorem encode_rdec_le_of_respFit {S : Setup} {n : ℕ} (hn : authWireMin ≤ n)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (r : (authCodec S).R.denote) (hr : RespFit t (projVal authRT r)) :
    (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n := by
  have heq : (authCodec S).rdec t r = authRdec (projVal authRT r) := by
    conv_lhs => rw [← embedVal_projVal authRT r]
    exact authRdec_embedVal S t _
  rw [heq]; unfold RespFit at hr; generalize authRdec (projVal authRT r) = ar at hr ⊢
  have hS := authResponse_shortAns_of_queryFit S hn t ht ar (by cases ar <;> cases t <;> exact hr)
  unfold _root_.MainSecurity.ShortAns at hS; rwa [shortAnsAt_singleOracleSigma_iff] at hS

theorem drKey32_to_bytes32 {dk : Bytes × Bytes × Bytes} (h : DrKey32 dk) :
    DrKeyBytes32 (dk.1, (dk.2.1, dk.2.2)) := ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem syncRoBothC_preserves_ex {cap : ℕ} {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (ht : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListE.eval ρ, DrKeyBytes32 kv.2) (hRoot : ∀ kv ∈ rootListE.eval ρ, Pair32Bytes32 kv.2)
    {both' : roBothAvlTy.denote}
    (hb : both' ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (syncRoBothC (I := pqAuthPrimIface) cap roListE rootListE roBothE) ρ)) :
    ∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' both' := by
  obtain ⟨L, m, hBnd, hInv⟩ := ht
  let Lro := ((roListE.eval ρ).head?.map fun kv => kv.1.length).getD 0
  let Lrt := ((rootListE.eval ρ).head?.map fun kv => max kv.1.1.length kv.1.2.length).getD 0
  refine ⟨max L (max Lro Lrt), _, _, syncRoBothC_preserves HonestPrimAns cap roListE rootListE roBothE ρ
    (hInv.mono (Nat.le_max_left _ _) le_rfl le_rfl) (fun kv hkv => ?_) (fun kv hkv => ?_) hb⟩
  · have hmem : kv ∈ roListE.eval ρ := by cases h : roListE.eval ρ <;> simp_all
    exact ⟨le_trans (by simp [Lro, hkv]) (le_max_of_le_right (le_max_left _ _)), hRo kv hmem⟩
  · have hmem : kv ∈ rootListE.eval ρ := by cases h : rootListE.eval ρ <;> simp_all
    exact ⟨⟨le_trans (by simp [Lrt, hkv]) (le_max_of_le_right (le_max_right _ _)),
      le_trans (by simp [Lrt, hkv]) (le_max_of_le_right (le_max_right _ _))⟩, hRoot kv hmem⟩

theorem projVal_rsf (x : (embedTy RSF).denote) :
    projVal RSF x = (projVal authRT x.1, projVal authHybridStateFixedTy x.2) := rfl
theorem projVal_rsf_sh (x : (embedTy (.prod RSF idealShadowTy)).denote) :
    projVal (.prod RSF idealShadowTy) x =
      ((projVal authRT x.1.1, projVal authHybridStateFixedTy x.1.2), projVal idealShadowTy x.2) := rfl

private theorem wireEval_clampPhase1_pb32 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [@Ty.prod pqAtomicSig (PB 32) (PB 32)] out)
    (x : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote) :
    wireEval (clampPhase1 c) (.cons x .nil) =
      wireEval c (.cons (clampFixedVal (@Ty.prod pqAtomicSig (PB 32) (PB 32)) x) .nil) := by
  unfold clampPhase1; have hn : needsClamp (@Ty.prod pqAtomicSig (PB 32) (PB 32)) = true := rfl
  simp only [hn, ↓reduceIte, wireEval, pure_bind, clampFixedE_eval, Expr.eval, Env.get]
  exact wireEval_rename c renClamp1 (.cons (clampFixedVal (@Ty.prod pqAtomicSig (PB 32) (PB 32)) x) .nil)
    (.cons (clampFixedVal (@Ty.prod pqAtomicSig (PB 32) (PB 32)) x) (.cons x .nil)) fun {_} wv => by
      cases wv with | zero => rfl | succ v' => cases v'

private theorem ckFhstInv_empty {Γ : List (Ty pqSig)} (bE : Expr pqxdhOps Γ .bool) (ρ : Env Γ) :
    CkFhstInv ((emptyAuthHybridStFixedE bE).eval ρ) :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem ckKindInit_honest (S : Setup) (b : QueryBudget)
    (x' : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote) (hx' : x'.1.length ≤ 32 ∧ x'.2.length ≤ 32)
    (p : (Ty.unit.prod (.prod (embedTy prfCkStTy) roBothAvlTy)).denote)
    (hp : p ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval (prfCkKindInitC S b) (.cons x' .nil))) :
    CkHonestSt (p.2, []) := by
  unfold prfCkKindInitC at hp; obtain ⟨u0, hu0, hp'⟩ := mem_gsupp_bind hp; have hp2 := mem_gsupp_pure hp'
  let kInit := prfCkInitDslK S b.q_total
  have hwp : LegWP (pullAns HonestPrimAns) (LegDomShort 0 0 0) kInit
      (.cons (projVal (.prod (B 32) (B 32)) x') .nil)
      (fun q => (q.2.2.2.1.1.length ≤ 32 ∧ q.2.2.2.1.2.length ≤ 32) ∧ CkFhstInv q.2.2.2.2) := by
    dsimp only [kInit, prfCkInitDslK, bindV, samplePrim, LegWP, Expr.eval, Env.get, v]
    exact fun _ _ _ _ => ⟨hx', ckFhstInv_empty _ _⟩
  have hEnv : embedEnv (.cons (projVal (.prod (B 32) (B 32)) x') .nil) =
      Env.cons (t := embedTy (.prod (B 32) (B 32))) x' .nil :=
    congrArg (fun z => Env.cons (t := embedTy (.prod (B 32) (B 32))) z .nil) (embedVal_projVal (.prod (B 32) (B 32)) x')
  have hu0' : u0 ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval (mapComp tlAuthPrim kInit)
      (embedEnv (.cons (projVal (.prod (B 32) (B 32)) x') .nil))) := by rw [hEnv]; exact hu0
  have hPost := (legWP_sound HonestPrimAns 0 0 0 kInit _ hwp).2 u0 hu0'
  rw [congrArg Prod.snd hp2]
  exact ⟨hPost.1, hPost.2, fun _ h => False.elim (List.not_mem_nil h),
    0, 0, 0, roBothAvlInv_empty 0 (.cons u0 (.cons x' .nil))⟩

theorem gsupp_canonAuCk_init_to_raw_gen {S : Setup} {w : ℕ} (hw : 0 < w)
    {R : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S) (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool}
    {C : CostedReduction pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authSpec S) (authCodec S) (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool}
    (hC : C = reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 R)))
    (hQ : RedQueriesIn (AuthPTagInRange tightWidths) R) (P_mid : R.σ.denote → Prop) (P : C.σ.denote → Prop) (hP : HEq P P_mid)
    (x : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote)
    (hRaw : ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval R.init (.cons (clampFixedVal (@Ty.prod pqAtomicSig (PB 32) (PB 32)) x) .nil)), P_mid v.2)
    (vr : (Ty.unit.prod C.σ).denote)
    (hv : vr ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns (wireEval C.init (.cons x .nil))) : P vr.2 := by
  subst hC; cases hP
  have hRange := (queriesIn_clampPhase1 (I := pqAuthPrimIface) (AuthPTagInRange tightWidths) R.init).mpr hQ.init
  have hv1 := gsupp_canonAuCk_subset hw (clampPhase1 R.init) hRange (.cons x .nil) hv
  rw [wireEval_clampPhase1_pb32 R.init x] at hv1; exact hRaw vr hv1

theorem gsupp_raw_init_mk {S : Setup} {σ0 : Ty pqAtomicSig}
    {initC : Comp pqAtomicOps pqAuthPrimIface [@Ty.prod pqAtomicSig (PB 32) (PB 32)] (.prod .unit σ0)}
    {handleC : Comp pqAtomicOps pqAuthPrimIface [σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
    {finishC : Comp pqAtomicOps pqAuthPrimIface [σ0, .bool] .bool}
    {R : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S) (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool}
    (hR_eq : R = { σ := σ0, init := initC, handle := handleC, finish := finishC })
    (P0 : σ0.denote → Prop) (P : R.σ.denote → Prop) (hP : HEq P P0)
    (hInit : ∀ x' : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote, x'.1.length ≤ 32 ∧ x'.2.length ≤ 32 →
      ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval initC (.cons x' .nil)), P0 v.2)
    (x' : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote) (hx' : x'.1.length ≤ 32 ∧ x'.2.length ≤ 32)
    {vr : (Ty.unit.prod R.σ).denote} (hv : vr ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval R.init (.cons x' .nil))) : P vr.2 := by
  subst hR_eq; cases hP; exact hInit x' hx' vr hv

@[expose] def ckInitC_raw (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthPrimIface [@Ty.prod pqAtomicSig (PB 32) (PB 32)] (.prod .unit CkSt) := shadowInitC (prfCkKindInitC S b) .nil

theorem prfCk1KeyKindProgH_eq_mk (S : Setup) (b : QueryBudget) :
    prfCk1KeyKindProgH S b =
      { σ := CkSt, init := ckInitC_raw S b, handle := prfCkKindHandleC S (AuthKindFuels.ofBudget S b),
        finish := shadowFstC (prfCkKindFinishC S (AuthKindFuels.ofBudget S b)) } := rfl

private theorem ckInitC_raw_honest (S : Setup) (b : QueryBudget)
    (x' : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote) (hx' : x'.1.length ≤ 32 ∧ x'.2.length ≤ 32) (v : (Ty.unit.prod CkSt).denote)
    (hv : v ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval (ckInitC_raw S b) (.cons x' .nil))) : CkHonestSt v.2 := by
  unfold ckInitC_raw shadowInitC at hv; obtain ⟨p, hp, hv1⟩ := mem_gsupp_bind hv
  rw [congrArg Prod.snd (mem_gsupp_pure hv1)]; exact ckKindInit_honest S b x' hx' p hp

def CkHonestStMid {S : Setup} {b : QueryBudget} : (prfCk1KeyKindProgH S b).σ.denote → Prop := CkHonestSt
theorem ckHonestStMid_heq (S : Setup) (b : QueryBudget) : HEq (@CkHonestStMid S b) CkHonestSt := HEq.rfl
attribute [local irreducible] CkHonestStMid

theorem ckHonestSt_raw_init (S : Setup) (b : QueryBudget)
    (x' : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote) (hx' : x'.1.length ≤ 32 ∧ x'.2.length ≤ 32)
    (v : (Ty.unit.prod (prfCk1KeyKindProgH S b).σ).denote)
    (hv' : v ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval (prfCk1KeyKindProgH S b).init (.cons x' .nil))) : @CkHonestStMid S b v.2 :=
  gsupp_raw_init_mk (prfCk1KeyKindProgH_eq_mk S b) CkHonestSt (@CkHonestStMid S b)
    (ckHonestStMid_heq S b) (ckInitC_raw_honest S b) x' hx' hv'

@[simp] theorem eval_v_refl {Γ : List (Ty pqSig)} {τ : Ty pqSig} (x : Var Γ τ) (ρ : Env Γ) : (@v Γ Γ τ (@Ext.refl Γ) x).eval ρ = ρ.get x := rfl
@[simp] theorem eval_v_step {Γ Δ : List (Ty pqSig)} {σ τ : Ty pqSig} {h : Ext Γ Δ} (x : Var Γ τ) (y : σ.denote) (ρ : Env Δ) :
    (@v Γ (σ :: Δ) τ (@Ext.step Γ Δ σ h) x).eval (.cons y ρ) = (@v Γ Δ τ h x).eval ρ := rfl
@[simp] theorem eval_bytesLen {Γ : List (Ty pqSig)} (w : ℕ+) (e : Expr pqxdhOps Γ (B w)) (ρ : Env Γ) : (bytesLen w e).eval ρ = (e.eval ρ).length := rfl
@[simp] theorem eval_natEq {Γ : List (Ty pqSig)} (a b : Expr pqxdhOps Γ .nat) (ρ : Env Γ) : (natEq a b).eval ρ = (a.eval ρ == b.eval ρ) := rfl
@[simp] theorem eval_pkmAeadCt {Γ : List (Ty pqSig)} (m : Expr pqxdhOps Γ preKeyMsgTy) (ρ : Env Γ) : (pkmAeadCt m).eval ρ = (m.eval ρ).2.2.2 := rfl
@[simp] theorem eval_pkmPqRatchetMsg {Γ : List (Ty pqSig)} (m : Expr pqxdhOps Γ preKeyMsgTy) (ρ : Env Γ) : (pkmPqRatchetMsg m).eval ρ = (m.eval ρ).2.2.1 := rfl
@[simp] theorem eval_pkmHdr {Γ : List (Ty pqSig)} (m : Expr pqxdhOps Γ preKeyMsgTy) (ρ : Env Γ) : (pkmHdr m).eval ρ = (m.eval ρ).1 := rfl
@[simp] theorem eval_hdrKemCt {Γ : List (Ty pqSig)} (h : Expr pqxdhOps Γ handshakeHdrTy) (ρ : Env Γ) : (hdrKemCt h).eval ρ = (h.eval ρ).2.2.2.2.2 := rfl
@[simp] theorem eval_ahsBase {Γ : List (Ty pqSig)} (h : Expr pqxdhOps Γ authHybridStateTy) (ρ : Env Γ) : (ahsBase h).eval ρ = (h.eval ρ).1 := rfl
@[simp] theorem eval_ahsfHybrid {Γ : List (Ty pqSig)} (h : Expr pqxdhOps Γ authHybridStateFixedTy) (ρ : Env Γ) : (ahsfHybrid h).eval ρ = (h.eval ρ).1 := rfl
@[simp] theorem eval_peIkAPk {Γ : List (Ty pqSig)} (u : Expr pqxdhOps Γ principalEntryTy) (ρ : Env Γ) : (peIkAPk u).eval ρ = (u.eval ρ).2.1 := rfl
@[simp] theorem eval_iasDrKey {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) : (iasDrKey s).eval ρ = iasDrKeyV (s.eval ρ) := rfl
@[simp] theorem eval_iasRk1 {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) : (iasRk1 s).eval ρ = iasRk1V (s.eval ρ) := rfl
@[simp] theorem eval_iasCk1_1 {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) : (iasCk1_1 s).eval ρ = iasCk11V (s.eval ρ) := rfl
@[simp] theorem eval_asPrincipals {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) : (asPrincipals st).eval ρ = prinListV (st.eval ρ) := rfl
@[simp] theorem eval_asSpkBundles {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) : (asSpkBundles st).eval ρ = spkListV (st.eval ρ) := rfl
@[simp] theorem eval_asOpkEntries {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) : (asOpkEntries st).eval ρ = opkListV (st.eval ρ) := rfl
@[simp] theorem eval_asRoCache {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) : (asRoCache st).eval ρ = roListV (st.eval ρ) := rfl
@[simp] theorem eval_asRootRoCache {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) : (asRootRoCache st).eval ρ = rootListV (st.eval ρ) := rfl

theorem ckBaseInv_stUpd {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ authStateTy)
    (secb hasWon prin spks opks sess usedS usedO usedN kyb sOE sNE rOE rNE ro root adv) (ρ : Env Γ)
    (hP : ∀ x ∈ prin.eval ρ, PrinEntryOK x.2) (hS : ∀ x ∈ spks.eval ρ, SpkEntryOK x.2)
    (hO : ∀ x ∈ opks.eval ρ, OpkEntryOK x.2) (hRo : ∀ x ∈ ro.eval ρ, DrKeyBytes32 x.2) (hRt : ∀ x ∈ root.eval ρ, Pair32Bytes32 x.2) :
    CkBaseInv ((stUpd e secb hasWon prin spks opks sess usedS usedO usedN kyb sOE sNE rOE rNE ro root adv).eval ρ) := ⟨hP, hS, hO, hRo, hRt⟩
theorem ckBaseInv_ahsUpd {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ authHybridStateTy)
    (base initR recvR idealS) (ρ : Env Γ) (hb : CkBaseInv (base.eval ρ)) : CkBaseInv ((ahsUpd e base initR recvR idealS).eval ρ).1 := hb

theorem legWP_letU {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : ∀ x : a.denote, LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons x ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (letV e k) ρ P := h (e.eval ρ)
theorem legWP_letE {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : ∀ x : a.denote, x = e.eval ρ → LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons x ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (letV e k) ρ P := h (e.eval ρ) rfl
theorem legWP_letas {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (v₀ : a.denote) (he : e.eval ρ = v₀) (h : LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons v₀ ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (letV e k) ρ P := by
  dsimp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, LegWP]; rwa [he]
theorem legWP_letV {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons (e.eval ρ) ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (letV e k) ρ P := h
theorem legWP_bindV_triv {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ a) (hc : NoVarLenPrimB c = true)
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hk : ∀ x : a.denote, LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons x ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (bindV c k) ρ P :=
  LegWP.mono c (fun x _ => hk x) (legWP_triv_of_noVarLen _ _ _ _ c ρ hc)
theorem legWP_ite {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a : Ty pqSig}
    {cond : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps pqPrimIface Γ a} {ρ : Env Γ} {P : a.denote → Prop}
    (hc : cond.eval ρ = true → LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) c ρ P)
    (hd : cond.eval ρ = false → LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) d ρ P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (.ite cond c d) ρ P := by
  dsimp only [LegWP]; cases hb : cond.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact hd hb; exact hc hb]
theorem legWP_caseOptV {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {kn : Comp pqxdhOps pqPrimIface Γ b}
    {ks : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hn : e.eval ρ = none → LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) kn ρ P)
    (hs : ∀ x, e.eval ρ = some x → LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (ks .zero) (.cons x ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (caseOptV e kn ks) ρ P := by
  dsimp only [caseOptV, LegWP]; cases he : e.eval ρ <;> [exact hn he; exact hs _ he]
theorem legWP_caseSumV {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b c : Ty pqSig}
    {e : Expr pqxdhOps Γ (.sum a b)} {kl : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) c}
    {kr : Var (b :: Γ) b → Comp pqxdhOps pqPrimIface (b :: Γ) c} {ρ : Env Γ} {P : c.denote → Prop}
    (hl : ∀ x, e.eval ρ = .inl x → LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (kl .zero) (.cons x ρ) P)
    (hr : ∀ y, e.eval ρ = .inr y → LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (kr .zero) (.cons y ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (caseSumV e kl kr) ρ P := by
  dsimp only [caseSumV, LegWP]; cases he : e.eval ρ <;> [exact hl _ he; exact hr _ he]
theorem legWP_sample {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {s} {b : Ty pqSig}
    {k : Var (s.ty :: Γ) s.ty → Comp pqxdhOps pqPrimIface (s.ty :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hk : ∀ x : s.ty.denote, SampOk s x →
      LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons x ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (bindV (samplePrim s) k) ρ P := hk
theorem legWP_query {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} (g : PTag)
    {e : Expr pqxdhOps Γ g.dom} {b : Ty pqSig}
    {k : Var (g.cod :: Γ) g.cod → Comp pqxdhOps pqPrimIface (g.cod :: Γ) b} {ρ : Env Γ}
    {P : b.denote → Prop} (hq : LegDomShort B_s B_p B_c g (e.eval ρ))
    (hk : ∀ y : g.cod.denote, pullAns HonestPrimAns g (e.eval ρ) y →
      LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons y ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (bindV (queryPrim g e) k) ρ P := ⟨hq, hk⟩

theorem legWP_hkdfRoC_bytes {B_s B_p B_c K : ℕ} {Γ Δ : List (Ty pqSig)}
    {st : Var Γ authStateTy} [Ext Γ Δ] {sec : Expr pqxdhOps Δ (B 192)} {ρ : Env Δ}
    (hRo : ∀ e ∈ roListV ((v st).eval ρ), DrKeyBytes32 e.2)
    {Q : (drKeyTy.denote × List (Bytes × drKeyTy.denote)) → Prop}
    (hQ : ∀ drOut, DrKeyBytes32 drOut.1 ∧ (∀ e ∈ drOut.2, DrKeyBytes32 e.2) → Q drOut) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (hkdfRoC K st sec) ρ Q :=
  LegWP.mono (hkdfRoC K st sec) hQ
    (legWP_prf_hkdfRoC _ B_s B_p B_c K st sec ρ (fun e he => ⟨hRo e he, hRo⟩)
      (fun dk hdk => ⟨drKey32_to_bytes32 hdk, fun e he => by
        rcases List.mem_cons.mp he with rfl | hm <;> [exact drKey32_to_bytes32 hdk; exact hRo e hm]⟩))

theorem legWP_rootRoC_bytes {B_s B_p B_c K : ℕ} {Γ Δ : List (Ty pqSig)}
    {st : Var Γ authStateTy} [Ext Γ Δ] {rk dh : Expr pqxdhOps Δ (B 32)} {ρ : Env Δ}
    (hRt : ∀ er ∈ rootListV ((v st).eval ρ), Pair32Bytes32 er.2)
    {Q : ((Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) → Prop}
    (hQ : ∀ rkOut, rkOut.1.1.length ≤ 32 ∧ (∀ er ∈ rkOut.2, Pair32Bytes32 er.2) → Q rkOut) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (rootRoC K st rk dh) ρ Q :=
  LegWP.mono (rootRoC K st rk dh) hQ
    (legWP_prf_rootRoC _ B_s B_p B_c K st rk dh ρ (fun er her => ⟨(hRt er her).1, hRt⟩)
      (fun _ _ hrk hck => ⟨hrk.le, fun er her => by
        rcases List.mem_cons.mp her with rfl | hm <;> [exact ⟨hrk.le, hck.le⟩; exact hRt er hm]⟩))

theorem legWP_sampAtCkC {B_s B_p B_c : ℕ} {Δ : List (Ty pqSig)}
    {idx s : Expr pqxdhOps Δ .nat} {chalP : Expr pqxdhOps Δ (.prod (B 32) (B 32))} {ρ : Env Δ}
    (hChal : (chalP.eval ρ).1.length ≤ 32 ∧ (chalP.eval ρ).2.length ≤ 32) {P : Bytes × Bytes → Prop}
    (hP : ∀ p : Bytes × Bytes, p.1.length ≤ 32 ∧ p.2.length ≤ 32 → P p) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (sampAtCkC idx chalP s) ρ P := by
  unfold sampAtCkC sampCkPairC
  refine legWP_letas (idx.eval ρ, (chalP.eval ρ, s.eval ρ)) rfl <|
    legWP_ite (fun _ => hP _ (by simpa [Expr.eval, Env.get] using hChal)) fun _ =>
      legWP_letU fun _ => legWP_sample fun _ _ => legWP_ite (fun _ => ?_) (fun _ => ?_)
  · exact legWP_sample fun r1 hr1 => legWP_sample fun r2 hr2 => hP (r1, r2) ⟨hr1.le, hr2.le⟩
  · exact legWP_query .chainKdfSeed trivial fun m hm => legWP_query .chainKdfNext trivial fun c hc =>
      hP (m, c) ⟨(honest_chainKdfSeed hm).le, (honest_chainKdfNext hc).le⟩

theorem legWP_recvFinishTagRunC {S : Setup} {K B_s B_p B_c : ℕ}
    {Γ₁ Δ : List (Ty pqSig)} (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] (ρ : Env Δ) (q : AuthQuery S)
    (hTag : match (v tag).eval ρ with
      | .inl opkT => CkBaseInv opkT.2.2.2.2.2.2.1
      | .inr noOpkT => CkBaseInv noOpkT.2.2.2.2.2.1)
    (hRes : ∀ drKey rk1 ck11 pt roC rootC, res?.eval ρ = some (drKey, rk1, ck11, pt, roC, rootC) →
      RespFit q ((aRecvUnfresh (.var .zero) (.var (.succ .zero))
          (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))).eval
          (.cons drKey (.cons rk1 (.cons ck11 (.cons pt .nil))))) ∧
        (∀ e ∈ roC, DrKeyBytes32 e.2) ∧ (∀ e ∈ rootC, Pair32Bytes32 e.2))
    {P : RSH.denote → Prop} (hOut : ∀ rsh : RSH.denote, RespFit q rsh.1 ∧ CkBaseInv rsh.2.1 → P rsh) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (recvFinishTagRunC S K tag res?) ρ P := by
  unfold recvFinishTagRunC
  refine legWP_letE fun rv? hrv? => legWP_caseSumV (fun opkT htg => ?_) (fun noOpkT htg => ?_)
  · simp only [eval_v_step] at htg; rw [htg] at hTag; rcases opkT with ⟨kjo, kE, bE, oE, usedT, msg, hstDec⟩
    (iterate 6 (apply legWP_letU; intro _))
    refine legWP_letas hstDec rfl <| legWP_letas hstDec.1 rfl <| legWP_caseOptV (fun _ => hOut _ ⟨trivial, hTag⟩) fun rv hrv => ?_
    simp only [eval_v_step, eval_v_refl, Env.get] at hrv; rcases rv with ⟨drKey, rk1, ck11, pt, roC, rootC⟩
    obtain ⟨hRespU, hroC, hrtC⟩ := hRes drKey rk1 ck11 pt roC rootC (hrv?.symm.trans hrv)
    refine legWP_letas drKey rfl <| legWP_letas rk1 rfl <| legWP_letas ck11 rfl <| legWP_letas pt rfl <|
      legWP_letas roC rfl <| legWP_letas rootC rfl <| legWP_letE fun opks' hopks' => ?_
    have hopkOK : ∀ e ∈ opks', OpkEntryOK e.2 := by
      rw [hopks']; intro e he; simp only [eMap, Expr.eval, eval_asOpkEntries, eval_v_step, eval_v_refl, Env.get, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he; have h0 := hTag.opk_ok e0 (List.mem_of_mem_take he0); split_ifs <;> exact h0
    refine legWP_bindV_triv _ rfl fun _ => legWP_caseOptV
      (fun _ => hOut _ ⟨by simpa [aRecvUnfresh, Expr.eval, Env.get] using hRespU, ckBaseInv_ahsUpd _ _ _ _ _ _
        (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
          (by simpa [Env.get] using hopkOK) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩)
      (fun _ _ => legWP_ite
        (fun _ => legWP_letU fun _ => legWP_bindV_triv _ rfl fun _ => legWP_letU fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
          (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
            (by simpa [Env.get] using hopkOK) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩)
        (fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
          (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
            (by simpa [Env.get] using hopkOK) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩))
  · simp only [eval_v_step] at htg; rw [htg] at hTag; rcases noOpkT with ⟨kjl, kE, bE, usedT, msg, hstDec⟩
    (iterate 5 (apply legWP_letU; intro _))
    refine legWP_letas hstDec rfl <| legWP_letas hstDec.1 rfl <| legWP_caseOptV (fun _ => hOut _ ⟨trivial, hTag⟩) fun rv hrv => ?_
    simp only [eval_v_step, eval_v_refl, Env.get] at hrv; rcases rv with ⟨drKey, rk1, ck11, pt, roC, rootC⟩
    obtain ⟨hRespU, hroC, hrtC⟩ := hRes drKey rk1 ck11 pt roC rootC (hrv?.symm.trans hrv)
    refine legWP_letas drKey rfl <| legWP_letas rk1 rfl <| legWP_letas ck11 rfl <| legWP_letas pt rfl <|
      legWP_letas roC rfl <| legWP_letas rootC rfl <| legWP_bindV_triv _ rfl fun _ => legWP_caseOptV
        (fun _ => hOut _ ⟨by simpa [aRecvUnfresh, Expr.eval, Env.get] using hRespU, ckBaseInv_ahsUpd _ _ _ _ _ _
          (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
            (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩)
        (fun _ _ => legWP_ite
          (fun _ => legWP_letU fun _ => legWP_bindV_triv _ rfl fun _ => legWP_letU fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
            (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
              (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩)
          (fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
            (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
              (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩))

theorem legWP_finishAuthRecvCkC {S : Setup} {K n : ℕ} {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rc' : Expr pqxdhOps Δ .nat)
    (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : (v msg).eval ρ = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hCt : msg0.aeadCt.length ≤ n) (hKem : msg0.hdr.kemCt.length = kyberCtLen)
    (hDk : DrKeyBytes32 (drKey.eval ρ)) (hRk : (rk1.eval ρ).length ≤ 32) (hCk : (p.eval ρ).2.length ≤ 32)
    (hBase : CkBaseInv ((v prep).eval ρ).2.2.2.2.2.2.2.2.1.1)
    (hTag : match ((v prep).eval ρ).2.2.2.2.2.2.2.2.2 with
      | .inl opkT => CkBaseInv opkT.2.2.2.2.2.2.1
      | .inr noOpkT => CkBaseInv noOpkT.2.2.2.2.2.1)
    {P : RSF.denote → Prop} (hOut : ∀ rsf : RSF.denote, RespFit q rsf.1 ∧ CkFhstInv rsf.2 → P rsf) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p) ρ P := by
  unfold finishAuthRecvCkC
  set dkV := drKey.eval ρ; set rkV := rk1.eval ρ; set ckV := (p.eval ρ).2
  set stV := ((v prep).eval ρ).2.2.2.2.2.2.2.2.1.1; set ftV := ((v prep).eval ρ).2.2.2.2.2.2.2.2.2
  refine legWP_letas (dkV, (rkV, (spqrSalt?.eval ρ, (rc'.eval ρ, p.eval ρ)))) rfl <|
    legWP_letas dkV rfl <| legWP_letas rkV rfl <|
    legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ =>
    legWP_letas ckV rfl <| legWP_letas stV rfl <| legWP_letas ftV rfl <|
    legWP_query (.deriveMsgKeys 32) trivial fun _ _ => legWP_letU fun _ => ?_
  refine legWP_query (.aeadDec 8318 _ _)
    (by simp only [LegDomShort, Expr.eval, eval_pkmAeadCt, eval_v_step, eval_v_refl, hMsg, preKeyMsgV]; exact hCt)
    fun pt? hdec => legWP_letE fun resV hresV => ?_
  refine legWP_recvFinishTagRunC _ _ _ q (by simpa [Env.get] using hTag)
    (fun dk' rk' ck' pt' ro' rt' hsome => ?_) (fun out hout => hOut _ ⟨hout.1, hout.2⟩)
  simp only [eval_v_refl, Env.get] at hsome; rw [hresV] at hsome
  cases pt? with
  | none => simp [eCaseOpt, Expr.eval] at hsome
  | some pt =>
      have hpt : pt.length ≤ msg0.aeadCt.length := by
        have h0 := honest_aeadDec hdec rfl
        simpa only [Expr.eval, eval_pkmAeadCt, eval_v_step, eval_v_refl, hMsg, preKeyMsgV] using h0
      simp only [eCaseOpt, Expr.eval, eval_asRoCache, eval_asRootRoCache, eval_v_step, eval_v_refl, Env.get] at hsome
      cases hsome
      refine ⟨?_, hBase.ro_ok, hBase.root_ok⟩
      rcases hq with ⟨u, j, o, rfl⟩ | ⟨u, j, l, rfl⟩ <;> exact ⟨hKem, hDk.1, hDk.2.1, hDk.2.2, hRk, hCk, hpt⟩

theorem legWP_finishAuthHybridSendHC {S : Setup} {K n : ℕ} {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (hst : Var Γ₁ authHybridStateTy) (sh : Var Γ₂ idealShadowTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) (q : AuthQuery S)
    (hBase : CkBaseInv ((v hst).eval ρ).1) (hSh : CkShadowInv ((v sh).eval ρ))
    (hArgs : let a := args.eval ρ
      let uE := a.2.1; let m01 := a.2.2.2.2.2.1; let keys6 := a.2.2.2.2.2.2.1
      let drKey := a.2.2.2.2.2.2.2.1; let rks4 := a.2.2.2.2.2.2.2.2.1
      let pqMsg := a.2.2.2.2.2.2.2.2.2.2.1; let aeadCt := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      let roC := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rootC := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ((∃ u i bu, q = .sendOPK u i bu m01.1 m01.2) ∨ (∃ u i bu, q = .sendNoOPK u i bu m01.1 m01.2)) ∧
      m01.1.length = m01.2.length ∧ uE.2.1.length ≤ 32 ∧ keys6.2.1.length ≤ 32 ∧
      keys6.2.2.2.1.length ≤ 1568 ∧ keys6.2.2.2.2.2.length ≤ 32 ∧ pqMsg.length ≤ 8192 ∧
      aeadCt.length ≤ m01.1.length + 24 ∧ DrKeyBytes32 drKey ∧ rks4.1.length ≤ 32 ∧
      rks4.2.2.2.length ≤ 32 ∧ (∀ e ∈ roC, DrKeyBytes32 e.2) ∧ (∀ e ∈ rootC, Pair32Bytes32 e.2))
    {P : (RSH.denote × idealShadowTy.denote) → Prop}
    (hOut : ∀ out, RespFit q out.1.1 ∧ CkBaseInv out.1.2.1 ∧ CkShadowInv out.2 → P out) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n) (finishAuthHybridSendHC S K hst sh args) ρ P := by
  obtain ⟨hq, hmEq, hikA, hekA, hkemCt, hephA, hpqMsg, hct, hdk, hrk, hck, hro, hrt⟩ := hArgs
  unfold finishAuthHybridSendHC
  set hst0 := (v hst).eval ρ; set sh0 := (v sh).eval ρ
  refine legWP_letE fun a0 ha0 => legWP_letas hst0.1 (by simp [hst0]) ?_
  rcases a0 with ⟨sid, uE, pp, isFresh, bu, ⟨m0, m1⟩, ⟨ekASk, ekAPk, ss, kemCt, ephASk, ephAPk⟩,
    drKey, ⟨rk1, ck1_0, mkSeed, ck1_1⟩, spqrSalt?, pqMsg, mks, ad, aeadCt, msgPlain, roC, rootC⟩
  simp only [← ha0] at hq hmEq hikA hekA hkemCt hephA hpqMsg hct hdk hrk hck hro hrt
  refine legWP_letas sid rfl <| legWP_letas uE (by simp [Expr.eval, Env.get]) <|
    legWP_letas pp (by simp [Expr.eval, Env.get]) <| legWP_letas isFresh (by simp [Expr.eval, Env.get]) <|
    legWP_letas bu (by simp [Expr.eval, Env.get]) <| legWP_letas (m0, m1) (by simp [Expr.eval, Env.get]) <|
    legWP_letas (ekASk, ekAPk, ss, kemCt, ephASk, ephAPk) (by simp [Expr.eval, Env.get]) <|
    legWP_letas drKey (by simp [Expr.eval, Env.get]) <|
    legWP_letas (rk1, ck1_0, mkSeed, ck1_1) (by simp [Expr.eval, Env.get]) <|
    legWP_letas spqrSalt? (by simp [Expr.eval, Env.get]) <| legWP_letas pqMsg (by simp [Expr.eval, Env.get]) <|
    legWP_letas mks (by simp [Expr.eval, Env.get]) <| legWP_letas ad (by simp [Expr.eval, Env.get]) <|
    legWP_letas aeadCt (by simp [Expr.eval, Env.get]) <| legWP_letas msgPlain (by simp [Expr.eval, Env.get]) <|
    legWP_letas roC (by simp [Expr.eval, Env.get]) <| legWP_letas rootC (by simp [Expr.eval, Env.get]) <|
    legWP_letas ekASk (by simp [Expr.eval, Env.get]) <| legWP_letas ekAPk (by simp [Expr.eval, Env.get]) <|
    legWP_letas ss (by simp [Expr.eval, Env.get]) <| legWP_letas kemCt (by simp [Expr.eval, Env.get]) <|
    legWP_letas ephASk (by simp [Expr.eval, Env.get]) <| legWP_letas ephAPk (by simp [Expr.eval, Env.get]) <|
    legWP_letas rk1 (by simp [Expr.eval, Env.get]) <| legWP_letas ck1_0 (by simp [Expr.eval, Env.get]) <|
    legWP_letas mkSeed (by simp [Expr.eval, Env.get]) <| legWP_letas ck1_1 (by simp [Expr.eval, Env.get]) ?_
  refine legWP_letV <| legWP_letV <| legWP_bindV_triv _ rfl fun _ => legWP_bindV_triv _ rfl fun _ => ?_
  (iterate 7 (apply legWP_letU; intro _))
  refine legWP_query .pow8 trivial fun _ _ => legWP_query .pow8 trivial fun _ _ =>
    legWP_bindV_triv _ rfl fun _ => legWP_letU fun _ =>
      legWP_letE fun sh' hsh' => legWP_letE fun hst' hhst' => legWP_letE fun resp hresp => ?_
  refine hOut ((resp, hst'), sh') ⟨?_, ?_, fun p hp => ?_⟩
  · rw [hresp]; simp only [Expr.eval, eval_peIkAPk, eval_v_step, eval_v_refl, Env.get]
    split_ifs <;> rcases hq with ⟨u, i, bu', rfl⟩ | ⟨u, i, bu', rfl⟩ <;>
      first | exact ⟨hmEq, hikA, hekA, hkemCt, hephA, hpqMsg, hct⟩
            | exact ⟨hmEq, hdk.1, hdk.2.1, hdk.2.2, hrk, hck, hikA, hekA, hkemCt, hephA, hpqMsg, hct⟩
  · rw [hhst']; exact ckBaseInv_ahsUpd _ _ _ _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa [Env.get] using hBase.prin_ok) (by simpa [Env.get] using hBase.spk_ok)
      (by simpa [Env.get] using hBase.opk_ok) (by simpa [Env.get] using hro) (by simpa [Env.get] using hrt))
  · rw [hsh'] at hp; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get] at hp; split_ifs at hp
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨hdk, hrk, hck⟩
      · exact hSh p hmem
    · exact hSh p hp

theorem legWP_prepareAuthHybridRecvHC {S : Setup} {K n : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (msg0 : PreKeyMsg) (hMsg : ((v x).eval ρ).2.2.2 = preKeyMsgV msg0)
    (hBase : CkBaseInv ((v hst).eval ρ).1) (hSh : CkShadowInv ((v sh).eval ρ))
    {P : Option preparedAuthRecvTy.denote → Prop} (hNone : P none)
    (hSome : ∀ prep : preparedAuthRecvTy.denote,
      msg0.hdr.kemCt.length = kyberCtLen ∧ CkBaseInv prep.2.2.2.2.2.2.2.2.1.1 ∧
      (∀ s, prep.2.2.2.2.2.2.1 = some s →
        DrKeyBytes32 (iasDrKeyV s) ∧ (iasRk1V s).length ≤ 32 ∧ (iasCk11V s).length ≤ 32) ∧
      (match prep.2.2.2.2.2.2.2.2.2 with
        | .inl opkT => CkBaseInv opkT.2.2.2.2.2.2.1
        | .inr noOpkT => CkBaseInv noOpkT.2.2.2.2.2.1) → P (some prep)) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n) (prepareAuthHybridRecvHC S K opk hst x sh) ρ P := by
  unfold prepareAuthHybridRecvHC
  refine legWP_letas ((v hst).eval ρ).1 (by simp) <| legWP_ite (fun _ => hNone) fun _ =>
    legWP_letas (preKeyMsgV msg0) (by simpa [Expr.eval] using hMsg) <|
    legWP_letas (preKeyMsgV msg0).1 (by simp [Env.get]) <|
    legWP_letU fun _ => legWP_ite (fun _ => hNone) fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_bindV_triv _ rfl fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_caseOptV (fun _ => hNone) fun _ _ => legWP_caseOptV (fun _ => hNone) fun _ _ =>
    legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ => ?_
  cases opk with
  | true =>
      simp only [↓reduceIte]
      refine legWP_caseOptV (fun _ => hNone) fun _ _ => legWP_letU fun _ => legWP_ite (fun _ => hNone) fun _ =>
        legWP_query .isCanonical trivial fun _ _ => legWP_query .isCanonical trivial fun _ _ =>
        legWP_ite (fun _ => hNone) fun _ => legWP_query .kemDecaps trivial fun _ hdec =>
        legWP_caseOptV (fun _ => hNone) fun _ hss => ?_
      have hkem : msg0.hdr.kemCt.length = kyberCtLen := by
        have h0 := honest_kemDecaps hdec hss; simpa [Expr.eval, Env.get, preKeyMsgV] using h0
      refine legWP_letU fun _ => legWP_letE fun hstDec hhstDec =>
        legWP_query .x25519 trivial fun _ _ => legWP_query .x25519 trivial fun _ _ =>
        legWP_query .x25519 trivial fun _ _ => legWP_query .x25519 trivial fun _ _ =>
        legWP_letU fun _ => legWP_query .x25519 trivial fun _ _ => legWP_bindV_triv _ rfl fun _ => ?_
      have hBaseD : CkBaseInv hstDec.1 := by rw [hhstDec]; exact ckBaseInv_ahsUpd _ _ _ _ _ _ (by simpa [Env.get] using hBase)
      (iterate 5 (apply legWP_letU; intro _))
      refine ⟨fun _ _ => legWP_triv_of_noVarLen _ _ _ _ _ _ rfl, ?_, fun m2 hm2 => ?_⟩
      · refine legWP_letas none rfl <| legWP_bindV_triv _ rfl fun _ => legWP_letE fun fTag hft => ?_
        apply hSome; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, hBaseD, (fun _ hs => by cases hs), ?_⟩
        rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
      · simp only [eval_v_step, eval_v_refl] at hm2; have hmOK := hSh m2 hm2
        refine legWP_letas (some m2.1) rfl <| legWP_bindV_triv _ rfl fun _ => legWP_letE fun fTag hft => ?_
        apply hSome; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, hBaseD, fun _ hs => ?_, ?_⟩
        · cases Option.some.inj hs; exact hmOK
        · rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine legWP_query .isCanonical trivial fun _ _ => legWP_query .isCanonical trivial fun _ _ =>
        legWP_ite (fun _ => hNone) fun _ => legWP_query .kemDecaps trivial fun _ hdec =>
        legWP_caseOptV (fun _ => hNone) fun _ hss => ?_
      have hkem : msg0.hdr.kemCt.length = kyberCtLen := by
        have h0 := honest_kemDecaps hdec hss; simpa [Expr.eval, Env.get, preKeyMsgV] using h0
      refine legWP_letU fun _ => legWP_letE fun hstDec hhstDec =>
        legWP_query .x25519 trivial fun _ _ => legWP_query .x25519 trivial fun _ _ =>
        legWP_query .x25519 trivial fun _ _ => legWP_letU fun _ =>
        legWP_query .x25519 trivial fun _ _ => legWP_bindV_triv _ rfl fun _ => ?_
      have hBaseD : CkBaseInv hstDec.1 := by rw [hhstDec]; exact ckBaseInv_ahsUpd _ _ _ _ _ _ (by simpa [Env.get] using hBase)
      (iterate 5 (apply legWP_letU; intro _))
      refine ⟨fun _ _ => legWP_triv_of_noVarLen _ _ _ _ _ _ rfl, ?_, fun m2 hm2 => ?_⟩
      · refine legWP_letas none rfl <| legWP_bindV_triv _ rfl fun _ => legWP_letE fun fTag hft => ?_
        apply hSome; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, hBaseD, (fun _ hs => by cases hs), ?_⟩
        rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
      · simp only [eval_v_step, eval_v_refl] at hm2; have hmOK := hSh m2 hm2
        refine legWP_letas (some m2.1) rfl <| legWP_bindV_triv _ rfl fun _ => legWP_letE fun fTag hft => ?_
        apply hSome; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, hBaseD, fun _ hs => ?_, ?_⟩
        · cases Option.some.inj hs; exact hmOK
        · rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
end HonestStateAndLegWP

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase
