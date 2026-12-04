/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval5 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt

/-!
# Canonical `Auth.msgk` (`#18 PQ-AU-SIM-mk`) Compiler Core (`PqCanonAuthMkSimCore`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Proves the 2-kind `init` / `step` / `finish` `PhaseOKG ∧ touched < canonSpace` cores
(`auMk_init_core`, `auMk_step_core`, `auMk_fin_core`) under `UnboundedAuthSide`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSimCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMMacros RAMSnapshot RAMWidthOK
  ShortAnsAt packBits ramRunPhase runnerIOK stepFuel wordsFor)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty foldML iterM pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authQT authRT)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin mkWire)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit compileRedB gsupp_bind_elim
  run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (mkH_phases_le)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t boolSer_t unitSer_t)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Native.Layout (LayOK)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (bool_layOK)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  boolLay boolSer bool_layEnc unitLay unitSer unit_layEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_tS_le
  boolSer_tS_le layW_authQ layW_bool layW_unit natFinishPC natHandlePC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero
  hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfMkCapG pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuMkNatRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n canonAuthNatFuels
  pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqChalAnsBudget pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (compQFit_true
  phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (compReq_pqECNatPrfMkG_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonAuMkG_redGenOK1HT
  canonAuMk_hp_le_hm canonSpace_lt_two_pow_w_of_ramWidthOK natFin_phaseOKG_and_touched_at
  natInit_phaseOKG_and_touched_at natStep_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon1Hp
  pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns auMkAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval1 (UnboundedAuthSide.toParam)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a (AuMkReach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval5 (canonAuMk_finish_ok
  canonAuMk_handle_ok canonAuMk_init_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSimBase (auMkReach_mkDynStInv
  auMk_encQ_div_le auMk_lq_le canonAuMkR_costAtS_off_le canonAuMkR_costAtS_on_le
  canonAuMk_finish_exactX_le_mkXF canonAuMk_handle_exactX_off_le_cOff
  canonAuMk_handle_exactX_on_le_cOn canonAuMk_init_exactX_le ge6_of_ge64 pos64)

/-! ## §1. Answer Predicates, Transducer Abbrev, & `gsupp`/`compQFit` Monotonicity -/

set_option linter.style.haveILetI false in
@[expose] def auMkShortAns (w : ℕ) (hw0 : 0 < w) (hw6 : 6 ≤ w) : AnsPred (auMkJ w hw6) :=
  letI := (auMkWS w hw6).domCodec
  letI := (auMkWS w hw6).pairCodec
  fun g x y =>
    ShortAnsAt (wireSpec (auMkJ w hw6))
      (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧
      auMkAns w hw0 g x y

noncomputable abbrev canonAuMkTrans (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) : OracleRAMTransducer :=
  letI := (auMkWS w (by omega)).domCodec
  letI := (auMkWS w (by omega)).pairCodec
  withKindFuels (compileRedB 35 w (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
    (canonAuMkR S b w (by omega)) (canonAuMkNatRC S b hw64 n (canonAuthHeadlineFuels S b n)))
    (canonAuthHeadlineFuels S b n).mkKs

private theorem gsupp_mem_bind {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (g : α → OracleComp (unifSpec + wireSpec I) β) (x : α) {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (g x)) : y ∈ gsupp I A (oa >>= g) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at hx hy ⊢
  exact ⟨some x, hx, hy⟩

theorem gsupp_mono_ans {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    gsupp I A₁ oa ⊆ gsupp I A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro v hv; rw [gsupp_pure_subset A₁ a hv]; simp [gsupp]
  | query_bind t mx ih =>
      intro v hv
      rcases t with n | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
          mem_support_bind_iff] at hv ⊢
        obtain ⟨u, h1, h2⟩ := hv; exact ⟨u, h1, ih u h2⟩
      · obtain ⟨u, hu, hvu⟩ := gsupp_bind_elim hv
        exact gsupp_mem_bind A₂ _ _ u
          (mem_gsupp_query A₂ g x u (hImp g x u (gsupp_query_inr_subset A₁ g x hu))) (ih u hvu)

private theorem iterM_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (step : α → OracleComp (unifSpec + wireSpec I) α) :
    ∀ (j : ℕ) (a₀ : α), gsupp I A₁ (iterM step j a₀) ⊆ gsupp I A₂ (iterM step j a₀)
  | 0, a₀ => gsupp_mono_ans hImp (pure a₀)
  | j + 1, _ => fun _ hv =>
      let ⟨a₁, ha₁, hv₁⟩ := gsupp_bind_elim hv
      gsupp_mem_bind A₂ _ _ a₁ (gsupp_mono_ans hImp _ ha₁) (iterM_gsupp_mono hImp step j a₁ hv₁)

private theorem foldML_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α β : Type} (step : α → β → OracleComp (unifSpec + wireSpec I) β) :
    ∀ (xs : List α) (z₀ : β), gsupp I A₁ (foldML step z₀ xs) ⊆ gsupp I A₂ (foldML step z₀ xs)
  | [], z₀ => gsupp_mono_ans hImp (pure z₀)
  | _ :: xs, _ => fun _ hv =>
      let ⟨z₁, hz₁, hv₁⟩ := gsupp_bind_elim hv
      gsupp_mem_bind A₂ _ _ z₁ (gsupp_mono_ans hImp _ hz₁) (foldML_gsupp_mono hImp step xs z₁ hv₁)

theorem compQFit_mono_ans_dom {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A₁ A₂ : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hA : ∀ g x y, A₁ g x y → A₂ g x y) (hQ : ∀ g x, Q₁ g x → Q₂ g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), compQFit A₂ Q₁ cm ρ → compQFit A₁ Q₂ cm ρ := by
  induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ h; exact hQ g (e.eval ρ) h
  | bind c k ihc ihk =>
      intro ρ ⟨hc, hk⟩; exact ⟨ihc ρ hc, fun x hx => ihk (.cons x ρ) (hk x (gsupp_mono_ans hA _ hx))⟩
  | ite b c d ihc ihd =>
      intro ρ h; dsimp only [compQFit] at h ⊢; split_ifs at h ⊢ <;> [exact ihc ρ h; exact ihd ρ h]
  | caseOpt e n s ihn ihs =>
      intro ρ h; dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h <;> [exact ihn ρ h; exact ihs _ h]
  | caseSum e l r ihl ihr =>
      intro ρ h; dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h <;> [exact ihl _ h; exact ihr _ h]
  | iter m e body ihb =>
      intro ρ h j hj a ha
      exact ihb (.cons a ρ) (h j hj a (iterM_gsupp_mono hA _ j (e.eval ρ) ha))
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp | consumeFirstM K l p _ ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | foldM K l z fn ihf =>
      intro ρ h j hj x hx acc hacc
      exact ihf (.cons x (.cons acc ρ))
        (h j hj x hx acc (foldML_gsupp_mono hA _ ((l.eval ρ).take j) (z.eval ρ) hacc))

/-! ## §2. Static Helpers & 2-Kind Phase Cores (`init`, `step`, `finish`) -/

private theorem auMk_compXB_exactX (w : ℕ) (hw6 : 6 ≤ w) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (auMkJ w hw6) Γ t) :
    CompXB (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) cm
      (exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) cm) :=
  compXB_exactX _ _ _ (auMkAns_gsuppFiniteAll w (by omega)) cm

private theorem auMk_layoutOK (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (nIO : ℕ) :
    let hw0 : 0 < w := by omega
    let hw6 : 6 ≤ w := by omega
    let R := canonAuMkR S b w hw0
    let EC := pqECNatPrfMkG w hw6 authAnsCap
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.init) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.handle) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.finish) := by
  have hw0 : 0 < w := by omega
  have hw6 : 6 ≤ w := by omega
  obtain ⟨⟨_, r1⟩, ⟨_, r2⟩, ⟨_, r3⟩⟩ := mkH_phases_le (cap := authAnsCap) S b tightWidths hw64 hw6 hw0
  exact ⟨pqCanonLayoutOK ((compReq_pqECNatPrfMkG_eq w hw6 _ authAnsCap _).trans_le r1),
    pqCanonLayoutOK ((compReq_pqECNatPrfMkG_eq w hw6 _ authAnsCap _).trans_le r2),
    pqCanonLayoutOK ((compReq_pqECNatPrfMkG_eq w hw6 _ authAnsCap _).trans_le r3)⟩

private theorem inOK_pqCanonHB_of_len_le {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO) : InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  have hn_lt : bs.length < 2 ^ w := by unfold canonSpace at hsp; omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwne : w ≠ 0 := by omega
  have hwf : wordsFor w bs.length ≤ wordsFor w nIO := by
    simp only [wordsFor, hwne, ↓reduceIte]; exact Nat.div_le_div_right (by omega)
  dsimp only [pqCanonHB, pqCanonFB]; omega

theorem authGame_kind_Zero_or_One (S : Setup) (t : AuthQuery S) :
    ((authGame S).kind t = 0 ↔ authQueryKind t = 0) ∧
    ((authGame S).kind t ≠ 0 ↔ (authGame S).kind t = 1 ∧ authQueryKind t = 1) := by
  have hlt : (authQueryKind t).val < 2 := (authQueryKind t).isLt
  have hkeq : (authGame S).kind t = (authQueryKind t).val := rfl
  rcases h : authQueryKind t with ⟨_ | _ | k, hk⟩
  · simp [hkeq, h]
  · simp [hkeq, h]
  · omega

@[expose] def auMkDeltaInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuMkR S b w hw0).init.cost + 1000000000)

@[expose] def auMkDelta0 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).msgk 0

@[expose] def auMkDelta1 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).msgk 1

@[expose] def auMkHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

private theorem auMk_hp2Kind_add_fin_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    hp2Kind (pqCanonHB w (authNIO n)) (auMkDeltaInit S b w hw0 n)
      (auMkDelta0 S b n) (auMkDelta1 S b n) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) +
        (35 * (canonAuMkR S b w hw0).finish.cost + (canonAuthHeadlineFuels S b n).mkXF)) ≤
      auMkHm S b n := by
  have hSide := UnboundedAuthSide.toParam hs
  have hw0 : 0 < w := by have := hSide.1.1; omega
  have h := canonAuMk_hp_le_hm (n := n) S b hw0
    (q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2) hc0 hc1
  dsimp only [pqCanon1Hp, canonAuthHeadlineFuels, canonAuthNatFuels, hp2Kind,
    auMkDeltaInit, auMkDelta0, auMkDelta1, auMkHm] at h ⊢
  generalize (canonAuMkR S b w hw0).init.cost = ci at h ⊢
  generalize (canonAuMkR S b w hw0).finish.cost = cf at h ⊢
  generalize (canonAuthSplitNums S b).msgk = sp at h ⊢
  generalize pqCanonHB w (authNIO n) = hb at h ⊢
  generalize pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n = hm at h ⊢
  omega

set_option linter.style.haveILetI false in
theorem auMk_init_core {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (u : Unit) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    let hw6 : 6 ≤ w := by omega
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let nIO := authNIO n
    let R := canonAuMkR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) R
      (canonAuMkNatRC S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG (I := auMkJ w hw6) w RAMMacros.none sEnc (auMkAns w hw0) R0.initP R0.tInit
      (RAMSnapshot.empty numRegs) ((mkWire (authGame S)).cIn.encode u) R.init (.cons u .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
        ((mkWire (authGame S)).withBridge (wireBridgeT (auMkJ w hw6))).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auMkDeltaInit S b w hw0 n)
            (auMkDelta0 S b n) (auMkDelta1 S b n) 0 0 (auMkHm S b n) R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auMkJ w hw6) (auMkAns w hw0))
        (ramRunPhase (spec := wireSpec (auMkJ w hw6)) w RAMMacros.none R0.initP R0.tInit
          (RAMSnapshot.empty numRegs) ((mkWire (authGame S)).cIn.encode u)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) := by
  cases u
  have hSide := UnboundedAuthSide.toParam hs
  have hw64 : 64 ≤ w := hSide.1.1; have hw192 : w ≤ 192 := hSide.1.2
  have hw0 : 0 < w := pos64 hw64; have hw6 : 6 ≤ w := ge6_of_ge64 hw64
  letI := (auMkWS w hw6).domCodec; letI := (auMkWS w hw6).pairCodec
  let nIO := authNIO n; let R := canonAuMkR S b w hw0
  let E := pqAuthEMF w; let EC := pqECNatPrfMkG w hw6 authAnsCap
  have hgI := (canonAuMkG_redGenOK1HT S b hw64 hw192).init (auMk_compXB_exactX w hw6 R.init)
  obtain ⟨hLayI, _, _⟩ := auMk_layoutOK S b hw64 nIO
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hHm0 : pqCanonHB w nIO + auMkDeltaInit S b w hw0 n ≤ auMkHm S b n := by
    have h0 := auMk_hp2Kind_add_fin_le_hm hs (Nat.zero_le _) (Nat.zero_le _)
    dsimp only at h0; rw [hp2Kind_zero] at h0; exact Nat.le_of_add_right_le h0
  have hbs : (mkWire (authGame S)).cIn.encode () = [] := rfl
  have htDI : ndesSlopeTD unitLay w ((mkWire (authGame S)).cIn.encode ()).length ≤
      70 * (nIO + 1) + 30000 := by
    rw [hbs]; simp only [unitLay, ndesSlopeTD, laySlope, layConst, List.length_nil]; omega
  have hBoth := natInit_phaseOKG_and_touched_at (I := auMkJ w hw6)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auMkAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init)
    (pqCanonHB w nIO + auMkDeltaInit S b w hw0 n) (auMkHm S b n) 1000000000
    (35 * R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 (canonAuMkNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).init R.init)
    (pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSI_max)
    unitLay (layW_unit w) rfl (unitSer w []) (unitSer_t w []) R.init hgI le_rfl
    ((mkWire (authGame S)).withBridge (wireBridgeT (auMkJ w hw6))).cAIn.decodeOut
    (pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hSide.2.2.2) hLayI le_rfl hHm0
    ((mkWire (authGame S)).cIn.encode ())
    (inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 (by rw [hbs]; exact Nat.zero_le _))
    (by rw [hbs, unit_layEnc]; rfl) (by simp [unitLay, LayOK]) trivial htDI
    (unitSer_tS_le w) (fun _ => rfl)
    (Nat.add_le_add_left (canonAuMk_init_exactX_le hw64 hw192 S b ()) _) le_rfl
    (canonAuMk_init_ok hSide (Nat.zero_le n) ()).1
  exact ⟨phaseOKG_rel_mono (fun _ _ ⟨hd, hinv⟩ =>
    ⟨hd, by dsimp only [NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩) hBoth.1, hBoth.2⟩

private theorem auMk_tB_on_le_delta0 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10725 * (canonAuthSplitNums S b).msgk.cOn +
      4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1)) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).msgk 0 := by
  dsimp only [pqCanonDelta]
  generalize (canonAuthSplitNums S b).msgk.cOn = cOn at hb ⊢
  generalize authKindCounts b 0 = m0 at hb ⊢
  omega

private theorem auMk_tB_off_le_delta1 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10835 * (canonAuthSplitNums S b).msgk.cOff + 30 * (n + 1) + 400000000) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).msgk 1 := by
  dsimp only [pqCanonDelta]
  generalize (canonAuthSplitNums S b).msgk.cOff = cOff at hb ⊢
  omega

private theorem phaseFuel_canonAuMkNatRC_step (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (auMkJ w (ge6_of_ge64 hw64)) Γ t) :
    phaseFuel 35 (canonAuMkNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).step cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 := rfl

private theorem compilePhase_natHandlePC_indep_t {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {w : ℕ} (hw : 0 < w)
    (E : Compile.ExprCompile.ExtCode pqAtomicOps) (EC : Compile.CompCompile.ExtCodeC pqAtomicOps I)
    (FB req x1 x2 lB tD1 tS1 tD2 tS2 : ℕ) {tQ tR : Ty pqAtomicSig}
    (L : Native.Layout.Lay tQ) (hLW : Native.Des.LayW w L)
    (Sr : Native.SerI.NSerI w sEnc Compile.Phase.regLen tR []) (dst : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    compilePhase w E EC (natHandlePC hw FB req x1 lB tD1 tS1 L hLW Sr dst) cm =
    compilePhase w E EC (natHandlePC hw FB req x2 lB tD2 tS2 L hLW Sr dst) cm := rfl

private theorem auMk_tB_on_sum_le (cOn m0 n : ℕ) :
    1925 * cOn + (8800 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) ≤
      10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1) := by omega

private theorem auMk_tB_off_sum_le (cOff n : ℕ) :
    35 * cOff + (10800 * cOff + 30 * (n + 1) + 400000000) ≤
      10835 * cOff + 30 * (n + 1) + 400000000 := by omega

private theorem auMk_stepFuel_on_arith (hCost qTot cOn m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 5800000000 + 150 * (n + 1)))
        (10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) +
      (7 + (2 + 2 * 480005010)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 5800000000 + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 5800000000 + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
  exact le_min (by omega) (by omega)

private theorem auMk_stepFuel_off_arith (hCost qTot cOff n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10835 * cOff + 30 * (n + 1) + 400000000) +
      (7 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

private theorem auMk_boolSer_tS_le (w nIO : ℕ) (o : Bool) :
    5 + (boolSer w []).time o + 5 ≤ 100 * (nIO + 1) + 40000000 :=
  le_trans (boolSer_tS_le w nIO o) (by omega)

set_option linter.style.haveILetI false in
theorem auMk_step_core {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (snap : RAMSnapshot numRegs)
    (s : (canonAuMkR S b w (by have := hs.1.1; omega)).σ.denote) (t : AuthQuery S)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) (hsum : c0 + c1 < b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ n)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auMkDeltaInit S b w (by have := hs.1.1; omega) n)
      (auMkDelta0 S b n) (auMkDelta1 S b n) c0 c1 (auMkHm S b n)
      (canonAuMkR S b w (by have := hs.1.1; omega)).σ snap s)
    (hR : AuMkReach S b n (c0 + c1) s) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    let hw6 : 6 ≤ w := by omega
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let nIO := authNIO n
    let R := canonAuMkR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuMkNatRC S b hw64 n F
    let fuel := stepFuel w (phaseFuel 35 rc.step R.handle) F.mkKs (authGame S) t
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG (I := auMkJ w hw6) w RAMMacros.none sEnc (auMkAns w hw0)
      (compilePhase w (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) rc.step R.handle)
      fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auMkDeltaInit S b w hw0 n)
            (auMkDelta0 S b n) (auMkDelta1 S b n) c0' c1' (auMkHm S b n) R.σ p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auMkJ w hw6) (auMkAns w hw0))
          (ramRunPhase (spec := wireSpec (auMkJ w hw6)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) rc.step R.handle)
            fuel snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auMkJ w hw6) (auMkAns w hw0))
        (ramRunPhase (spec := wireSpec (auMkJ w hw6)) w RAMMacros.none
          (compilePhase w (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) rc.step R.handle)
          fuel snap ((authGame S).encQ t)) →
      out = BitCodec.encode ((authGame S).decR t out)) := by
  have hSide := UnboundedAuthSide.toParam hs
  have hw64 : 64 ≤ w := hSide.1.1; have hw192 : w ≤ 192 := hSide.1.2
  have hw0 : 0 < w := pos64 hw64; have hw6 : 6 ≤ w := ge6_of_ge64 hw64
  let nIO := authNIO n
  let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
  let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
  have hc0' : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0
    · exact hk0 h0
    · exact hc0
  have hc1' : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0
    · omega
    · exact hk1 h0
  have hinS : InOK w (pqCanonHB w nIO) ((authGame S).encQ t) :=
    inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 (le_trans hlen (authNIO_ge_n n))
  have htDS : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 := by
    have h1 := authQ_ndesSlopeTD_le (w := w) t hlen
    change ndesSlopeTD authQLay w (BitCodec.encode t).length ≤ 70 * (n + 1) + 30000; omega
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hSide.2.2.2
  have hqFit : ValFitsW w sEnc authQT ((authCodec S).qenc t) :=
    authQ_valFitsW_of_fits hSide.2.2.1 hw64 t (by
      have hnIO := authNIO_ge_n n
      unfold Fits canonSpace at *; have : (BitCodec.encode t).length ≤ n := hlen; omega)
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then 480005010 else 150000
  let Pser : authRT.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then 20000000 else 6000
  have htS_max : tS ≤ pqCanonTSMax nIO := by dsimp only [tS, pqCanonTSMax]; split_ifs <;> omega
  have hWS := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hBS := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := by
    intro r ⟨hnoDh, hrlen⟩; dsimp only [tS]; split_ifs with h0 <;>
    · simp only [h0, ↓reduceIte] at hrlen; have := authRSer_tS_le w t hnoDh hrlen; omega
  letI := (auMkWS w hw6).domCodec; letI := (auMkWS w hw6).pairCodec
  let R := canonAuMkR S b w hw0; let E := pqAuthEMF w; let EC := pqECNatPrfMkG w hw6 authAnsCap
  let F := canonAuthHeadlineFuels S b n; let rc := canonAuMkNatRC S b hw64 n F
  let sp := (canonAuthSplitNums S b).msgk; let m0 := authKindCounts b 0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  have hHm' := Nat.le_of_add_right_le (auMk_hp2Kind_add_fin_le_hm hs hc0' hc1')
  have hgS := (canonAuMkG_redGenOK1HT S b hw64 hw192).handleAt (auMk_compXB_exactX w hw6 R.handle)
  obtain ⟨_, hLayS, _⟩ := auMk_layoutOK S b hw64 nIO
  have hOk := canonAuMk_handle_ok hSide le_rfl hsum hR t hlen
  have hGs := hOk.2.1
  have hDyn := auMkReach_mkDynStInv hR
  have hq9 := auMk_encQ_div_le t hlen
  have hL9 := auMk_lq_le n hs.2.2.1
  have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost R.handle ρ)
  let tB := if (authGame S).kind t = 0 then
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1)))
        (10725 * sp.cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
    else
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10835 * sp.cOff + 30 * (n + 1) + 400000000)
  have hPG : ∀ v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0) (wireEval R.handle ρ), Pser v.1 := by
    intro v hv; obtain ⟨hnoDh, -, h2e7, h6k⟩ := hGs v hv; refine ⟨hnoDh, ?_⟩
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]; exact h2e7
    · simp only [h0, ↓reduceIte]; exact h6k ((authGame_kind_Zero_or_One S t).2.mp h0).2
  have htB_ok : 35 * costAtS R.handle ρ + exactX (auMkAns w hw0) E EC R.handle ρ ≤ tB := by
    dsimp only [tB]
    by_cases h0 : (authGame S).kind t = 0
    · have hc_on := canonAuMkR_costAtS_on_le S b w hw0 s t
        ((authGame_kind_Zero_or_One S t).1.mp h0)
      have hxS := canonAuMk_handle_exactX_on_le_cOn S b n hw64 hw192 t h0
        (Nat.zero_lt_of_lt (hk0 h0)) hDyn hq9 hL9
      simp only [h0, ↓reduceIte]
      exact le_min (Nat.add_le_add hCostUnif (hxS.trans (Nat.min_le_left _ _)))
        (le_trans (Nat.add_le_add hc_on (hxS.trans (Nat.min_le_right _ _)))
          (auMk_tB_on_sum_le sp.cOn m0 n))
    · have hc_off := canonAuMkR_costAtS_off_le S b w hw0 s t
        ((authGame_kind_Zero_or_One S t).2.mp h0).2
      have hxS := canonAuMk_handle_exactX_off_le_cOff S b n hw64 hw192 t h0 hDyn hq9 hL9
      simp only [h0, ↓reduceIte]
      exact le_min (Nat.add_le_add hCostUnif (hxS.trans (Nat.min_le_left _ _)))
        (le_trans (Nat.add_le_add hc_off (hxS.trans (Nat.min_le_right _ _)))
          (auMk_tB_off_sum_le sp.cOff n))
  have hΔ_ok : hp2Kind (pqCanonHB w nIO) (auMkDeltaInit S b w hw0 n)
      (auMkDelta0 S b n) (auMkDelta1 S b n) c0 c1 + (tD + tB) ≤
      hp2Kind (pqCanonHB w nIO) (auMkDeltaInit S b w hw0 n)
        (auMkDelta0 S b n) (auMkDelta1 S b n) c0' c1' := by
    dsimp only [c0', c1', tB, tD]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]; rw [← hp2Kind_step_zero]
      exact Nat.add_le_add_left (auMk_tB_on_le_delta0 S b n _ (Nat.min_le_right _ _)) _
    · simp only [h0, ↓reduceIte, Nat.add_zero]; rw [← hp2Kind_step_nonzero]
      exact Nat.add_le_add_left (auMk_tB_off_le_delta1 S b n _ (Nat.min_le_right _ _)) _
  have hfuel_ok :
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.mkKs (authGame S) t := by
    have hpf := phaseFuel_canonAuMkNatRC_step S b hw64 n R.handle
    have hmk : F.mkKs = pqCanonKindList 10850 m0 n 280 100 6800050000 sp := rfl
    dsimp only [natHandlePC, tD, tB, tS]
    rw [hpf, hmk]
    dsimp only [stepFuel, pqCanonKindList]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]
      exact auMk_stepFuel_on_arith R.handle.cost b.q_total sp.cOn m0 n _
    · have hk1_eq := ((authGame_kind_Zero_or_One S t).2.mp h0).1
      simp only [h0, ↓reduceIte]
      simp only [hk1_eq, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact auMk_stepFuel_off_arith R.handle.cost b.q_total sp.cOff n _
  have hCodeEq : compilePhase w E EC rc.step R.handle =
      compilePhase w E EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
          tD tS authQLay (layW_authQ hw64) (authRSer w []) 3) R.handle :=
    compilePhase_natHandlePC_indep_t hw0 E EC (pqCanonFB w nIO) (compReq E EC R.handle) F.mkXS
      0 (compLen E EC R.handle) F.mkTDS F.mkTSS tD tS authQLay (layW_authQ hw64) (authRSer w []) 3
      R.handle
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := fun r ⟨hnoDh, _⟩ => by
    rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  let mkStep := fun (B : ℕ) (hBS' : auMkHm S b n + tS ≤ B) (hsnap' : ∀ a ∈ snap.touched, a < B)
      {β : Type} (rd : authRT.denote → β) (dec : List Bool → β)
      (hOut : ∀ r, Pser r → dec ((authRSer w []).bits r) = rd r) =>
    natStep_phaseOKG_and_touched_at (I := auMkJ w hw6) (B := B) hw0 RAMMacros.none sEnc
      (auMkAns w hw0) E EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
      (hp2Kind (pqCanonHB w nIO) (auMkDeltaInit S b w hw0 n) (auMkDelta0 S b n)
        (auMkDelta1 S b n) c0 c1)
      (hp2Kind (pqCanonHB w nIO) (auMkDeltaInit S b w hw0 n) (auMkDelta0 S b n)
        (auMkDelta1 S b n) c0' c1')
      (auMkHm S b n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 rc.step R.handle) F.mkKs (authGame S) t)
      hBS' authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      R.handle hgS le_rfl rd dec Pser hPG hWS hLayS hΔ_ok hHm' htS_ok hOut snap hsnap' hInv
      ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
      htDS htB_ok hfuel_ok hOk.1
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hBS_any : auMkHm S b n + tS ≤ B_any := le_trans hBS (Nat.le_max_left _ _)
  refine ⟨hCodeEq.symm ▸
      (mkStep B_any hBS_any hsnap_any ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).1,
    fun hsnap_tch _ _ ho =>
      (mkStep (canonSpace S b (b.q_ro + b.q_roRoot) nIO) hBS hsnap_tch
        ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).2 (hCodeEq ▸ ho),
    fun {out c_end} ho => ?_⟩
  obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries (I := auMkJ w hw6) w RAMMacros.none sEnc (auMkAns w hw0)
      (fun _ _ => True) _ _ snap ((authGame S).encQ t) R.handle ρ id _
      (mkStep B_any hBS_any hsnap_any (fun r => (authRSer w []).bits r) id (fun _ _ => rfl)).1
      (compQFit_true _ _ _) (wireAnsPred (I := auMkJ w hw6) (auMkAns w hw0))
      (fun _ _ _ _ hy => hy) (some (out, c_end)) (hCodeEq ▸ ho)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  rw [show out = (authRSer w []).bits v.1 from hrel.1, authRSer_bits w [] t (hGs v hvg).1,
    authGame_decR_encode]

set_option linter.style.haveILetI false in
theorem auMk_fin_core {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (snap : RAMSnapshot numRegs)
    (s : (canonAuMkR S b w (by have := hs.1.1; omega)).σ.denote) (bv : Bool)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auMkDeltaInit S b w (by have := hs.1.1; omega) n)
      (auMkDelta0 S b n) (auMkDelta1 S b n) c0 c1 (auMkHm S b n)
      (canonAuMkR S b w (by have := hs.1.1; omega)).σ snap s)
    (hR : AuMkReach S b n (c0 + c1) s) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    let hw6 : 6 ≤ w := by omega
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let nIO := authNIO n
    let R := canonAuMkR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) R
      (canonAuMkNatRC S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG (I := auMkJ w hw6) w RAMMacros.none sEnc (auMkAns w hw0) R0.finishP R0.tFin snap
      ((mkWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        ((mkWire (authGame S)).withBridge (wireBridgeT (auMkJ w hw6))).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auMkJ w hw6) (auMkAns w hw0))
          (ramRunPhase (spec := wireSpec (auMkJ w hw6)) w RAMMacros.none R0.finishP R0.tFin snap
            ((mkWire (authGame S)).cAOut.encode bv)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auMkJ w hw6) (auMkAns w hw0))
        (ramRunPhase (spec := wireSpec (auMkJ w hw6)) w RAMMacros.none R0.finishP R0.tFin snap
          ((mkWire (authGame S)).cAOut.encode bv)) →
      ∃ o' tail, (mkWire (authGame S)).cOut.decode out = some (o', tail)) := by
  have hSide := UnboundedAuthSide.toParam hs
  have hw64 : 64 ≤ w := hSide.1.1; have hw192 : w ≤ 192 := hSide.1.2
  have hw0 : 0 < w := pos64 hw64; have hw6 : 6 ≤ w := ge6_of_ge64 hw64
  let nIO := authNIO n
  have htSF_max : 100 * (nIO + 1) + 40000000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWF := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSF_max hSide.2.2.2
  have hBF := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSF_max
  have hbs_len : ((mkWire (authGame S)).cAOut.encode bv).length ≤ nIO := by
    have h1 : ((mkWire (authGame S)).cAOut.encode bv).length = 1 := by cases bv <;> rfl
    have h512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hSide.2.1
    have hn := authNIO_ge_n n; omega
  have hinF := inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 hbs_len
  have htDF : ndesSlopeTD boolLay w ((mkWire (authGame S)).cAOut.encode bv).length ≤
      70 * (nIO + 1) + 30000 := by
    have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
    change ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ _; rw [hlen]
    simp only [boolLay, ndesSlopeTD, laySlope, layConst]; omega
  have htSF := auMk_boolSer_tS_le w nIO
  letI := (auMkWS w hw6).domCodec; letI := (auMkWS w hw6).pairCodec
  let R := canonAuMkR S b w hw0; let E := pqAuthEMF w; let EC := pqECNatPrfMkG w hw6 authAnsCap
  let F := canonAuthHeadlineFuels S b n
  have hgF := (canonAuMkG_redGenOK1HT S b hw64 hw192).finish (auMk_compXB_exactX w hw6 R.finish)
  obtain ⟨_, _, hLayF⟩ := auMk_layoutOK S b hw64 nIO
  have hΔF := auMk_hp2Kind_add_fin_le_hm hs hc0 hc1
  dsimp only at hΔF
  have htBF := Nat.add_le_add_left
    (canonAuMk_finish_exactX_le_mkXF hw64 hw192 S b n s bv (auMkReach_mkDynStInv hR))
    (35 * R.finish.cost)
  have hFitsF := (canonAuMk_finish_ok hSide le_rfl hR bv).1
  let pc := natFinishPC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) F.mkXF
    (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) (boolSer w []) 3
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := auMkAns w hw0) (cm := R.finish)
    (natDesSerOK_finishVR_at (I := auMkJ w hw6) hw0 RAMMacros.none
      sEnc (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      (hp2Kind (pqCanonHB w nIO) (auMkDeltaInit S b w hw0 n) (auMkDelta0 S b n)
        (auMkDelta1 S b n) c0 c1)
      (auMkHm S b n) F.mkXF (compLen E EC R.finish)
      (35 * R.finish.cost + F.mkXF) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
      boolLay (layW_bool w) rfl (boolSer w [])
      (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) (hgF.toGenOKCF.1 _ _ _)
      (fun bs' o => bs' = (boolSer w []).bits o) (fun _ => True)
      (fun v => v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0) (wireEval R.finish (.cons s (.cons bv .nil))))
      (fun _ _ => trivial) hWF hLayF hΔF (fun o _ => htSF o) (fun _ _ => rfl) snap s hInv
      ((mkWire (authGame S)).cAOut.encode bv) hinF
      (bool_layEnc bv).symm (bool_layOK bv) trivial htDF)
  have hPhaseBits := phaseOKG_of_genOKCF hgF.toGenOKCF pc le_rfl snap
    ((mkWire (authGame S)).cAOut.encode bv) (.cons s (.cons bv .nil)) htBF
    (le_rfl : pc.tPre + (35 * R.finish.cost + F.mkXF) + pc.tSuf + 1 ≤
      phaseFuel 35 (canonAuMkNatRC S b hw64 n F).fin R.finish)
    id (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => p.1 = (boolSer w []).bits o)
    hdsBits hFitsF
  refine ⟨phaseOKG_rel_mono (fun p o heq => by rw [heq]; cases o <;> rfl) hPhaseBits,
    fun hsnap_tch out c_end ho =>
      (natFin_phaseOKG_and_touched_at (I := auMkJ w hw6)
        (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auMkAns w hw0) E EC
        (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
        (hp2Kind (pqCanonHB w nIO) (auMkDeltaInit S b w hw0 n) (auMkDelta0 S b n)
          (auMkDelta1 S b n) c0 c1)
        (auMkHm S b n) F.mkXF (35 * R.finish.cost + F.mkXF)
        (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
        (phaseFuel 35 (canonAuMkNatRC S b hw64 n F).fin R.finish)
        hBF boolLay (layW_bool w) rfl (boolSer w []) (boolSer_t w []) R.finish hgF le_rfl
        ((mkWire (authGame S)).withBridge (wireBridgeT (auMkJ w hw6))).cOut.decodeOut
        (fun _ => True) (fun _ _ => trivial) hWF hLayF hΔF
        (fun o _ => htSF o) (fun o _ => by cases o <;> rfl) snap hsnap_tch hInv
        ((mkWire (authGame S)).cAOut.encode bv) hinF
        (bool_layEnc bv).symm (bool_layOK bv) trivial htDF htBF le_rfl hFitsF).2 ho,
    fun {out c_end} ho => ?_⟩
  obtain ⟨out', c', hsome, -, -, o, -, -, hout⟩ :=
    phaseOKG_q_where_halts_queries (I := auMkJ w hw6) w RAMMacros.none sEnc (auMkAns w hw0)
      (fun _ _ => True) _ _ snap ((mkWire (authGame S)).cAOut.encode bv) R.finish
      (.cons s (.cons bv .nil)) id _ hPhaseBits (compQFit_true _ _ _)
      (wireAnsPred (I := auMkJ w hw6) (auMkAns w hw0)) (fun _ _ _ _ hy => hy)
      (some (out, c_end)) ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  exact ⟨o, [], by dsimp only [id] at hout; rw [hout]; cases o <;> rfl⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSimCore
