/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaCore

/-!
# `#19` (`PQ-AU-SIM-cpa`) `KernelSim2Q` Assembler & Regime A / B Witnesses (`PqCanonAuthCpaSimClose`)

**Not trusted.** Untrusted proof module (`Computational/Proofs/`, `std3` axioms only).

Assembles the compiled 2-stage `(k, rem)`-indexed `KernelSim2Q` simulation contract
`AuthCanonKernelSimGT.cpa_kernel` for `(canonAuthHeadlineRedsT S b w n).cpa` across **all**
`AuShcrWidthHyps S b w n` and `nQ ≤ min n (2 ^ 20)` (**zero** `n ≤ ramWireMax` hypothesis in the
core engine), reusing the 6 native `PhaseOKG` closers from `PqCanonAuthCpaCore` together with the
standalone `GuardedQueriesWithin` (`AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)`) invariant.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaSimClose

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMSnapshot TwoStageRAMTransducer stepFuel)
open _root_.ReductionDsl (Mid)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin cpaWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaPayloadTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  aeadCpa1KeyKindProgH cpaKindChDoneC cpaKindFinishC cpaKindHandlePostC cpaKindHandlePreC
  cpaKindInitC cpaKindResumeC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin
  compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaDomShort (CpaQueryShort
  canonAuCpaR2_compQFit_chDone canonAuCpaR2_compQFit_finish canonAuCpaR2_compQFit_handlePost
  canonAuCpaR2_compQFit_handlePre canonAuCpaR2_compQFit_init canonAuCpaR2_compQFit_resume
  canonAuCpaR2_reachOK2QY cpaQueryShort_of_encQ cpaReach1 cpaReach2 cpaReachP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore (allGameQueries_mono'
  wireEval1_reachN_queriesWithin wireEval2_reachN_queriesWithin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (canonAuthHeadlineRedsT
  canonAuthHeadlineRedsT_cpa_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths canonAuthPTag
  canonAuthPrimR2 pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono preRel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaCore (CpaReach1 CpaReach2 CpaReachP
  auCpaAns_eq_nativeAnsAG auCpaHm auCpaHp1 auCpaHp2 auCpaHpCD auCpaHp_le_hm auCpa_cd_core
  auCpa_fin_core auCpa_init_core auCpa_post_core auCpa_pre_core auCpa_res_core c01_update_eq c0Of
  c1Of canonAuCpaR2_eq_reSamp canonAuCpaTrans_fields_eq_arm2T cpaReach1_toReach2 cpa_init_reach
  cpa_post_reach cpa_pre_reach cpa_res_reach headline_cpa_eq_arm2T phaseOKG_congr_pt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonestQ (auCpaJ auCpaWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaPhaseFits (AuCpaSide cpaFullStTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaRes (hw0Of64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (AuthQueryWellFormed
  auShcrAns encQ_auth_wellFormed_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim (MidRelKR auShcrSim_witness_regimeB_w192_n130 auSimWitnessAdvB authAdv_isGameKindB_bounds authGame_kind_lt_two isGameKindB kernelSim2Q_withKindFuels2_coupKR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs (AuShcrWidthHyps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthHeadlineReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuCpaNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonHB pqCanonWitnessBudgetA
  pqCanonWitnessBudgetB pqCanonWitnessSetup)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt)

/-! ## 1. Standalone Unconditional `GuardedQueriesWithin` (`auCpa_qw1_at`, `auCpa_qw2_of_midReach`) -/

section DomainQueriesWithin

private theorem cpaQueryShort_2pow17_of_encQ {S : Setup} {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    {q : AuthQuery S} (hq : ((authGame S).encQ q).length ≤ nQ) :
    CpaQueryShort (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) q := by
  have h0 := cpaQueryShort_of_encQ q (hq.trans hnQ)
  have h17 : (2 ^ 20) / 9 ≤ 2 ^ 17 := by decide
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      exact ⟨h0.1.trans h17, h0.2.trans h17⟩
  | roQuery _ => exact h0.trans h17
  | roRootQuery _ _ => exact ⟨h0.1.trans h17, h0.2.trans h17⟩
  | _ => trivial

private theorem auCpaCap_le :
    32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
      auAuthPrimCapG authAnsCap (.inl .kemEncaps) / 9 ≤ 2 ^ 17 := by decide

private theorem auCpaCap_ld :
    32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
      auAuthPrimCapG authAnsCap (.inl .kemDecaps) / 9 ≤ 2 ^ 17 := by decide

private theorem auCpaCap_lrt :
    32 ≤ 2 ^ 17 ∧ auAuthPrimCapG authAnsCap (.inl .x25519) / 9 ≤ 2 ^ 17 :=
  ⟨by decide, by decide⟩

private theorem auAuthPrimCapG_canon_eq (W : CanonWidths) (cap : ℕ) (t : AuthPTag) :
    auAuthPrimCapG cap (canonAuthPTag W t) = auAuthPrimCapG cap t := by
  rcases t with pt | ft
  · cases pt <;> rfl
  · cases ft <;> simp [canonAuthPTag, auAuthPrimCapG, auPTagCapG]

def AuCpaDomReach1 (S : Setup) (b : QueryBudget) (k : ℕ)
    (s : cpaFullStTy.denote) : Prop :=
  cpaReach1 (2 ^ 17) (AuthKindFuels.ofBudget S b).K_cap b.q_total k s

def AuCpaDomReach2 (S : Setup) (b : QueryBudget)
    (s : cpaFullStTy.denote) : Prop :=
  cpaReach2 (2 ^ 17) (AuthKindFuels.ofBudget S b).K_cap b.q_total b.q_total b.q_total s

def AuCpaDomReachP (S : Setup) (b : QueryBudget)
    (pv : (embedTy cpaPayloadTy).denote)
    (s : cpaFullStTy.denote) : Prop :=
  cpaReachP (2 ^ 17) (AuthKindFuels.ofBudget S b).K_cap b.q_total pv s

def AuCpaMidReach (S : Setup) (b : QueryBudget) (nQ : ℕ) :
    Mid (authSpec S) Bool (embedTy cpaPayloadTy).denote
      cpaFullStTy.denote (Bytes × Bytes × Bytes) → Prop
  | .done _ s => AuCpaDomReach2 S b s
  | .paused _ _ pv s k =>
      AuCpaDomReachP S b pv s ∧
      ∀ ans, AllGameQueries (fun t₂ => ((authGame S).encQ t₂).length ≤ nQ) (k ans)

set_option linter.constructorNameAsVariable false in
private theorem auCpa_domReach_bundle (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20) :
    (∀ v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).init (.cons () .nil)),
      AuCpaDomReach1 S b b.q_total v.2) ∧
    (∀ k s (t : AuthQuery S), k < b.q_total →
      ((authGame S).encQ t).length ≤ nQ →
      AuCpaDomReach1 S b (k + 1) s →
      ∀ v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
          (wireEval (canonAuCpaR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Sum.elim (fun u => AuCpaDomReach1 S b k u.2)
          (fun u => AuCpaDomReachP S b u.2.1 u.2.2) v) ∧
    (∀ k s, k ≤ b.q_total → AuCpaDomReach1 S b k s →
      AuCpaDomReach2 S b s) := by
  let capGa := auAuthPrimCapG authAnsCap
  have hcap : ∀ t, AuthPTagInRange tightWidths t →
      capGa (canonAuthPTag tightWidths t) ≤ capGa t :=
    fun t _ => (auAuthPrimCapG_canon_eq tightWidths authAnsCap t).le
  have hReach := canonAuCpaR2_reachOK2QY S b hw0 capGa capGa hcap
    (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) b.q_total b.q_total
    auCpaCap_le auCpaCap_ld auCpaCap_lrt
  exact ⟨hReach.rInit,
    fun k s t hk ht hs => hReach.rPre k s hk hs t (cpaQueryShort_2pow17_of_encQ hnQ ht),
    hReach.rCD⟩

set_option linter.constructorNameAsVariable false in
private theorem auCpa_domQW_facts (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20) :
    let J := kiPrJ w hw0
    let A := auShcrAns w hw0
    let Q := AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)
    let R := canonAuCpaR2 S b w hw0
    let R2k := cpaReach2 (2 ^ 17) (AuthKindFuels.ofBudget S b).K_cap b.q_total b.q_total
    (compQFit A Q R.init (.cons () .nil) ∧
      ∀ p ∈ gsupp J A (wireEval R.init (.cons () .nil)), AuCpaDomReach1 S b b.q_total p.2) ∧
    (∀ k s t, k < b.q_total → AuCpaDomReach1 S b (k + 1) s → ((authGame S).encQ t).length ≤ nQ →
      compQFit A Q R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
          Sum.elim (fun p => AuCpaDomReach1 S b k p.2) (fun p => AuCpaDomReachP S b p.2.1 p.2.2) v)) ∧
    (∀ s bOut, compQFit A Q R.chDone (.cons s (.cons bOut .nil))) ∧
    (∀ k s, k ≤ b.q_total → AuCpaDomReach1 S b k s → AuCpaDomReach2 S b s) ∧
    (∀ (y : Option Bytes) pv s, AuCpaDomReachP S b pv s →
      compQFit A Q R.resume (.cons s (.cons pv (.cons y .nil))) ∧
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), R2k b.q_total v.2) ∧
    (∀ k s t, k < b.q_total → R2k (k + 1) s → ((authGame S).encQ t).length ≤ nQ →
      compQFit A Q R.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))),
          R2k k v.2)) ∧
    (∀ (y : Option Bytes) s bOut, compQFit A Q R.finish (.cons s (.cons bOut (.cons y .nil)))) := by
  let capGa := auAuthPrimCapG authAnsCap
  have hcap : ∀ t, AuthPTagInRange tightWidths t →
      capGa (canonAuthPTag tightWidths t) ≤ capGa t :=
    fun t _ => (auAuthPrimCapG_canon_eq tightWidths authAnsCap t).le
  have hReach := canonAuCpaR2_reachOK2QY S b hw0 capGa capGa hcap
    (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) b.q_total b.q_total
    auCpaCap_le auCpaCap_ld auCpaCap_lrt
  exact ⟨⟨canonAuCpaR2_compQFit_init S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17),
      hReach.rInit⟩,
    fun k s t hk hs ht =>
      have hq := cpaQueryShort_2pow17_of_encQ hnQ ht
      ⟨canonAuCpaR2_compQFit_handlePre S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17)
         (2 ^ 17) _ _ auCpaCap_le auCpaCap_ld auCpaCap_lrt s t hs hq,
       hReach.rPre k s hk hs t hq⟩,
    fun s bOut =>
      canonAuCpaR2_compQFit_chDone S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17) s bOut,
    hReach.rCD,
    fun y pv s hRP =>
      ⟨canonAuCpaR2_compQFit_resume S b hw0 capGa capGa hcap
         (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) _ _ s pv y hRP.2 hRP.1,
       hReach.rRes pv s hRP y trivial⟩,
    fun k s₀ t₀ hk hs₀ ht₀ =>
      have hq := cpaQueryShort_2pow17_of_encQ hnQ ht₀
      ⟨canonAuCpaR2_compQFit_handlePost S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17)
         (2 ^ 17) _ _ auCpaCap_le auCpaCap_ld auCpaCap_lrt s₀ t₀ hs₀ hq,
       hReach.rPost k s₀ hk hs₀ t₀ hq⟩,
    fun y s bOut =>
      canonAuCpaR2_compQFit_finish S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17) s bOut y⟩

section OpaqueDomQW

attribute [local irreducible] cpaKindInitC cpaKindHandlePreC cpaKindChDoneC
  cpaKindResumeC cpaKindHandlePostC cpaKindFinishC
  AuCpaDomReach1 AuCpaDomReach2 AuCpaDomReachP cpaReach2

set_option linter.constructorNameAsVariable false in
theorem auCpa_qw1_and_midReach_at {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) oa) :
    GuardedQueriesWithin (kiPrJ w hw0) (auShcrAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
      (wireEval1 (canonAuCpaR2 S b w hw0) (fun _ => oa) () b.q_total
        (cpaWire (authGame S)).cAOut.defaultVal) ∧
    (∀ cm ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
        (wireEval1 (canonAuCpaR2 S b w hw0) (fun _ => oa) () b.q_total
          (cpaWire (authGame S)).cAOut.defaultVal),
      AuCpaMidReach S b nQ cm.2) := by
  obtain ⟨hI, hP, hC, rCD, -, -, -⟩ := auCpa_domQW_facts S b hw0 hnQ
  have hw1 := wireEval1_reachN_queriesWithin (authGame S).encQ (auShcrAns w hw0)
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonAuCpaR2 S b w hw0)
    (AuCpaDomReach1 S b) (AuCpaDomReach2 S b) (AuCpaDomReachP S b)
    b.q_total nQ () hI hP hC rCD (cpaWire (authGame S)).cAOut.defaultVal oa hFit
  refine ⟨hw1.1, ?_⟩
  rintro ⟨_, m⟩ hcm
  have h := hw1.2 _ hcm
  cases m <;> exact h

set_option linter.constructorNameAsVariable false in
theorem auCpa_qw1_at {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) oa) :
    GuardedQueriesWithin (kiPrJ w hw0) (auShcrAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
      (wireEval1 (canonAuCpaR2 S b w hw0) (fun _ => oa) () b.q_total
        (cpaWire (authGame S)).cAOut.defaultVal) :=
  (auCpa_qw1_and_midReach_at hw0 hnQ hFit).1

set_option linter.constructorNameAsVariable false in
theorem auCpa_qw2_of_midReach {S : Setup} {b : QueryBudget} {w : ℕ} {hw0 : 0 < w}
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    {m : Mid (authSpec S) Bool (canonAuCpaR2 S b w hw0).π.denote
      (canonAuCpaR2 S b w hw0).σ.denote (Bytes × Bytes × Bytes)}
    (hm : AuCpaMidReach S b nQ m) (y : Option Bytes) :
    GuardedQueriesWithin (kiPrJ w hw0) (auShcrAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
      (wireEval2 (canonAuCpaR2 S b w hw0) m y b.q_total
        (cpaWire (authGame S)).cAOut.defaultVal) := by
  obtain ⟨-, -, -, -, hRes, hPost, hFin⟩ := auCpa_domQW_facts S b hw0 hnQ
  exact wireEval2_reachN_queriesWithin (authGame S).encQ (auShcrAns w hw0)
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonAuCpaR2 S b w hw0)
    (cpaReach2 (2 ^ 17) (AuthKindFuels.ofBudget S b).K_cap b.q_total b.q_total)
    (AuCpaDomReachP S b)
    b.q_total nQ y (cpaWire (authGame S)).cAOut.defaultVal
    (hRes y) hPost (hFin y) m (by cases m with | done _ _ => trivial | paused _ _ _ _ _ => exact hm)

end OpaqueDomQW

end DomainQueriesWithin

/-! ## 2. `KernelSim2Q` Assembly via `PqCanonAuthCpaCore` Phase Closers -/

section OpaqueAssembly

attribute [local irreducible] cpaKindInitC cpaKindHandlePreC cpaKindChDoneC
  cpaKindResumeC cpaKindHandlePostC cpaKindFinishC
  AuCpaDomReach1 AuCpaDomReach2 AuCpaDomReachP

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **General `(n, nQ)` `KernelSim2Q` closer (`auCpa_kernelSim2Q_at`)** valid across all
`AuShcrWidthHyps S b w n` and `nQ ≤ min n (2 ^ 20)` (**zero** `n ≤ ramWireMax` hypothesis!). -/
theorem auCpa_kernelSim2Q_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : AuShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_n : nQ ≤ n) (hw0 : 0 < w)
    {YOK : Option Bytes → Prop}
    (hY : ∀ y, YOK y → ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) oa)
    (hKinds : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB (authGame S) kk) (authKindCounts b kk))
    {R_tr : TwoStageRAMTransducer}
    (hR : R_tr = (canonAuthHeadlineReds S b w n).cpa) :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b)) YOK
      (cpaWire (authGame S)) R_tr w b.q_total oa () := by
  have hw64 := h.hw64
  have hSide : AuCpaSide S b w n := ⟨h.hw64, h.hw192, h.hS, h.hwOK⟩
  cases Subsingleton.elim hw0 (hw0Of64 hw64)
  let hw0' := hw0Of64 hw64
  rw [hR, headline_cpa_eq_arm2T S b hw64 n hw0']
  let nIO := authNIO n
  let Hm := auCpaHm S b n
  let R := canonAuCpaR2 S b w hw0'
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuCpaNatRC2 S b hw64 n F
  have hTF := canonAuCpaTrans_fields_eq_arm2T S b hw64 n hw0'
  obtain ⟨rI_dom, rPre_dom, rCD_dom⟩ := auCpa_domReach_bundle S b hw0' hnQ
  let Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun _ rem snap s =>
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaHp1 S b w hw0' n (c0Of b rem) (c1Of b rem)) Hm R.σ
        snap s
  let Reach₁ : ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop :=
    fun k rem s =>
      (k ≤ b.q_total ∧ (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧
        CpaReach1 S b w hw0' n nQ (b.q_total - k + 1) s) ∧
      AuCpaDomReach1 S b k s
  let InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun _ snap s =>
      ∃ c0 c1, c0 ≤ authKindCounts b 0 ∧ c1 ≤ authKindCounts b 1 ∧
        NatInvAt w sEnc (pqCanonHB w nIO) (auCpaHpCD S b w hw0' n c0 c1) Hm R.σ snap s
  let ReachD : Bool → R.σ.denote → Prop :=
    fun _ s => (∃ ks ≤ 2 * b.q_total + 4, CpaReach2 S b w hw0' n nQ ks s) ∧ AuCpaDomReach2 S b s
  let InvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop :=
    fun rem _ snap pv s =>
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaHp1 S b w hw0' n (c0Of b rem) (c1Of b rem)) Hm
        (.prod R.π R.σ) snap (pv, s)
  let ReachP : (Fin 2 → ℕ) → AuthQuery S → R.π.denote → R.σ.denote → Prop :=
    fun rem _ pv s =>
      ((∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧
        ∃ kp ≤ b.q_total + 1, CpaReachP S b w hw0' n nQ kp pv s) ∧
      AuCpaDomReachP S b pv s
  let Inv₂ : Option Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun y _ rem snap s =>
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ nIO ∧
        NatInvAt w sEnc (pqCanonHB w nIO) (auCpaHp2 S b w hw0' n (c0Of b rem) (c1Of b rem)) Hm R.σ
          snap s
  let Reach₂ : Option Bytes → ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop :=
    fun _ k rem s =>
      k ≤ b.q_total ∧ (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧
        ∃ ks ≤ b.q_total + 2 + (b.q_total - k), CpaReach2 S b w hw0' n nQ ks s
  have hA_eq := auCpaAns_eq_nativeAnsAG w hw0'
  have hx1 : ((cpaWire (authGame S)).cIn₁.encode ()).length ≤ nIO := by
    have : ((cpaWire (authGame S)).cIn₁.encode ()).length = 0 := rfl
    omega
  exact kernelSim2Q_withKindFuels2_coupKR
    (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0')
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
    (canonAuCpaR2 S b w hw0') (canonAuCpaR2_eq_reSamp S b w hw0')
    YOK (cpaWire (authGame S)) (n := nQ) (authKindCounts b)
    (pqAuthEMF w) (pqECNatAuthPrimG w hw0' authAnsCap)
    rc F.cpaKsPre F.cpaKsPost
    (authGame_kind_lt_two S)
    Inv₁ Reach₁ InvD ReachD InvP ReachP Inv₂ Reach₂ oa ()
    (by
      refine phaseOKG_congr_pt hw0' hTF.initP hTF.tInit ?_
      have h0 : c0Of b (authKindCounts b) = 0 := Nat.sub_self _
      have h1 : c1Of b (authKindCounts b) = 0 := Nat.sub_self _
      dsimp only [Inv₁]; rw [h0, h1]
      exact (auCpa_init_core hSide hnQ_n () hx1).1)
    (fun v hv => by
      have hdom := rI_dom v hv
      rw [hA_eq] at hv
      refine ⟨⟨le_rfl, fun _ => le_rfl, ?_⟩, hdom⟩
      rw [Nat.sub_self, Nat.zero_add]
      exact (cpa_init_reach hSide hnQ_n hw0').2 v hv)
    (fun k rem snap s t kk hk hr hlen hI ⟨⟨hk_le, hrem, hR₁⟩, _⟩ => by
      letI : BitCodec (Σ g : (auCpaJ w hw0').Tag, ((auCpaJ w hw0').dom g).denote) :=
        (auCpaWS w hw0').domCodec
      letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw0').Tag, ((auCpaJ w hw0').dom g).denote),
        (wireSpec (auCpaJ w hw0')).Range q) := (auCpaWS w hw0').pairCodec
      refine phaseOKG_congr_pt hw0' hTF.handlePreP
        (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) hTF.tPre hTF.tPreK) ?_
      have hupd := c01_update_eq b rem hrem hk hr
      have hc0_next : (if (authGame S).kind t = 0 then c0Of b rem + 1 else c0Of b rem) ≤
          authKindCounts b 0 := by rw [← hupd.1]; exact Nat.sub_le _ _
      have hc1_next : (if (authGame S).kind t = 0 then c1Of b rem else c1Of b rem + 1) ≤
          authKindCounts b 1 := by rw [← hupd.2.1]; exact Nat.sub_le _ _
      have hP := (auCpa_pre_core hSide hnQ_n hnQ
        (by omega : b.q_total - (k + 1) + 1 ≤ 2 * b.q_total + 4)
        snap s t hlen hc0_next hc1_next hI hR₁).1
      exact phaseOKG_rel_mono
        (preRel_mono R t (authGame S) (cpaWire (authGame S)).cCh
          (fun _ _ hi => by dsimp only [Inv₁]; rw [hupd.1, hupd.2.1]; exact hi)
          (fun _ _ _ hi => by dsimp only [InvP]; rw [hupd.1, hupd.2.1]; exact hi)) hP)
    (fun k rem s t kk hk hr hlen ⟨⟨hk_le, hrem, hR₁⟩, hD₁⟩ v hv => by
      have hD_pre := rPre_dom k s t (Nat.lt_of_succ_le hk_le) hlen hD₁ v hv
      rw [hA_eq] at hv
      have hupd := c01_update_eq b rem hrem hk hr
      have hGs := cpa_pre_reach hSide hnQ_n hnQ
        (by omega : b.q_total - (k + 1) + 1 ≤ 2 * b.q_total + 4) hw0' s t hR₁ hlen
      rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
      · refine ⟨⟨by omega, hupd.2.2, ?_⟩, hD_pre⟩
        have hstep := (hGs.2.1 r s' hv).2.2
        have heq : b.q_total - (k + 1) + 1 + 1 = b.q_total - k + 1 := by omega
        rwa [heq] at hstep
      · exact ⟨⟨hupd.2.2, b.q_total - (k + 1) + 1 + 1, by omega, (hGs.2.2 c pv s' hv).2.2⟩, hD_pre⟩)
    (fun k rem snap s bb hI ⟨⟨hk_le, _hrem, hR₁⟩, _⟩ => by
      letI : BitCodec (Σ g : (auCpaJ w hw0').Tag, ((auCpaJ w hw0').dom g).denote) :=
        (auCpaWS w hw0').domCodec
      letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw0').Tag, ((auCpaJ w hw0').dom g).denote),
        (wireSpec (auCpaJ w hw0')).Range q) := (auCpaWS w hw0').pairCodec
      refine phaseOKG_congr_pt hw0' hTF.chDoneP hTF.tCD ?_
      have hC := (auCpa_cd_core hSide (by omega : b.q_total - k + 1 ≤ 2 * b.q_total + 4)
        (Nat.sub_le _ _) (Nat.sub_le _ _) snap s bb hI hR₁).1
      exact phaseOKG_rel_mono (fun _ _ ⟨hd, hi⟩ => ⟨hd, c0Of b rem, c1Of b rem,
        Nat.sub_le _ _, Nat.sub_le _ _, hi⟩) hC)
    (fun k _ s _ ⟨⟨hk_le, _, hR₁⟩, hD₁⟩ _ _ =>
      ⟨⟨b.q_total - k + 1, by omega, cpaReach1_toReach2 hR₁ hnQ_n hnQ⟩, rCD_dom k s hk_le hD₁⟩)
    (fun bb snap s ⟨c0, c1, hc0, hc1, hI⟩ ⟨⟨ks, hks, hRD⟩, _⟩ y hy => by
      refine phaseOKG_congr_pt hw0' hTF.finishP hTF.tFin ?_
      exact (auCpa_fin_core hSide hnQ hks
        (auCpaHp_le_hm (hw0 := hw0') hSide hc0 hc1).1 snap s bb y (hY y hy) hI hRD).1)
    (fun rem t snap pv s hI ⟨⟨_hrem, kp, hkp, hRP⟩, _⟩ y hy => by
      letI : BitCodec (Σ g : (auCpaJ w hw0').Tag, ((auCpaJ w hw0').dom g).denote) :=
        (auCpaWS w hw0').domCodec
      letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw0').Tag, ((auCpaJ w hw0').dom g).denote),
        (wireSpec (auCpaJ w hw0')).Range q) := (auCpaWS w hw0').pairCodec
      refine phaseOKG_congr_pt hw0' hTF.resumeP hTF.tRes ?_
      have hy' := hY y hy
      have hRes := (auCpa_res_core hSide hnQ_n hnQ (by omega : kp ≤ 2 * b.q_total + 4)
        (Nat.sub_le _ _) (Nat.sub_le _ _) t snap pv s y hy' hI hRP).1
      exact phaseOKG_rel_mono (fun _ _ ⟨hd, hi⟩ => ⟨hd, hy', hi⟩) hRes)
    (fun rem t pv s ⟨⟨hrem, kp, hkp, hRP⟩, _⟩ y hy v hv => by
      rw [hA_eq] at hv
      have hRch := cpa_res_reach hSide hnQ_n hnQ (by omega : kp ≤ 2 * b.q_total + 4)
        hw0' t s pv y hRP (hY y hy)
      exact ⟨le_rfl, hrem, kp + 1, by omega, (hRch.2 v hv).2.2⟩)
    (fun y k rem snap s t kk hk hr hlen ⟨hy, hI⟩ ⟨hk_le, hrem, ks, hks, hR₂⟩ => by
      letI : BitCodec (Σ g : (auCpaJ w hw0').Tag, ((auCpaJ w hw0').dom g).denote) :=
        (auCpaWS w hw0').domCodec
      letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw0').Tag, ((auCpaJ w hw0').dom g).denote),
        (wireSpec (auCpaJ w hw0')).Range q) := (auCpaWS w hw0').pairCodec
      refine phaseOKG_congr_pt hw0' hTF.handlePostP
        (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) hTF.tPost hTF.tPostK) ?_
      have hupd := c01_update_eq b rem hrem hk hr
      have hc0_next : (if (authGame S).kind t = 0 then c0Of b rem + 1 else c0Of b rem) ≤
          authKindCounts b 0 := by rw [← hupd.1]; exact Nat.sub_le _ _
      have hc1_next : (if (authGame S).kind t = 0 then c1Of b rem else c1Of b rem + 1) ≤
          authKindCounts b 1 := by rw [← hupd.2.1]; exact Nat.sub_le _ _
      have hPost := (auCpa_post_core hSide hnQ_n hnQ (by omega : ks ≤ 2 * b.q_total + 4)
        snap s t hlen hc0_next hc1_next hI hR₂).1
      exact phaseOKG_rel_mono
        (fun _ _ ⟨hd, hi⟩ => ⟨hd, hy, by rw [hupd.1, hupd.2.1]; exact hi⟩) hPost)
    (fun _ k rem s t kk hk hr hlen ⟨hk_le, hrem, ks, hks, hR₂⟩ v hv => by
      rw [hA_eq] at hv
      have hupd := c01_update_eq b rem hrem hk hr
      have hRch := cpa_post_reach hSide hnQ_n hnQ (by omega : ks ≤ 2 * b.q_total + 4)
        hw0' s t hR₂ hlen
      exact ⟨by omega, hupd.2.2, ks + 1, by omega, (hRch.2 v hv).2.2⟩)
    (fun y _ rem snap s ⟨hy, hI⟩ ⟨_, _, ks, hks, hR₂⟩ bb => by
      refine phaseOKG_congr_pt hw0' hTF.finishP hTF.tFin ?_
      exact (auCpa_fin_core hSide hnQ (by omega : ks ≤ 2 * b.q_total + 4)
        (auCpaHp_le_hm (hw0 := hw0') hSide (Nat.sub_le _ _) (Nat.sub_le _ _)).2 snap s bb y hy hI
        hR₂).1)
    hFit hKinds
    (auCpa_qw1_at hw0' hnQ hFit)
    (fun mid m hm y _ => by
      refine auCpa_qw2_of_midReach hnQ ?_ y
      rcases mid with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩
      · simp only [MidRelKR] at hm
        exact hm.2.2.2
      · cases hm
      · cases hm
      · simp only [MidRelKR] at hm
        obtain ⟨rfl, hk, _, _, ⟨_, _, hSP⟩, hkFit, _⟩ := hm
        obtain rfl := eq_of_heq hk
        exact ⟨hSP, hkFit⟩)

/-- **`#19` Generic T-Headline Closer (`auCpa_kernel_closed_of_eq`):** discharges
`AuthCanonKernelSimGT.cpa_kernel` for any `R : AuthReds` with
`R.cpa = (canonAuthHeadlineReds S b w n).cpa`. -/
public theorem auCpa_kernel_closed_of_eq {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (hw0 : 0 < w)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    {R : AuthReds} (hR : R.cpa = (canonAuthHeadlineReds S b w n).cpa) :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run () :=
  have hn20 : n ≤ 2 ^ 20 := hs.2.2.1
  auCpa_kernelSim2Q_at (AuShcrWidthHyps.ofUnboundedAuthSide hs) hn20 le_rfl hw0
    (fun _ hy => hy) hFit (authAdv_isGameKindB_bounds A) hR

/-- **`#19` Primary Headline Closer (`auCpa_kernel_closed`):** matches
`AuthCanonKernelSimGT.cpa_kernel` on `(canonAuthHeadlineRedsT S b w n).cpa` verbatim with **0 extra
hypotheses**! -/
public theorem auCpa_kernel_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) (canonAuthHeadlineRedsT S b w n).cpa w b.q_total A.1.run () :=
  auCpa_kernel_closed_of_eq hs (by have := hs.1.1; omega) A hFit
    (canonAuthHeadlineRedsT_cpa_eq S b hs.1.1 n)

/-- **Wire-Cap-Free Core `KernelSim2Q` (`auCpa_kernel_wellFormed_core`):** discharges `KernelSim2Q`
on `AllGameQueries AuthQueryWellFormed A.1.run` at **any** `AuShcrWidthHyps S b w n` (covering both
Regime A `w = 64, n = 2 ^ 20` and Exact Regime B `w = 192, n = 2 ^ 130` with **zero wire-cap ceiling**). -/
public theorem auCpa_kernel_wellFormed_core {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) (hw0 : 0 < w)
    (A : BoundedAdv (AuthAdversary S) b)
    (hWF : AllGameQueries AuthQueryWellFormed A.1.run)
    {R : AuthReds} (hR : R.cpa = (canonAuthHeadlineReds S b w n).cpa) :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run () := by
  have hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ min n (2 ^ 20)) A.1.run :=
    allGameQueries_mono'
      (fun q hq => le_min
        ((encQ_auth_wellFormed_len_le h.hS hq).trans h.hn)
        ((encQ_auth_wellFormed_len_le h.hS hq).trans (by unfold authWireMin; decide)))
      A.1.run hWF
  exact auCpa_kernelSim2Q_at h (Nat.min_le_right _ _) (Nat.min_le_left _ _) hw0
    (fun _ hy => hy) hFit (authAdv_isGameKindB_bounds A) hR

end OpaqueAssembly

/-! ## 3. Closed Zero-Hypothesis Exact Regime B (`w = 192, n = 2 ^ 130`) `KernelSim2Q` Witness -/

section Witnesses

/-- **Exact Regime B (`w = 192, n = 2 ^ 130, q_total = 2 ^ 30, q_on = 2 ^ 16`)** closed 0-hypothesis
wire-cap-free `KernelSim2Q` witness on `(canonAuthHeadlineRedsT pqCanonWitnessSetup pqCanonWitnessBudgetB 192 (2 ^ 130)).cpa`
and multi-query adversary `auSimWitnessAdvB`. -/
public theorem pqCanonAuthCpa_sim_witness_regimeB_w192_n130 :
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetB
    let hw0 : 0 < 192 := by decide
    let A := auSimWitnessAdvB
    AuShcrWidthHyps S b 192 (2 ^ 130) ∧
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn 192 hw0)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO (2 ^ 130))
      (cpaWire (authGame S)) (canonAuthHeadlineRedsT S b 192 (2 ^ 130)).cpa 192 b.q_total A.1.run () := by
  dsimp only
  have hWB := auShcrSim_witness_regimeB_w192_n130
  have hWH : AuShcrWidthHyps pqCanonWitnessSetup pqCanonWitnessBudgetB 192 (2 ^ 130) :=
    hWB.2.2.2.2.1
  have hWF : AllGameQueries AuthQueryWellFormed auSimWitnessAdvB.1.run :=
    hWB.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hWH,
    auCpa_kernel_wellFormed_core hWH (by decide) auSimWitnessAdvB hWF
      (canonAuthHeadlineRedsT_cpa_eq pqCanonWitnessSetup pqCanonWitnessBudgetB (by decide) (2 ^ 130))⟩

end Witnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaSimClose
