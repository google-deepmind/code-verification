/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge

/-!
# `#10 PQ-AU-RES-int` (`AuthIntCH S`, `AuthIntQC S`) Reachability-to-Headline Bridge (`AuthIntResBridge`)

Untrusted proof module (`std3` axioms only; zero `sorry`/`admit`/`axiom`/`native_decide`; zero
`maxHeartbeats` overrides).

Connects `PqCanonAuthIntSim`'s 2-kind compiler/simulation exports (`auInt_kernel`,
`auInt_dom_shortDom_of`, `auIntPhaseFacts`, `auInt_{init,step,fin}_touched_*`, `auInt_step_qfit_of`)
with `AuthMkIntRes`'s conjoined-guard (`ShortAnsAt ∧ Ans`) phase halting, honest-run, and
`evalKernel` query-cap bridges to export:

1. **`authIntQC_of_reach`**: closes `AuthIntQC S` (`queryCaps`) directly from
   `D : ∀ b w n hs, AuHmDynReach S b hs`.
2. **`authIntCH_of_reach`**: closes `AuthIntCH S` (`chain_halts` + `honestResp`) directly from
   `D : ∀ b w n hs, AuHmDynReach S b hs` and `H : ∀ b w n hs, AuHmHonestReach S b hs (D b w n hs)`,
   splitting worst-case `Good_wc` (`handleChainHaltsByKind_of_inv`) from honest-run `Good_hon`
   (`P.Inv ∧ P.Reach ∧ H.HonestSt` along `supportHonest IntAnsHonest`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthIntResBridge

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot ShortAnsAt evalRAMPhase stepFuel)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup prfHmacSpec primSpec)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame intWire)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuHmR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (IntAnsHonest
  RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMHandleLoopHonestResp RAMPhaseHaltsAt
  UnboundedAuthSide UnitInHonest authNIO pqChalAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (handleChainHaltsByKind_of_inv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthIntCH AuthIntQC
  canonAuthHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuHmShortDom
  auHm_shortAnsAt_to_nativeAnsAG authIntQC_of_kernelSim canonAuHmR_finish_compQFit
  canonAuHmR_finish_queries_le canonAuHmR_handle_kind1_guarded canonAuHmR_handle_queries_le
  canonAuHmR_init_queries_zero evalRAMPhase_honest_of_phaseOKG_short_wireIso
  guardedQueriesWithin_mono guardedQueriesWithin_of_queries_zero intAnsHonest_shortAnsAt
  ramPhaseHaltsAt_of_phaseOKG_short_wireIso ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out
  unitInHonest_int_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuHmDynReach AuHmHonestReach
  auHmAns auIntPhaseFacts auInt_dom_shortDom_of auInt_fin_touched_and_decode auInt_init_touched_lt
  auInt_kernel auInt_step_out_canon auInt_step_qfit_of auInt_step_touched_and_canon canonAuHmTrans)

attribute [local irreducible] GuardedQueriesWithin

private theorem auHmShortDom_of_sim (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (h : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim.AuHmShortDom g x) :
    AuHmShortDom g x := by
  rcases g with t | _
  · rcases t with _ | t0
    · exact h
    · cases t0 <;> exact h
  · exact h

private theorem guardedQueriesWithin_of_compQFit_le {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) {Q_cap : ℕ}
    {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap)
    (hfit : compQFit A Q cm ρ) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  guardedQueriesWithin_mono A Q (fun _ => 1) _ hle
    (wireEval_queriesWithin A Q (fun _ => 1) (fun _ => 0) cm ρ hfit)

private theorem rem_step_bounds {S : Setup} (b : QueryBudget) {k : ℕ} {rem : Fin 2 → ℕ}
    {t : AuthQuery S} {kk : Fin 2} (hk : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (hsum : (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + (k + 1) ≤ b.q_total) :
    let c0 := authKindCounts b 0 - rem 0
    let c1 := authKindCounts b 1 - rem 1
    c0 + c1 < b.q_total ∧
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) ∧
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) := by
  rcases kk with ⟨_ | _ | kk', hkk⟩
  · have hk0 : (authGame S).kind t = 0 := hk
    have hr0_pos : 0 < rem 0 := hrem
    exact ⟨by omega, fun _ => by omega, fun hne => False.elim (hne hk0)⟩
  · have hk1 : (authGame S).kind t = 1 := hk
    have hr1_pos : 0 < rem 1 := hrem
    exact ⟨by omega, fun h0 => by omega, fun _ => by omega⟩
  · exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 kk') hkk)

/-- **`#10 PQ-AU-RES-int` (`AuthIntQC S`) closer from `AuHmDynReach`.** -/
theorem authIntQC_of_reach (S : Setup)
    (D : ∀ (b : QueryBudget) (w n : ℕ) (hs : UnboundedAuthSide S b w n), AuHmDynReach S b hs) :
    AuthIntQC S :=
  authIntQC_of_kernelSim S
    (fun b w n hs A hFit => auInt_kernel S b hs (D b w n hs) A hFit)
    (fun b w n hs oa hAdv _ =>
      auInt_dom_shortDom_of S b hs (D b w n hs) AuHmShortDom auHmShortDom_of_sim oa hAdv)

set_option linter.style.haveILetI false in
private abbrev auHmPA (w : ℕ) (hw0 : 0 < w) : AnsPred (auHmJ w hw0) :=
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  fun g x y =>
    ShortAnsAt (wireSpec (auHmJ w hw0))
      (pqChalAnsBudget ∘ (auHmWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auHmAns w hw0 g x y

set_option linter.style.haveILetI false in
private theorem auInt_hGQ_init (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (u : Unit) :
    GuardedQueriesWithin (auHmJ w hw0) (auHmPA w hw0) AuHmShortDom (fun _ => 1)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval (canonAuHmR S b w hw0).init (.cons u .nil)) := by
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  exact guardedQueriesWithin_of_queries_zero (auHmPA w hw0) AuHmShortDom
    (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (canonAuHmR S b w hw0).init (.cons u .nil)
    (canonAuHmR_init_queries_zero S b w hw0)

set_option linter.style.haveILetI false in
private theorem auInt_hGQ_fin (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (s : (canonAuHmR S b w hw0).σ.denote) (bv : Bool) :
    GuardedQueriesWithin (auHmJ w hw0) (auHmPA w hw0) AuHmShortDom (fun _ => 1)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval (canonAuHmR S b w hw0).finish (.cons s (.cons bv .nil))) := by
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  exact guardedQueriesWithin_of_compQFit_le (I₁ := auHmJ w hw0) (auHmPA w hw0) AuHmShortDom
    (canonAuHmR S b w hw0).finish (.cons s (.cons bv .nil))
    (canonAuHmR_finish_queries_le S b w hw0)
    (canonAuHmR_finish_compQFit S b w hw0 (auHmPA w hw0) (.cons s (.cons bv .nil)))

set_option linter.style.haveILetI false in
private theorem auInt_hGQ_step (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (Dm : AuHmDynReach S b hs)
    (k : ℕ) (rem : Fin 2 → ℕ)
    (s : (canonAuHmR S b w (by have := hs.1.1; omega)).σ.denote)
    (t : AuthQuery S) (kk : Fin 2)
    (hk : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hlen : ((authGame S).encQ t).length ≤ n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    (auIntPhaseFacts S b hs Dm).Reach (k + 1) rem s →
    GuardedQueriesWithin (auHmJ w hw0) (auHmPA w hw0) AuHmShortDom (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)
      (wireEval (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  dsimp only
  intro hRc
  rcases kk with ⟨_ | _ | kk', hkk⟩
  · exact guardedQueriesWithin_of_compQFit_le (I₁ := auHmJ w hw0) (auHmPA w hw0) AuHmShortDom
      (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))
      (canonAuHmR_handle_queries_le S b (b.q_ro + b.q_roRoot) w hw0)
      (auInt_step_qfit_of S b hs Dm AuHmShortDom auHmShortDom_of_sim k rem s t 0 hk hrem hlen hRc)
  · exact canonAuHmR_handle_kind1_guarded S b w hw0 (auHmPA w hw0) AuHmShortDom
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) s t hk
  · exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 kk') hkk)

set_option linter.style.haveILetI false in
private theorem auInt_init_halts (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (Dm : AuHmDynReach S b hs)
    (u : Unit) (hu : ((intWire (authGame S)).cIn.encode u).length ≤ authNIO n) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs Dm
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    RAMPhaseHaltsAt (primSpec + prfHmacSpec) w RAMMacros.none
      (canonAuHmTrans S b hw64 n).initP (canonAuHmTrans S b hw64 n).tInit
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) Sp pqChalAnsBudget
      (fun outBits snap₀ =>
        (∀ a ∈ snap₀.touched, a < Sp) ∧
        (∃ a tail, (intWire (authGame S)).cAIn.decode outBits = some (a, tail)) ∧
        ((∀ a ∈ snap₀.touched, a < Sp) ∧ armGood P.Inv P.Reach b.q_total (authKindCounts b) snap₀))
      (RAMSnapshot.empty numRegs) ((intWire (authGame S)).cIn.encode u) := by
  let hw64 : 64 ≤ w := hs.1.1
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  let P := auIntPhaseFacts S b hs Dm
  exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso (auHmWS w hw0).wireIso w RAMMacros.none sEnc
    (auHmAns w hw0) AuHmShortDom (canonAuHmTrans S b hw64 n).initP
    (canonAuHmTrans S b hw64 n).tInit (pqCanonQFix S b (b.q_ro + b.q_roRoot))
    (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget
    (RAMSnapshot.empty numRegs) ((intWire (authGame S)).cIn.encode u)
    (canonAuHmR S b w hw0).init (.cons u .nil) id _ _
    (P.init u hu) (auHm_shortAnsAt_to_nativeAnsAG w hw0) (auInt_hGQ_init S b w hw0 u)
    (fun ho => auInt_init_touched_lt S b hs Dm u ho)
    (fun out _ v ht _ hvg hrel =>
      ⟨ht, ⟨(), out, rfl⟩, ht, v.2, hrel.2, P.reachInit u hu v hvg⟩)

set_option linter.style.haveILetI false in
private theorem auInt_fin_halts (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (Dm : AuHmDynReach S b hs)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs Dm
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ((∀ a ∈ snap.touched, a < Sp) ∧ armGood P.Inv P.Reach k rem snap) →
    ∀ (bv : Bool), ((intWire (authGame S)).cAOut.encode bv).length ≤ n →
    RAMPhaseHaltsAt (primSpec + prfHmacSpec) w RAMMacros.none
      (canonAuHmTrans S b hw64 n).finishP (canonAuHmTrans S b hw64 n).tFin
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) Sp pqChalAnsBudget
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < Sp) ∧
        (∃ out tail, (intWire (authGame S)).cOut.decode outBits = some (out, tail)))
      snap ((intWire (authGame S)).cAOut.encode bv) := by
  let hw64 : 64 ≤ w := hs.1.1
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  let P := auIntPhaseFacts S b hs Dm
  dsimp only
  rintro ⟨hT, s, hI, hRc⟩ bv hbv
  exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (auHmWS w hw0).wireIso w RAMMacros.none sEnc
    (auHmAns w hw0) AuHmShortDom (canonAuHmTrans S b hw64 n).finishP
    (canonAuHmTrans S b hw64 n).tFin (pqCanonQFix S b (b.q_ro + b.q_roRoot))
    (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget
    snap ((intWire (authGame S)).cAOut.encode bv)
    (canonAuHmR S b w hw0).finish (.cons s (.cons bv .nil)) id _
    (fun out => ∃ o' tail, (intWire (authGame S)).cOut.decode out = some (o', tail)) _
    (P.fin k rem snap s bv hbv hI hRc) (auHm_shortAnsAt_to_nativeAnsAG w hw0)
    (auInt_hGQ_fin S b w hw0 s bv)
    (fun ho => auInt_fin_touched_and_decode S b hs Dm k rem snap s bv hbv hI hRc hT ho)
    (fun _ _ _ ht hDec _ _ _ => ⟨ht, hDec⟩)

set_option linter.style.haveILetI false in
private theorem auInt_step_halts (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (Dm : AuHmDynReach S b hs)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs Dm
    let Rint := canonAuHmTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ((∀ a ∈ snap.touched, a < Sp) ∧ armGood P.Inv P.Reach (k + 1) rem snap) →
    ∀ (t : AuthQuery S) (kk : Fin 2),
      (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
    RAMPhaseHaltsAt (primSpec + prfHmacSpec) w RAMMacros.none
      Rint.handleP (stepFuel w Rint.tStep Rint.tStepK (authGame S) t)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) Sp pqChalAnsBudget
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < Sp) ∧
        outBits = BitCodec.encode ((authGame S).decR t outBits) ∧
        ((∀ a ∈ snap'.touched, a < Sp) ∧
          armGood P.Inv P.Reach k (Function.update rem kk (rem kk - 1)) snap'))
      snap ((authGame S).encQ t) := by
  let hw64 : 64 ≤ w := hs.1.1
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  let P := auIntPhaseFacts S b hs Dm
  let Rint := canonAuHmTrans S b hw64 n
  dsimp only
  rintro ⟨hT, s, hI, hRc⟩ t kk hk hrem hlen
  exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (auHmWS w hw0).wireIso w RAMMacros.none sEnc
    (auHmAns w hw0) AuHmShortDom Rint.handleP (stepFuel w Rint.tStep Rint.tStepK (authGame S) t)
    (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)
    (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget snap ((authGame S).encQ t)
    (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
    (fun out => out = BitCodec.encode ((authGame S).decR t out)) _
    (P.step k rem snap s t kk hk hrem hlen hI hRc)
    (auHm_shortAnsAt_to_nativeAnsAG w hw0)
    (auInt_hGQ_step S b hs Dm k rem s t kk hk hrem hlen hRc)
    (fun ho => auInt_step_touched_and_canon S b hs Dm k rem snap s t kk hk hrem hlen hI hRc hT ho)
    (fun _ _ v ht hCanon _ hvg hrel =>
      ⟨ht, hCanon, ht, v.2, hrel.2, P.reachStep k rem s t kk hk hrem hlen hRc v hvg⟩)

set_option linter.style.haveILetI false in
private theorem auInt_chain_halts (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (Dm : AuHmDynReach S b hs) :
    RAMHandleChainHaltsByKind (intWire (authGame S)) (canonAuHmTrans S b hs.1.1 n) w RAMMacros.none
      2 b.q_total (authKindCounts b) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQKind S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) n
      (authNIO n) (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget := by
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  exact handleChainHaltsByKind_of_inv (intWire (authGame S)) (canonAuHmTrans S b hs.1.1 n) w
    RAMMacros.none 2 b.q_total (authKindCounts b)
    (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
    (pqCanonQFix S b (b.q_ro + b.q_roRoot)) n (authNIO n)
    (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget
    (fun k rem snap =>
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
        armGood (auIntPhaseFacts S b hs Dm).Inv (auIntPhaseFacts S b hs Dm).Reach k rem snap)
    (auInt_init_halts S b hs Dm)
    (auInt_fin_halts S b hs Dm)
    (auInt_step_halts S b hs Dm)

set_option linter.style.haveILetI false in
private theorem auInt_honest_step (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (Dm : AuHmDynReach S b hs) (Hm : AuHmHonestReach S b hs Dm)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs Dm
    (∃ s, P.Inv (k + 1) rem snap s ∧ P.Reach (k + 1) rem s ∧ Hm.HonestSt s) →
    ∀ (t : AuthQuery S) (kk : Fin 2),
      (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
    ∀ (p : List Bool × RAMSnapshot numRegs),
      p ∈ supportHonest IntAnsHonest
        (evalRAMPhase (spec := primSpec + prfHmacSpec) w RAMMacros.none
          (canonAuHmTrans S b hs.1.1 n).handleP
          (stepFuel w (canonAuHmTrans S b hs.1.1 n).tStep (canonAuHmTrans S b hs.1.1 n).tStepK
            (authGame S) t)
          snap ((authGame S).encQ t)) →
    p.1 = BitCodec.encode ((authGame S).decR t p.1) ∧
    p.1.length ≤ n ∧
    (∃ s', P.Inv k (Function.update rem kk (rem kk - 1)) p.2 s' ∧
      P.Reach k (Function.update rem kk (rem kk - 1)) s' ∧ Hm.HonestSt s') := by
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  let P := auIntPhaseFacts S b hs Dm
  let Rint := canonAuHmTrans S b hs.1.1 n
  dsimp only
  rintro ⟨s, hI, hRc, hHon⟩ t kk hk hrem hlen p hp
  have ⟨hr0, hr1, hsum, hR2⟩ := hRc
  obtain ⟨hlt, hk0, hk1⟩ := rem_step_bounds b hk hrem hr0 hr1 hsum
  exact evalRAMPhase_honest_of_phaseOKG_short_wireIso (auHmWS w hw0).wireIso w RAMMacros.none sEnc
    (auHmAns w hw0) AuHmShortDom Rint.handleP
    (stepFuel w Rint.tStep Rint.tStepK (authGame S) t)
    (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) pqChalAnsBudget IntAnsHonest
    snap ((authGame S).encQ t)
    (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
    (fun out => out = BitCodec.encode ((authGame S).decR t out))
    (fun out snap' => out = BitCodec.encode ((authGame S).decR t out) ∧ out.length ≤ n ∧
      (∃ s', P.Inv k (Function.update rem kk (rem kk - 1)) snap' s' ∧
        P.Reach k (Function.update rem kk (rem kk - 1)) s' ∧ Hm.HonestSt s'))
    (P.step k rem snap s t kk hk hrem hlen hI hRc)
    intAnsHonest_shortAnsAt (auHm_shortAnsAt_to_nativeAnsAG w hw0)
    (auInt_hGQ_step S b hs Dm k rem s t kk hk hrem hlen hRc)
    (fun ho => auInt_step_out_canon S b hs Dm k rem snap s t kk hk hrem hlen hI hRc ho)
    (fun out _ v hCanon hvW hvg hrel => by
      obtain ⟨hlenR, hHon'⟩ :=
        Hm.honStep (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hR2 hHon v hvW
      have hDec : (authGame S).decR t out = (authCodec S).rdec t v.1 := hrel.1
      exact ⟨hCanon, by rw [hCanon, hDec]; exact hlenR,
        v.2, hrel.2, P.reachStep k rem s t kk hk hrem hlen hRc v hvg, hHon'⟩)
    p hp

set_option linter.style.haveILetI false in
private theorem auInt_honest_init (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (Dm : AuHmDynReach S b hs) (Hm : AuHmHonestReach S b hs Dm)
    (u : Unit) (hu : UnitInHonest u)
    (p₀ : List Bool × RAMSnapshot numRegs)
    (hp₀ : p₀ ∈ supportHonest IntAnsHonest
      (evalRAMPhase (spec := primSpec + prfHmacSpec) w RAMMacros.none
        (canonAuHmTrans S b hs.1.1 n).initP (canonAuHmTrans S b hs.1.1 n).tInit
        (RAMSnapshot.empty numRegs) ((intWire (authGame S)).cIn.encode u))) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs Dm
    ∃ s, P.Inv b.q_total (authKindCounts b) p₀.2 s ∧
      P.Reach b.q_total (authKindCounts b) s ∧ Hm.HonestSt s := by
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  let P := auIntPhaseFacts S b hs Dm
  cases u
  have huFit := unitInHonest_int_fit S n () hu
  exact evalRAMPhase_honest_of_phaseOKG_short_wireIso (auHmWS w hw0).wireIso w RAMMacros.none sEnc
    (auHmAns w hw0) AuHmShortDom (canonAuHmTrans S b hs.1.1 n).initP
    (canonAuHmTrans S b hs.1.1 n).tInit (pqCanonQFix S b (b.q_ro + b.q_roRoot))
    pqChalAnsBudget IntAnsHonest
    (RAMSnapshot.empty numRegs) ((intWire (authGame S)).cIn.encode ())
    (canonAuHmR S b w hw0).init (.cons () .nil) id _
    (fun _ => True)
    (fun _ snap₀ => ∃ s, P.Inv b.q_total (authKindCounts b) snap₀ s ∧
      P.Reach b.q_total (authKindCounts b) s ∧ Hm.HonestSt s)
    (P.init () huFit)
    intAnsHonest_shortAnsAt (auHm_shortAnsAt_to_nativeAnsAG w hw0)
    (auInt_hGQ_init S b w hw0 ())
    (fun _ => trivial)
    (fun _ _ v _ hvW hvg hrel =>
      ⟨v.2, hrel.2, P.reachInit () huFit v hvg, Hm.honInit v hvW⟩)
    p₀ hp₀

set_option linter.style.haveILetI false in
private theorem auInt_honestResp (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (Dm : AuHmDynReach S b hs) (Hm : AuHmHonestReach S b hs Dm) :
    RAMHandleChainHonestResp (intWire (authGame S)) (canonAuHmTrans S b hs.1.1 n) w RAMMacros.none
      2 b.q_total (authKindCounts b) n UnitInHonest IntAnsHonest := by
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  let P := auIntPhaseFacts S b hs Dm
  have hLoop : ∀ k rem snap,
      (∃ s, P.Inv k rem snap s ∧ P.Reach k rem s ∧ Hm.HonestSt s) →
      RAMHandleLoopHonestResp (intWire (authGame S)) (canonAuHmTrans S b hs.1.1 n) w
        RAMMacros.none 2 n IntAnsHonest k rem snap := by
    intro k
    induction k with
    | zero => intro _ _ _; trivial
    | succ k ih =>
        intro rem snap hG t kk hk hrem hlen p hp
        obtain ⟨hcan, hlenR, hG'⟩ :=
          auInt_honest_step S b hs Dm Hm k rem snap hG t kk hk hrem hlen p hp
        exact ⟨hcan, hlenR, ih _ _ hG'⟩
  exact fun u hu p₀ hp₀ =>
    hLoop b.q_total (authKindCounts b) p₀.2 (auInt_honest_init S b hs Dm Hm u hu p₀ hp₀)

/-- **`#10 PQ-AU-RES-int` (`AuthIntCH S`) closer from `(AuHmDynReach, AuHmHonestReach)`.** -/
theorem authIntCH_of_reach (S : Setup)
    (D : ∀ (b : QueryBudget) (w n : ℕ) (hs : UnboundedAuthSide S b w n), AuHmDynReach S b hs)
    (H : ∀ (b : QueryBudget) (w n : ℕ) (hs : UnboundedAuthSide S b w n),
      AuHmHonestReach S b hs (D b w n hs)) :
    AuthIntCH S where
  ok b w n hs := by
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n]
    exact ⟨auInt_chain_halts S b hs (D b w n hs),
      auInt_honestResp S b hs (D b w n hs) (H b w n hs)⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthIntResBridge
