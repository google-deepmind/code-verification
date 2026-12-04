/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim
import Computational.Proofs.WordRAM.Compile.StatefulChal

/-!
# Cap-Free & Headline `GuardedQueriesWithin`, `KernelSim1`, & `CanonDom1` (`AuthCkSimKernel`, `#17`)

Untrusted proof module (`std3` axioms only). Proves both the `(ParamAuthSide, AuCkDynReachG)`
cap-free theorems (`auCk_wireRedR_guarded_of_side`, `auCk_kernel_of_side`, `auCk_dom_of_side`,
with zero `n ≤ ramWireMax` hypothesis) and their `UnboundedAuthSide` specializations
(`auCk_wireRedR_guarded`, `auCk_kernel`, `auCk_dom`).
-/

public section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimKernel

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMMacros ShortAnsAt)
open _root_.ReductionDsl (CostedReduction GameCodec Iface Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes QueryBudget Setup authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCk1KeyKindProgH
  prfCkKindFinishC prfCkKindHandleC prfCkKindInitC)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR pqAuthPrimWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim1Aux pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds isGameKind0B
  isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuCkNatRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded CkInHonest
  UnboundedAuthSide authNIO isGameKind isQueryBoundP_mono_pred pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuCkShortDom0 ParamAuthSide
  UnboundedAuthSide.toParam)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a (AuCkReach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 (canonAuCk_finish_ok
  canonAuCk_handle_ok canonAuCk_init_qfit_reach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (authGame_kind_Zero_or_One
  compQFit_mono_ans_dom gsupp_mono_ans kernel_eq_phasesR_reach2 wireRedR_queriesWithin_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore (AuCkDynReachG AuCkShortDom auCkAns
  auCkDelta0 auCkDelta1 auCkDeltaInit auCkDynReach_of auCkHm auCk_fin_core auCk_init_core
  auCk_step_core)

attribute [local irreducible] prfCkKindInitC prfCkKindHandleC prfCkKindFinishC

private theorem auCkShortDom0_imp (g : AuthPTag) (x : g.dom.denote) (h : AuCkShortDom0 g x) :
    AuCkShortDom g x := by
  rcases g with t | t <;> cases t <;> exact h

private theorem advGameBounded_to_kindBounds {S : Setup} {b : QueryBudget} {q_cap : ℕ}
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) q_cap oa) :
    OracleComp.IsQueryBoundP oa (fun q => q.isRight = true) b.q_total ∧
    OracleComp.IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0) ∧
    OracleComp.IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1) ∧
    AllGameQueries (fun t => ((authGame S).encQ t).length ≤ q_cap) oa := by
  refine ⟨hAdv.1, ?_, ?_, hAdv.2.2⟩
  · exact isQueryBoundP_mono_pred oa
      (fun q hq => by rcases q with _ | t <;> [cases hq; exact hq])
      (hAdv.2.1 0)
  · refine isQueryBoundP_mono_pred oa (fun q hq => ?_) (hAdv.2.1 1)
    rcases q with _ | t
    · cases hq
    · simp only [isGameKindNonzeroB, decide_eq_true_eq] at hq
      have hk1 := ((authGame_kind_Zero_or_One S t).2.mp hq).1
      simp [isGameKind, hk1]

private theorem ckInHonest_encode_and_len {S : Setup} {n : ℕ} {a0 c0 : Bytes}
    (hHon : CkInHonest (a0, c0)) :
    ((ckWire (authGame S)).cIn.encode (a0, c0)).length ≤ authNIO n ∧
      (a0.length ≤ 2 ^ 20 ∧ c0.length ≤ 2 ^ 20) := by
  have henc : (ckWire (authGame S)).cIn.encode (a0, c0) =
      BitCodec.encode a0 ++ BitCodec.encode c0 := rfl
  have h1 := bytes_encode_length a0
  have h2 := bytes_encode_length c0
  have ha0 : a0.length ≤ 32 := hHon.1
  have hc0 : c0.length ≤ 32 := hHon.2
  refine ⟨?_, by omega, by omega⟩
  rw [henc, List.length_append]
  unfold authNIO
  omega

theorem auCk_wireRedR_guarded_of_side (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : ParamAuthSide S b w n) (D : AuCkDynReachG S b q_cap hSide) (x : Bytes × Bytes)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) q_cap oa) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).pairCodec
    GuardedQueriesWithin (kiPrJ w hw0)
      (fun g x' y =>
        ShortAnsAt (wireSpec (kiPrJ w hw0))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x'⟩ y ∧
          auCkAns w hw0 g x' y)
      AuCkShortDom (fun _ => 0) 0
      (wireRedR (canonAuCkR S b w hw0) (fun _ => oa) x) := by
  intro hw0
  letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).domCodec
  letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).pairCodec
  obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
  let AnsS : AnsPred (kiPrJ w hw0) := fun g x' y =>
    ShortAnsAt (wireSpec (kiPrJ w hw0))
      (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x'⟩ y ∧
      auCkAns w hw0 g x' y
  exact wireRedR_queriesWithin_reach2 (I := kiPrJ w hw0) AnsS AuCkShortDom
    (canonAuCkR S b w hw0) (authGame S) (fun t => ((authGame S).encQ t).length ≤ q_cap)
    (fun c0 c1 s => AuCkReach S b q_cap (c0 + c1) s) x b.q_total
    (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => (canonAuCk_init_qfit_reach hSide x).2 q_cap v
      (gsupp_mono_ans (I := kiPrJ w hw0) (fun _ _ _ h => h.2) _ hv))
    (fun c0 c1 s t hklt _ _ _ _ ht hR v hv => by
      have hv' := gsupp_mono_ans (I := kiPrJ w hw0) (fun _ _ _ h => h.2) _ hv
      have h1 := ((canonAuCk_handle_ok hSide D.hqn hklt hR t ht).2.2.1 v hv').2.1
      have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
          (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by
        split_ifs <;> omega
      rwa [heq])
    ((canonAuCk_init_qfit_reach hSide x).1 AnsS AuCkShortDom)
    (fun c0 c1 t s hklt _ _ _ _ ht hR =>
      compQFit_mono_ans_dom (I := kiPrJ w hw0) (fun _ _ _ h => h) auCkShortDom0_imp
        (canonAuCkR S b w hw0).handle _
        (((canonAuCk_handle_ok hSide D.hqn hklt hR t ht).2.2.2 D.hq20).2))
    (fun _ _ s bv _ _ _ hR =>
      compQFit_mono_ans_dom (I := kiPrJ w hw0) (fun _ _ _ h => h) auCkShortDom0_imp
        (canonAuCkR S b w hw0).finish _
        (((canonAuCk_finish_ok hSide D.hqn hR bv).2.2 D.hq20).2))
    oa hQ hQ0 hQ1 hFit

theorem auCk_wireRedR_guarded (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (x : Bytes × Bytes)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).pairCodec
    GuardedQueriesWithin (kiPrJ w hw0)
      (fun g x' y =>
        ShortAnsAt (wireSpec (kiPrJ w hw0))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x'⟩ y ∧
          auCkAns w hw0 g x' y)
      AuCkShortDom (fun _ => 0) 0
      (wireRedR (canonAuCkR S b w hw0) (fun _ => oa) x) :=
  auCk_wireRedR_guarded_of_side S b (UnboundedAuthSide.toParam hs) (auCkDynReach_of hs) x hAdv

theorem auCk_kernel_of_side (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : ParamAuthSide S b w n) (D : AuCkDynReachG S b q_cap hSide)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit q_cap A.1.run)
    (a0 c0 : Bytes) (hHon : CkInHonest (a0, c0)) :
    KernelSim1 (pqAuthPrimWireSecW tightWidths)
      (pqBaseSampFn w (by have := hSide.1.1; omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
      (ckWire (authGame S))
      (canonAuthHeadlineReds S b w n).ck w b.q_total A.1.run (a0, c0) := by
  have hw64 : 64 ≤ w := hSide.1.1
  have hw0 : 0 < w := by omega
  let B_ws := pqAuthPrimWireSecW tightWidths
  let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec
  letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  rw [canonAuthHeadlineReds_of_ge64 S b hw64 n]
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  obtain ⟨hx_enc, hx20⟩ := ckInHonest_encode_and_len (S := S) (n := n) hHon
  let nIO := authNIO n
  let R := canonAuCkR S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuCkNatRC S b hw64 n F
  let ws := (ckWire (authGame S)).withBridge (wireBridgeT (kiPrJ w hw0))
  have hws_game : ws.game = authGame S := rfl
  unfold KernelSim1 KernelSim1Aux
  exact kernel_eq_phasesR_reach2 R w RAMMacros.none sEnc (auCkAns w hw0)
    (fun t => ((authGame S).encQ t).length ≤ q_cap)
    (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.init R.init)
    (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.step R.handle)
    (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.fin R.finish)
    (phaseFuel 35 rc.init R.init)
    (phaseFuel 35 rc.step R.handle)
    (phaseFuel 35 rc.fin R.finish)
    F.ckKs ws
    (fun c0 c1 snap s => NatInv2Kind w sEnc (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n)
      (auCkDelta0 S b n) (auCkDelta1 S b n) c0 c1 (auCkHm S b n) R.σ snap s)
    (fun c0 c1 s => AuCkReach S b q_cap (c0 + c1) s)
    (a0, c0) b.q_total (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => (canonAuCk_init_qfit_reach hSide (a0, c0)).2 q_cap v hv)
    (fun c0 c1 s t hklt _ _ _ _ ht hR v hv => by
      have h1 := ((canonAuCk_handle_ok hSide D.hqn hklt hR t ht).2.2.1 v hv).2.1
      have heq : (c0 + if ws.game.kind t = 0 then 1 else 0) +
          (c1 + if ws.game.kind t = 0 then 0 else 1) = c0 + c1 + 1 := by
        split_ifs <;> omega
      rwa [heq])
    (auCk_init_core hSide (a0, c0) hx_enc hx20).1
    (fun c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hInv hR => by
      rw [hws_game] at hk0 hk1 ⊢
      exact (auCk_step_core hSide D snap s t hc0 hc1 hklt hk0 hk1 ht hInv hR).1)
    (fun c0 c1 snap s bv hc0 hc1 hsum hInv hR =>
      (auCk_fin_core hSide D snap s bv hc0 hc1 hsum hInv hR).1)
    (fun _ => A.1.run)
    (fun _ => hQ) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hFit)
    (implA (kiPrJ w hw0) (auCkAns w hw0))
    (answersIn_implA (auCkAns w hw0))

theorem auCk_kernel (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (a0 c0 : Bytes) (hHon : CkInHonest (a0, c0)) :
    KernelSim1 (pqAuthPrimWireSecW tightWidths)
      (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
      (ckWire (authGame S))
      (canonAuthHeadlineReds S b w n).ck w b.q_total A.1.run (a0, c0) :=
  auCk_kernel_of_side S b (UnboundedAuthSide.toParam hs) (auCkDynReach_of hs) A hFit a0 c0 hHon

private theorem canonDom1_of_eq_reSampR {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {T : OracleSpec.{0, 0} ιT} {I J : Iface pqAtomicSig T}
    (f : SampFn I) (hJ : J = reSampI I f)
    (Ans' : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (R : CostedReduction pqAtomicOps J G Cd rIn .unit .bool out)
    (hR : HEq R (reSampR f Rd))
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (AnsJ : AnsPred J) (hAJ : HEq AnsJ (Ans' : AnsPred (reSampI I f)))
    (QJ : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (hQJ : HEq QJ (Q_dom : ∀ g : (reSampI I f).Tag, ((reSampI I f).dom g).denote → Prop))
    (hgw : GuardedQueriesWithin J AnsJ QJ (fun _ => 0) 0 (wireRedR R (fun _ => oa) x)) :
    CanonDom1 f Ans' Q_dom Rd oa x := by
  subst hJ; cases hR; cases hAJ; cases hQJ; exact ⟨hgw⟩

theorem auCk_dom_of_side (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : ParamAuthSide S b w n) (D : AuCkDynReachG S b q_cap hSide)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit q_cap A.1.run)
    (a0 c0 : Bytes) (_hHon : CkInHonest (a0, c0)) :
    CanonDom1 (pqBaseSampFn w (by have := hSide.1.1; omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) A.1.run (a0, c0) := by
  have hw0 : 0 < w := by have := hSide.1.1; omega
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  let Ans0 : AnsPred pqAuthPrimIface :=
    nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
  refine canonDom1_of_eq_reSampR (pqBaseSampFn w hw0) rfl Ans0
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
    (canonAuCkR S b w hw0) HEq.rfl A.1.run (a0, c0)
    (auCkAns w hw0) (heq_of_eq (nativeAnsAG_reSamp_eq pqAuthPrimAnsBridge
      (pqBaseSampFn w hw0) (auAuthPrimCapG authAnsCap)))
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) HEq.rfl ?_
  exact wireRedR_queriesWithin_reach2 (I := kiPrJ w hw0) (auCkAns w hw0)
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonAuCkR S b w hw0) (authGame S) (fun t => ((authGame S).encQ t).length ≤ q_cap)
    (fun c0 c1 s => AuCkReach S b q_cap (c0 + c1) s) (a0, c0) b.q_total
    (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => (canonAuCk_init_qfit_reach hSide (a0, c0)).2 q_cap v hv)
    (fun c0 c1 s t hklt _ _ _ _ ht hR v hv => by
      have h1 := ((canonAuCk_handle_ok hSide D.hqn hklt hR t ht).2.2.1 v hv).2.1
      have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
          (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by
        split_ifs <;> omega
      rwa [heq])
    ((canonAuCk_init_qfit_reach hSide (a0, c0)).1 (auCkAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)))
    (fun c0 c1 t s hklt _ _ _ _ ht hR =>
      ((canonAuCk_handle_ok hSide D.hqn hklt hR t ht).2.2.2 D.hq20).1)
    (fun _ _ s bv _ _ _ hR =>
      ((canonAuCk_finish_ok hSide D.hqn hR bv).2.2 D.hq20).1)
    A.1.run hQ hQ0 hQ1 hFit

theorem auCk_dom (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (a0 c0 : Bytes) (hHon : CkInHonest (a0, c0)) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) A.1.run (a0, c0) :=
  auCk_dom_of_side S b (UnboundedAuthSide.toParam hs) (auCkDynReach_of hs) A hFit a0 c0 hHon

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimKernel
