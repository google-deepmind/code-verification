/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSimCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonest
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Compile.StatefulChal

/-!
# Top Leaf & `#8` Producer Closers for `Auth.msgk` (`PqCanonAuthMkSim`, `#18`)

Untrusted proof module (`std3` axioms only). Exports the four unconditional `#18` / `#8`
headline closers consumed by `CanonAuHeadlineClosed`:
`auMk_kernel`, `auMk_dom`, `authMkQC`, and `authMkCH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSim

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMCfg RAMMacros RAMSnapshot ShortAnsAt
  evalRAMPhase stepFuel)
open _root_.ReductionDsl (Comp CostedReduction Env GameCodec Iface Ops Sig Ty pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv QueryBudget Setup authSpec
  prfMsgKeysSpec primSpec)
open _root_.SignalPqxdh.Costed (authCodec pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame mkWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfMkKindFinishC prfMkKindHandleC prfMkKindInitC prfMsgKeys1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin compQFit
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkR pqPrfMkWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim1Aux pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (AuMkPhaseFacts auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds
  isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (kernel_eq_phasesR_reach2
  wireRedR_queriesWithin_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (handleChainHaltsByKind_of_inv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthMkCH AuthMkQC
  canonAuthHeadlineFuels canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuMkNatRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfMkCapG nativeAnsAG pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded MkAnsHonest
  RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMHandleLoopHonestResp RAMPhaseHaltsAt
  UnboundedAuthSide UnitInHonest authNIO isGameKind isQueryBoundP_mono_pred pqChalAnsBudget
  supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval1 (AuMkShortDom
  UnboundedAuthSide.toParam)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a (AuMkReach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval5 (canonAuMk_finish_ok
  canonAuMk_handle_ok canonAuMk_init_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase (MkHonestSt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonest (mkHonestSt_init mkHonestSt_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (auMk_shortAnsAt_to_nativeAnsAG
  authMkQC_of_kernelSim canonAuMkR_finish_compQFit canonAuMkR_finish_queries_le
  canonAuMkR_handle_kind1_guarded canonAuMkR_handle_queries_le canonAuMkR_init_queries_zero
  evalRAMPhase_honest_of_phaseOKG_short_wireIso guardedQueriesWithin_mono
  guardedQueriesWithin_of_queries_zero mkAnsHonest_shortAnsAt
  ramPhaseHaltsAt_of_phaseOKG_short_wireIso ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out
  unitInHonest_mk_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSimBase (ge6_of_ge64 pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSimCore (auMkDelta0 auMkDelta1
  auMkDeltaInit auMkHm auMkShortAns auMk_fin_core auMk_init_core auMk_step_core
  authGame_kind_Zero_or_One canonAuMkTrans compQFit_mono_ans_dom gsupp_mono_ans)

attribute [local irreducible] prfMkKindInitC prfMkKindHandleC prfMkKindFinishC

/-! ## §1. `KernelSim1` & `CanonDom1` Closers (`auMk_kernel`, `auMk_dom`) -/

set_option linter.style.haveILetI false in
theorem auMk_kernel (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim1 (pqPrfMkWireSecW tightWidths)
      (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap))
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
      (mkWire (authGame S))
      (canonAuthHeadlineReds S b w n).msgk w b.q_total A.1.run () := by
  have hSide := UnboundedAuthSide.toParam hs
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  have hw6 : 6 ≤ w := ge6_of_ge64 hw64
  let B_ws := pqPrfMkWireSecW tightWidths; let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec; letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
  rw [canonAuthHeadlineReds_of_ge64 S b hw64 n]
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  let nIO := authNIO n; let R := canonAuMkR S b w hw0
  let F := canonAuthHeadlineFuels S b n; let rc := canonAuMkNatRC S b hw64 n F
  let ws := (mkWire (authGame S)).withBridge (wireBridgeT (auMkJ w hw6))
  have hws_game : ws.game = authGame S := rfl
  unfold KernelSim1 KernelSim1Aux
  exact kernel_eq_phasesR_reach2 R w RAMMacros.none sEnc (auMkAns w hw0)
    (fun t => ((authGame S).encQ t).length ≤ n)
    (compilePhase w (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) rc.init R.init)
    (compilePhase w (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) rc.step R.handle)
    (compilePhase w (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) rc.fin R.finish)
    (phaseFuel 35 rc.init R.init) (phaseFuel 35 rc.step R.handle) (phaseFuel 35 rc.fin R.finish)
    F.mkKs ws
    (fun c0 c1 snap s => NatInv2Kind w sEnc (pqCanonHB w nIO) (auMkDeltaInit S b w hw0 n)
      (auMkDelta0 S b n) (auMkDelta1 S b n) c0 c1 (auMkHm S b n) R.σ snap s)
    (fun c0 c1 s => AuMkReach S b n (c0 + c1) s)
    () b.q_total (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => (canonAuMk_init_ok hSide le_rfl ()).2.2 v hv)
    (fun c0 c1 s t hklt _ _ _ _ ht hR v hv => by
      have h1 := ((canonAuMk_handle_ok hSide le_rfl hklt hR t ht).2.1 v hv).2.1
      have heq : (c0 + if ws.game.kind t = 0 then 1 else 0) +
          (c1 + if ws.game.kind t = 0 then 0 else 1) = c0 + c1 + 1 := by split_ifs <;> omega
      rwa [heq])
    (auMk_init_core hs ()).1
    (fun c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hInv hR => by
      rw [hws_game] at hk0 hk1 ⊢
      exact (auMk_step_core hs snap s t hc0 hc1 hklt hk0 hk1 ht hInv hR).1)
    (fun c0 c1 snap s bv hc0 hc1 _ hInv hR => (auMk_fin_core hs snap s bv hc0 hc1 hInv hR).1)
    (fun _ => A.1.run) (fun _ => hQ) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hFit)
    (implA (auMkJ w hw6) (auMkAns w hw0)) (answersIn_implA (auMkAns w hw0))

private theorem canonDom1_auMk_gen {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (Ans' : AnsPred pqPrfMkIface) (AnsJ : AnsPred (auMkJ w (by have := hs.1.1; omega)))
    (hAJ : HEq AnsJ (Ans' : AnsPred (reSampI pqPrfMkIface
      (pqBaseSampFn w (by have := hs.1.1; omega)))))
    (hToAns : ∀ g x y, AnsJ g x y → auMkAns w (by have := hs.1.1; omega) g x y)
    (Q_dom : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop)
    (hStepQ : ∀ c0 c1 s t, c0 + c1 < b.q_total → ((authGame S).encQ t).length ≤ n →
      AuMkReach S b n (c0 + c1) s →
      compQFit (I := auMkJ w (by have := hs.1.1; omega)) AnsJ Q_dom
        (canonAuMkR S b w (by have := hs.1.1; omega)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hFinQ : ∀ c0 c1 s bv, AuMkReach S b n (c0 + c1) s →
      compQFit (I := auMkJ w (by have := hs.1.1; omega)) AnsJ Q_dom
        (canonAuMkR S b w (by have := hs.1.1; omega)).finish (.cons s (.cons bv .nil)))
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : OracleComp.IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : OracleComp.IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true)
      (authKindCounts b 0))
    (hQ1 : OracleComp.IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true)
      (authKindCounts b 1))
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega)) Ans' Q_dom
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) oa () := by
  have hSide := UnboundedAuthSide.toParam hs
  have hw0 : 0 < w := pos64 hs.1.1
  have hw6 : 6 ≤ w := ge6_of_ge64 hs.1.1
  have hJ : auMkJ w hw6 = reSampI pqPrfMkIface (pqBaseSampFn w hw0) := by
    change reSampI pqPrfMkIface (pqBaseSampFn w _) = _; congr 2
  have hR : HEq (canonAuMkR S b w hw0)
      (reSampR (pqBaseSampFn w hw0) (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))) := by
    rfl
  have hQJ : HEq (Q_dom : ∀ g : (auMkJ w hw6).Tag, ((auMkJ w hw6).dom g).denote → Prop)
      (Q_dom : ∀ g : (reSampI pqPrfMkIface (pqBaseSampFn w hw0)).Tag,
        ((reSampI pqPrfMkIface (pqBaseSampFn w hw0)).dom g).denote → Prop) := by
    cases hJ; rfl
  have hgw : GuardedQueriesWithin (auMkJ w hw6) AnsJ Q_dom (fun _ => 0) 0
      (wireRedR (canonAuMkR S b w hw0) (fun _ => oa) ()) :=
    wireRedR_queriesWithin_reach2 (I := auMkJ w hw6) AnsJ Q_dom (canonAuMkR S b w hw0) (authGame S)
      (fun t => ((authGame S).encQ t).length ≤ n) (fun c0 c1 s => AuMkReach S b n (c0 + c1) s) ()
      b.q_total (authKindCounts b 0) (authKindCounts b 1)
      (fun v hv => (canonAuMk_init_ok hSide le_rfl ()).2.2 v (gsupp_mono_ans hToAns _ hv))
      (fun c0 c1 s t hklt _ _ _ _ ht hRc v hv => by
        have h1 := ((canonAuMk_handle_ok hSide le_rfl hklt hRc t ht).2.1 v
          (gsupp_mono_ans hToAns _ hv)).2.1
        have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
            (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by split_ifs <;> omega
        rwa [heq])
      ((canonAuMk_init_ok hSide le_rfl ()).2.1 AnsJ Q_dom)
      (fun c0 c1 t s hklt _ _ _ _ ht hRc => hStepQ c0 c1 s t hklt ht hRc)
      (fun c0 c1 s bv _ _ _ hRc => hFinQ c0 c1 s bv hRc) oa hQ hQ0 hQ1 hFit
  have hCast : ∀ (J : Iface pqAtomicSig (_root_.SignalPqxdh.PrimBaseSpec +
        _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec))
      (hJ' : J = reSampI pqPrfMkIface (pqBaseSampFn w hw0))
      (R : CostedReduction pqAtomicOps J (authSpec S) (authCodec S) .unit .unit .bool .bool)
      (_ : HEq R (reSampR (pqBaseSampFn w hw0)
        (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))))
      (AJ : AnsPred J) (_ : HEq AJ (Ans' : AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w hw0))))
      (QJ : ∀ g : J.Tag, (J.dom g).denote → Prop)
      (_ : HEq QJ (Q_dom : ∀ g : (reSampI pqPrfMkIface (pqBaseSampFn w hw0)).Tag,
        ((reSampI pqPrfMkIface (pqBaseSampFn w hw0)).dom g).denote → Prop)),
      GuardedQueriesWithin J AJ QJ (fun _ => 0) 0 (wireRedR R (fun _ => oa) ()) →
      CanonDom1 (pqBaseSampFn w hw0) Ans' Q_dom
        (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) oa () := by
    intro J hJ' R hR' AJ hAJ' QJ hQJ' hg; cases hJ'; cases hR'; cases hAJ'; cases hQJ'; exact ⟨hg⟩
  exact hCast (auMkJ w hw6) hJ (canonAuMkR S b w hw0) hR AnsJ hAJ Q_dom hQJ hgw

theorem auMk_dom (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap))
      (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) A.1.run () := by
  have hSide := UnboundedAuthSide.toParam hs
  have hw0 : 0 < w := pos64 hs.1.1
  have hw6 : 6 ≤ w := ge6_of_ge64 hs.1.1
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  have hJ : auMkJ w hw6 = reSampI pqPrfMkIface (pqBaseSampFn w hw0) := by
    change reSampI pqPrfMkIface (pqBaseSampFn w _) = _; congr 2
  let A_prim : AnsPred pqPrfMkIface := nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap)
  have hAnsHeq : HEq (auMkAns w hw0)
      (A_prim : AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w hw0))) := by
    have h1 := nativeAnsAG_reSamp_eq pqPrfMkAnsBridge (pqBaseSampFn w hw0) (auPrfMkCapG authAnsCap)
    exact ((heq_of_eq h1).symm.trans (by cases hJ; rfl)).symm
  exact canonDom1_auMk_gen hs A_prim
    (auMkAns w hw0) hAnsHeq (fun _ _ _ h => h) (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (fun _ _ s t hklt ht hR => ((canonAuMk_handle_ok hSide le_rfl hklt hR t ht).2.2 hs.2.2.1).1)
    (fun _ _ s bv hR => ((canonAuMk_finish_ok hSide le_rfl hR bv).2 hs.2.2.1).1)
    A.1.run hQ hQ0 hQ1 hFit

/-! ## §2. `#8 PQ-AU-RES-mk` (`AuthMkQC S`, `AuthMkCH S`) Closers -/

private abbrev auMkShortDomR :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes.AuMkShortDom

private theorem auMkShortDom_to_res (g : pqPrfMkIface.Tag) (x : (pqPrfMkIface.dom g).denote)
    (h : AuMkShortDom g x) : auMkShortDomR g x := by
  rcases g with t | _
  · rcases t with _ | t0
    · exact h
    · cases t0 <;> exact h
  · exact h

set_option linter.style.haveILetI false in
theorem authMkQC (S : Setup) : AuthMkQC S :=
  authMkQC_of_kernelSim S
    (fun b _ _ hs A hFit => auMk_kernel S b hs A hFit)
    (fun b w n hs oa hAdv _ => by
      have hSide := UnboundedAuthSide.toParam hs
      have hw0 : 0 < w := pos64 hs.1.1
      have hw6 : 6 ≤ w := ge6_of_ge64 hs.1.1
      letI := (auMkWS w hw6).domCodec
      letI := (auMkWS w hw6).pairCodec
      let AnsPrim : AnsPred pqPrfMkIface := fun g x' y =>
        (∃ a : (primSpec + prfMsgKeysSpec).Range ((pqPrfMkWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget
            ((pqPrfMkWireSecW tightWidths).toQ g x') a ∧
          (pqPrfMkWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap) g x' y
      have hJ : auMkJ w hw6 = reSampI pqPrfMkIface (pqBaseSampFn w hw0) := by
        change reSampI pqPrfMkIface (pqBaseSampFn w _) = _; congr 2
      have hImp : ∀ g x y, AnsPrim g x y → auMkShortAns w hw0 hw6 g x y := by
        rintro g x y ⟨⟨a, ha, rfl⟩, hn⟩
        have heq := nativeAnsAG_reSamp_eq pqPrfMkAnsBridge (pqBaseSampFn w hw0)
          (auPrfMkCapG authAnsCap)
        exact ⟨(shortAnsAt_wireIso_iff (auMkWS w hw6).wireIso pqChalAnsBudget ⟨g, x⟩ a).mp ha,
          cast (congrFun (congrFun (congrFun heq.symm g) x) _) hn⟩
      exact canonDom1_auMk_gen hs AnsPrim AnsPrim (by cases hJ; rfl)
        (fun g x y h => (hImp g x y h).2) auMkShortDomR
        (fun _ _ s t hklt ht hR => compQFit_mono_ans_dom (I := auMkJ w hw6) hImp auMkShortDom_to_res
          (canonAuMkR S b w hw0).handle _
          (((canonAuMk_handle_ok hSide le_rfl hklt hR t ht).2.2 hs.2.2.1).2))
        (fun _ _ s bv hR => compQFit_mono_ans_dom (I := auMkJ w hw6) hImp auMkShortDom_to_res
          (canonAuMkR S b w hw0).finish _
          (((canonAuMk_finish_ok hSide le_rfl hR bv).2 hs.2.2.1).2))
        oa hAdv.1
        (isQueryBoundP_mono_pred oa (fun q hq => by rcases q with _ | t <;> [cases hq; exact hq])
          (hAdv.2.1 0))
        (isQueryBoundP_mono_pred oa (fun q hq => by
          rcases q with _ | t
          · cases hq
          · simp only [isGameKindNonzeroB, decide_eq_true_eq] at hq
            simp [isGameKind, ((authGame_kind_Zero_or_One S t).2.mp hq).1]) (hAdv.2.1 1))
        hAdv.2.2)

private def auMkInv {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuMkR S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (auMkDeltaInit S b w hw0 n)
    (auMkDelta0 S b n) (auMkDelta1 S b n)
    (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) (auMkHm S b n)
    (canonAuMkR S b w hw0).σ snap s

private def auMkReach {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w) (q_cap : ℕ)
    (k : ℕ) (rem : Fin 2 → ℕ) (s : (canonAuMkR S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  AuMkReach S b q_cap ((authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1)) s

private theorem rem_step_counts {S : Setup} (b : QueryBudget) {k : ℕ} {rem : Fin 2 → ℕ}
    {t : AuthQuery S} {kk : Fin 2} (hkind : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (hsum : (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + (k + 1) ≤ b.q_total) :
    let c0 := authKindCounts b 0 - rem 0; let c1 := authKindCounts b 1 - rem 1
    let rem' := Function.update rem kk (rem kk - 1)
    c0 + c1 < b.q_total ∧
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) ∧
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) ∧
    rem' 0 ≤ authKindCounts b 0 ∧ rem' 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem' 0) + (authKindCounts b 1 - rem' 1) + k ≤ b.q_total ∧
    authKindCounts b 0 - rem' 0 = c0 + (if (authGame S).kind t = 0 then 1 else 0) ∧
    authKindCounts b 1 - rem' 1 = c1 + (if (authGame S).kind t = 0 then 0 else 1) := by
  fin_cases kk
  · simp only [Fin.zero_eta] at hkind hrem ⊢
    have hu0 := Function.update_self (0 : Fin 2) (rem 0 - 1) rem
    have hu1 := Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) (rem 0 - 1) rem
    rw [hu0, hu1]; have h0 : (authGame S).kind t = 0 := hkind; simp only [h0, ↓reduceIte]
    exact ⟨by omega, fun _ => by omega, fun h => absurd rfl h, by omega, hr1, by omega,
      by omega, by omega⟩
  · simp only [Fin.mk_one] at hkind hrem ⊢
    have hu1 := Function.update_self (1 : Fin 2) (rem 1 - 1) rem
    have hu0 := Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) (rem 1 - 1) rem
    rw [hu0, hu1]; have hne : (authGame S).kind t ≠ 0 := by have : (authGame S).kind t = 1 := hkind; omega
    simp only [hne, ↓reduceIte]
    exact ⟨by omega, False.elim, fun _ => by omega, hr0, by omega, by omega, by omega, by omega⟩

private noncomputable def auMkPhaseFacts (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    AuMkPhaseFacts S b hs.1.1 n sEnc (auMkAns w (by have := hs.1.1; omega)) :=
  let hSide := UnboundedAuthSide.toParam hs
  let hw0 : 0 < w := by have := hs.1.1; omega
  let hw6 : 6 ≤ w := by have := hs.1.1; omega
  letI := (auMkWS w hw6).domCodec
  letI := (auMkWS w hw6).pairCodec
  { Inv := auMkInv (S := S) (b := b) (n := n) hw0
    Reach := auMkReach (S := S) (b := b) hw0 n
    init := fun x _ => phaseOKG_rel_mono (fun _ _ ⟨hd, hinv⟩ =>
      ⟨hd, le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hinv⟩) (auMk_init_core hs x).1
    reachInit := fun x _ v hv => ⟨le_rfl, le_rfl, by simp,
      by simpa only [Nat.sub_self, Nat.add_zero] using (canonAuMk_init_ok hSide le_rfl x).2.2 v hv⟩
    step := fun k rem snap s t kk hk hrem hlen ⟨hr0, hr1, hsum, hN⟩ ⟨_, _, _, hR2⟩ => by
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
      exact phaseOKG_rel_mono (fun _ _ ⟨hd, hN'⟩ => ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩)
        (auMk_step_core hs snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hN hR2).1
    reachStep := fun k rem s t kk hk hrem hlen ⟨hr0, hr1, hsum, hR2⟩ v hv => by
      obtain ⟨hlt, _, _, hr0', hr1', hsum', he0, he1⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
      refine ⟨hr0', hr1', hsum', ?_⟩; rw [he0, he1]
      have h1 := ((canonAuMk_handle_ok hSide le_rfl hlt hR2 t hlen).2.1 v hv).2.1
      have heq : (authKindCounts b 0 - rem 0 + if (authGame S).kind t = 0 then 1 else 0) +
          (authKindCounts b 1 - rem 1 + if (authGame S).kind t = 0 then 0 else 1) =
          (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + 1 := by split_ifs <;> omega
      rwa [heq]
    fin := fun _ _ snap s c₀ _ ⟨_, _, _, hN⟩ ⟨_, _, _, hR2⟩ =>
      (auMk_fin_core hs snap s c₀ (Nat.sub_le _ _) (Nat.sub_le _ _) hN hR2).1 }

section ResClosers
attribute [local irreducible] GuardedQueriesWithin

private theorem guardedQueriesWithin_of_compQFit_le {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) {Q_cap : ℕ}
    {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) (hfit : compQFit A Q cm ρ) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  guardedQueriesWithin_mono A Q (fun _ => 1) _ hle
    (wireEval_queriesWithin A Q (fun _ => 1) (fun _ => 0) cm ρ hfit)

set_option linter.style.haveILetI false in
private theorem auMk_hGQ_step (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (k : ℕ) (rem : Fin 2 → ℕ)
    (s : (canonAuMkR S b w (pos64 hs.1.1)).σ.denote) (t : AuthQuery S) (kk : Fin 2)
    (hk : (authGame S).kind t = kk.val) (hrem : 0 < rem kk) (hlen : ((authGame S).encQ t).length ≤ n)
    (hRc : auMkReach (S := S) (b := b) (pos64 hs.1.1) n (k + 1) rem s) :
    let hw0 : 0 < w := pos64 hs.1.1
    let hw6 : 6 ≤ w := ge6_of_ge64 hs.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    GuardedQueriesWithin (auMkJ w hw6) (auMkShortAns w hw0 hw6) auMkShortDomR (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)
      (wireEval (canonAuMkR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let hw0 : 0 < w := pos64 hs.1.1
  let hw6 : 6 ≤ w := ge6_of_ge64 hs.1.1
  letI := (auMkWS w hw6).domCodec
  letI := (auMkWS w hw6).pairCodec
  rcases kk with ⟨_ | _ | kk', hkk⟩
  · obtain ⟨hr0, hr1, hsum, hR2⟩ := hRc
    obtain ⟨hlt, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
    exact guardedQueriesWithin_of_compQFit_le (I₁ := auMkJ w hw6) (auMkShortAns w hw0 hw6)
      auMkShortDomR (canonAuMkR S b w hw0).handle _
      (canonAuMkR_handle_queries_le S b (b.q_ro + b.q_roRoot) w hw0)
      (compQFit_mono_ans_dom (I := auMkJ w hw6) (fun _ _ _ h => h) auMkShortDom_to_res
        (canonAuMkR S b w hw0).handle _
        (((canonAuMk_handle_ok (UnboundedAuthSide.toParam hs) le_rfl hlt hR2 t hlen).2.2 hs.2.2.1).2))
  · exact canonAuMkR_handle_kind1_guarded S b w hw0 (auMkShortAns w hw0 hw6) auMkShortDomR
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) s t hk
  · exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 kk') hkk)

set_option linter.style.haveILetI false in
theorem authMkCH (S : Setup) : AuthMkCH S where
  ok b w n hs := by
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n]
    have hw64 : 64 ≤ w := hs.1.1
    have hw0 : 0 < w := pos64 hw64
    have hw6 : 6 ≤ w := ge6_of_ge64 hw64
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let P := auMkPhaseFacts S b hs; let Rmk := canonAuMkTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    have hGQInit : ∀ u : Unit, GuardedQueriesWithin (auMkJ w hw6) (auMkShortAns w hw0 hw6)
        auMkShortDomR (fun _ => 1) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
        (wireEval (canonAuMkR S b w hw0).init (.cons u .nil)) := fun u =>
      guardedQueriesWithin_of_queries_zero _ _ _ _ _ (canonAuMkR_init_queries_zero S b w hw0)
    have hGQFin : ∀ s bv, GuardedQueriesWithin (auMkJ w hw6) (auMkShortAns w hw0 hw6)
        auMkShortDomR (fun _ => 1) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
        (wireEval (canonAuMkR S b w hw0).finish (.cons s (.cons bv .nil))) := fun s bv =>
      guardedQueriesWithin_of_compQFit_le (I₁ := auMkJ w hw6) _ _ _ _
        (canonAuMkR_finish_queries_le S b w hw0) (canonAuMkR_finish_compQFit S b w hw0 _ _)
    refine ⟨?_, ?_⟩
    · refine handleChainHaltsByKind_of_inv (mkWire (authGame S)) Rmk w RAMMacros.none 2 b.q_total
        (authKindCounts b) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
        (pqCanonQKind S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
        n (authNIO n) Sp pqChalAnsBudget
        (fun k rem snap => (∀ a ∈ snap.touched, a < Sp) ∧ armGood P.Inv P.Reach k rem snap)
        (fun u hu => ramPhaseHaltsAt_of_phaseOKG_short_wireIso (auMkWS w hw6).wireIso w
          RAMMacros.none sEnc (auMkAns w hw0) auMkShortDomR Rmk.initP Rmk.tInit
          (pqCanonQFix S b (b.q_ro + b.q_roRoot)) Sp pqChalAnsBudget (RAMSnapshot.empty numRegs)
          ((mkWire (authGame S)).cIn.encode u) (canonAuMkR S b w hw0).init (.cons u .nil) id _ _
          (P.init u hu) (auMk_shortAnsAt_to_nativeAnsAG w hw6) (hGQInit u)
          (fun ho => (auMk_init_core hs u).2 ho)
          (fun out _ v ht _ hvg hrel => ⟨ht, ⟨(), out, rfl⟩, ht, v.2, hrel.2, P.reachInit u hu v hvg⟩))
        (fun k rem snap ⟨hT, s, hI, hRc⟩ bv hbv =>
          ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (auMkWS w hw6).wireIso w RAMMacros.none
            sEnc (auMkAns w hw0) auMkShortDomR Rmk.finishP Rmk.tFin
            (pqCanonQFix S b (b.q_ro + b.q_roRoot)) Sp pqChalAnsBudget snap
            ((mkWire (authGame S)).cAOut.encode bv) (canonAuMkR S b w hw0).finish
            (.cons s (.cons bv .nil)) id _
            (fun out => ∃ o' tail, (mkWire (authGame S)).cOut.decode out = some (o', tail)) _
            (P.fin k rem snap s bv hbv hI hRc) (auMk_shortAnsAt_to_nativeAnsAG w hw6) (hGQFin s bv)
            (fun ho =>
              let hC := auMk_fin_core hs snap s bv (Nat.sub_le _ _) (Nat.sub_le _ _) hI.2.2.2 hRc.2.2.2
              ⟨hC.2.1 hT ho, hC.2.2 ho⟩)
            (fun _ _ _ ht hDec _ _ _ => ⟨ht, hDec⟩))
        (fun k rem snap ⟨hT, s, hI, hRc⟩ t kk hk hrem hlen =>
          let ⟨hlt, hk0, hk1, _⟩ := rem_step_counts b hk hrem hI.1 hI.2.1 hI.2.2.1
          let hC := auMk_step_core hs snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen
            hI.2.2.2 hRc.2.2.2
          ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (auMkWS w hw6).wireIso w RAMMacros.none
            sEnc (auMkAns w hw0) auMkShortDomR Rmk.handleP
            (stepFuel w Rmk.tStep Rmk.tStepK (authGame S) t)
            (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) Sp pqChalAnsBudget snap
            ((authGame S).encQ t) (canonAuMkR S b w hw0).handle
            (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
            (fun out => out = BitCodec.encode ((authGame S).decR t out)) _
            (P.step k rem snap s t kk hk hrem hlen hI hRc)
            (auMk_shortAnsAt_to_nativeAnsAG w hw6) (auMk_hGQ_step S b hs k rem s t kk hk hrem hlen hRc)
            (fun ho => ⟨hC.2.1 hT ho, hC.2.2 ho⟩)
            (fun _ _ v ht hCanon _ hvg hrel =>
              ⟨ht, hCanon, ht, v.2, hrel.2, P.reachStep k rem s t kk hk hrem hlen hRc v hvg⟩))
    · have hLoop : ∀ k rem snap,
          (∃ s, P.Inv k rem snap s ∧ P.Reach k rem s ∧ MkHonestSt s) →
          RAMHandleLoopHonestResp (mkWire (authGame S)) Rmk w RAMMacros.none 2 n MkAnsHonest
            k rem snap := fun k => by
        induction k with
        | zero => intro _ _ _; trivial
        | succ k ih =>
            rintro rem snap ⟨s, hI, hRc, hHon⟩ t kk hk hrem hlen p hp
            obtain ⟨hlt, hk0, hk1, _⟩ := rem_step_counts b hk hrem hI.1 hI.2.1 hI.2.2.1
            have hC := auMk_step_core hs snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1
              hlen hI.2.2.2 hRc.2.2.2
            obtain ⟨hcan, hlenR, hG'⟩ :=
              evalRAMPhase_honest_of_phaseOKG_short_wireIso (auMkWS w hw6).wireIso w RAMMacros.none
                sEnc (auMkAns w hw0) auMkShortDomR Rmk.handleP
                (stepFuel w Rmk.tStep Rmk.tStepK (authGame S) t)
                (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) pqChalAnsBudget MkAnsHonest snap
                ((authGame S).encQ t) (canonAuMkR S b w hw0).handle
                (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
                (fun out => out = BitCodec.encode ((authGame S).decR t out))
                (fun out snap' => out = BitCodec.encode ((authGame S).decR t out) ∧
                  out.length ≤ n ∧
                  (∃ s', P.Inv k (Function.update rem kk (rem kk - 1)) snap' s' ∧
                    P.Reach k (Function.update rem kk (rem kk - 1)) s' ∧ MkHonestSt s'))
                (P.step k rem snap s t kk hk hrem hlen hI hRc)
                mkAnsHonest_shortAnsAt (auMk_shortAnsAt_to_nativeAnsAG w hw6)
                (auMk_hGQ_step S b hs k rem s t kk hk hrem hlen hRc) (fun ho => hC.2.2 ho)
                (fun out _ v hCanon hvW hvg hrel => by
                  obtain ⟨hlenR, hHon'⟩ := mkHonestSt_step (b := b) hw6 hs.2.1 s t hlen hHon v hvW
                  exact ⟨hCanon, by
                      have hdec : (authGame S).decR t out = (authCodec S).rdec t v.1 := hrel.1
                      rw [hCanon, hdec]; exact hlenR, v.2, hrel.2,
                    P.reachStep k rem s t kk hk hrem hlen hRc v hvg, hHon'⟩)
                p hp
            exact ⟨hcan, hlenR, ih _ _ hG'⟩
      intro u hu p₀ hp₀; cases u
      have huFit := unitInHonest_mk_fit S n () hu
      exact hLoop b.q_total (authKindCounts b) p₀.2
        (evalRAMPhase_honest_of_phaseOKG_short_wireIso (auMkWS w hw6).wireIso w RAMMacros.none
          sEnc (auMkAns w hw0) auMkShortDomR Rmk.initP Rmk.tInit
          (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget MkAnsHonest
          (RAMSnapshot.empty numRegs) ((mkWire (authGame S)).cIn.encode ())
          (canonAuMkR S b w hw0).init (.cons () .nil) id _ (fun _ => True)
          (fun _ snap₀ => ∃ s, P.Inv b.q_total (authKindCounts b) snap₀ s ∧
            P.Reach b.q_total (authKindCounts b) s ∧ MkHonestSt s)
          (P.init () huFit) mkAnsHonest_shortAnsAt (auMk_shortAnsAt_to_nativeAnsAG w hw6)
          (hGQInit ()) (fun _ => trivial)
          (fun _ _ v _ hvW hvg hrel => ⟨v.2, hrel.2, P.reachInit () huFit v hvg,
            mkHonestSt_init (S := S) (b := b) hw6 v hvW⟩) p₀ hp₀)

end ResClosers

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSim
