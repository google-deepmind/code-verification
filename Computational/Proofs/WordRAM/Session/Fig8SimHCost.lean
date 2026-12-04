/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8PhaseCost  -- proof-setup: allow-public-import PhaseLe / fig8SrcCap / fig8PhaseCostCap / v1SessionRedsHaltedClamped appear in public signatures
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase  -- proof-setup: allow-public-import redFSAuthMultiBucketAtomic / compileFsMultiAtomic appear in public signatures
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsRouterCostB
import Computational.Proofs.SessionCostedFig8.BundlesAdapters

/-!
# `hCost` for all ten Fig8 sim-cert fields (`Session/Fig8SimHCost`, C7C)

**Not trusted.** `Fig8SimAssembler.fig8Sim_of_simCert` takes, besides the `Fig8SimCert`, the
per-phase static cost bound `hCost` (`R_re.{init,handle,finish}.cost ≤ fig8PhaseCostCap q`).
`Fig8PhaseCost` proves the source-level phase bounds for every clamped field except the Multi-FS
router `redFSAuth` (`compileFsMultiAtomic`). This file:

* `§1` proves the per-phase bound for `compileFsMultiAtomic` (`compileFsMultiAtomic_phaseLe`):
  every phase is `≤ 12 * fig8AtomicStepBound q qep`, via `substQueryComp_cost_le` (router query
  macro `≤ 3·qCost + 76·10⁶`, `≤ 1` query each), `compilePureAuxRed_phaseLe` and the per-phase
  query (`≤ 2`) and list-loop (`≤ 50`) counts of `redFSAuthMultiBucketProg`;
* `§2` lifts it to `fig8RedsInst.redFSAuth` and the epoch-clamped family
  (`clamped_redFSAuth_phaseLe`, cap `12 * fig8SrcCap q`, again `qep`-free);
* `§3` the `240 * fig8SrcCap q ≤ 2 ^ 40 * (q + 2)` arithmetic for `q < 2 ^ 192`, with a `q = 0`
  slack witness;
* `§4` the ten consumer wrappers `fig8SimHCost_<field>`, each returning **exactly** the `hCost`
  argument of `fig8Sim_of_simCert` for `R₀ := (v1SessionRedsHaltedClamped … qep q).fig8.<field> …`
  from the `Fig8Slice` width hypotheses `hWin`, `hW` and the `Fig8UnliftSimHoles` guards.

No new constants: the cap is the frozen `fig8PhaseCostCap q = 2 ^ 40 * (q + 2)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.PRFPRNG (prngSMCodec)
open CryptoGames.SM.Construction (fsaeadMultiHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax CkaG PrngG FsG Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Sig Ty Var Ops Iface GameCodec Expr Comp CostedReduction atomicFig8Ops
  atomicSig atomicSamplers bits fsaeadHeaderIface ckaTargetIface prngTargetIface fig8SmIface
  fig8SmCodec AtomicUnifBase)

namespace Computational.Proofs.WordRAM.Session.Fig8SimHCost

open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (PhaseLe PhaseLe.mono
  compilePureAuxRed_phaseLe fig8AtomicStepBound_mono fig8SrcCap fig8_hCost_of_phaseLe
  fig8_q_lt_of_slice clamped_fig8_cases dummyFig8SmRed_phaseLe clamped_challSim_phaseLe
  clamped_privRedB_phaseLe clamped_redCKAAuth_phaseLe clamped_redPRNGAuth_phaseLe
  clamped_redCKAPriv_phaseLe clamped_redCKAPrivU_phaseLe clamped_redPRNGPriv_phaseLe
  clamped_redFSPriv_phaseLe clamped_redFSPrivCoin_phaseLe twenty_fig8SrcCap_le)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compCostW compilePureAuxComp
  compilePureAuxRed compilePureAuxComp_queries_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed
  sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PhaseCostCap)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaSampC)
open Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (const_le_fig8AtomicStepBound
  ckaOpMacro_cost_le)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow fig8RedsInst
  fig8SplitIn_cost fig8AdaptQ_cost fig8AdaptR_cost)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (fsMultiQueryC fsMultiQueryC_tr
  fsMultiQueryC_ch fsMultiQueryC_cs fsMultiQueryC_cr fsMultiQueryC_dl fsMultiQueryC_ij
  compListMNodes envId1 envFst2 envId1_cost envFst2_cost substQueryComp substQueryRed
  substQueryComp_cost_le initRouterStExpr routerQueryMacro fsaeadMultiAtomicIface
  fsMultiSampMacro fsMultiPureAuxBundle compileFsMultiAtomic)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsRouterCostB
  (routerQueryMacro_cost_queries)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase (redFSAuthMultiBucketShallow
  redFSAuthMultiBucketAtomic redFSAuthMultiBucketProg_parts_le
  redFSAuthMultiBucketProg_listM_and_qCount)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds dummyFig8CostedReds)
open CryptoVerification.E2E (v1SessionRedsHaltedClamped)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)

/-! ## §1. `compileFsMultiAtomic`: per-phase bound -/

private theorem comp_queries_const_mul' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (K : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.queries (fun _ => K) (fun _ => 0) = K * c.queries (fun _ => 1) (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries]
  | query _ _ => simp [Comp.queries]
  | bind _ _ ih1 ih2 => simp only [Comp.queries, ih1, ih2]; ring
  | ite _ c d ih1 ih2 | caseOpt _ c d ih1 ih2 | caseSum _ c d ih1 ih2 =>
    simp only [Comp.queries, ih1, ih2]
    rcases le_total (c.queries (fun _ => 1) (fun _ => 0)) (d.queries (fun _ => 1) (fun _ => 0))
      with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left K h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left K h)]
  | iter n _ _ ih | foldM n _ _ _ ih | findM n _ _ ih | anyM n _ _ ih
  | mapM n _ _ ih | consumeFirstM n _ _ _ ih =>
    simp only [Comp.queries, ih]; ring

private theorem compListMNodes_renameM' {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) :
    compListMNodes (c.renameM ξ) = compListMNodes c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compListMNodes, *]

private theorem compListMNodes_compilePureAuxComp_le' {S₁ S₂ : Sig} {O₁ : Ops S₁}
    {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {auxT : Ty S₂} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hSamp : ∀ s, compListMNodes (M.sampMacro s) = 0)
    (hQuery : ∀ g, compListMNodes (M.queryMacro g) = 0)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compListMNodes (compilePureAuxComp M c) ≤ compListMNodes c := by
  induction c with
  | sample s e =>
    simp only [compilePureAuxComp, compListMNodes,
      Computational.Proofs.ReductionDsl.MacroLift.callMacroAux, compListMNodes_renameM', hSamp s]
    omega
  | query g e =>
    simp only [compilePureAuxComp, compListMNodes,
      Computational.Proofs.ReductionDsl.MacroLift.callMacroAux, compListMNodes_renameM',
      hQuery g]
    omega
  | _ => simp only [compilePureAuxComp, compListMNodes]; omega

section Router

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (idOf : CryptoGames.Party → IdentityKey) (lam : Pt)

/-- **Per-phase bound for the Multi-FS router compiler.** Every phase of
`compileFsMultiAtomic … R` costs `≤ 12 * fig8AtomicStepBound q qep`, given the weighted
`*_parts_le` bound on `R`, at most `2` oracle queries over its three phases and at most `50`
list-loop nodes. -/
theorem compileFsMultiAtomic_phaseLe (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (q : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.init +
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.finish + 100000 ≤
          fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.handle + 200000 ≤
        fig8AtomicStepBound q qep)
    (hQ : R.init.queries (fun _ => 1) (fun _ => 0) + R.handle.queries (fun _ => 1) (fun _ => 0) +
        R.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hListM : compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50) :
    PhaseLe (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R)
      (12 * fig8AtomicStepBound q qep) := by
  have hX : 25000000 ≤ fig8AtomicStepBound q qep := const_le_fig8AtomicStepBound le_rfl
  unfold compileFsMultiAtomic
  split_ifs with hP
  swap
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Comp.cost, Expr.cost] <;> omega
  obtain ⟨hℓ, hj, _⟩ := hP
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
  let A := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  -- (a) the pure-aux compiled reduction `R'`: phase cost, queries, list loops.
  have hR' : PhaseLe (compilePureAuxRed M A R) (fig8AtomicStepBound q qep) := by
    refine compilePureAuxRed_phaseLe M A R (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0) ?_ ?_ hparts ?_ ?_
    · intro s
      cases s <;>
        (dsimp [M, fsMultiPureAuxBundle, fsMultiSampMacro, fsaeadMultiAtomicIface,
          atomicSamplers, ReductionDsl.unifSamplers, ckaSampC, Comp.cost, Expr.cost,
          AtomicUnifBase.cost]; omega)
    · intro g
      cases g <;>
        (dsimp [M, fsMultiPureAuxBundle, fsaeadMultiAtomicIface]
         simp only [Comp.cost, Expr.cost, fsMultiQueryC_tr, fsMultiQueryC_ch,
           fsMultiQueryC_cs, fsMultiQueryC_cr, fsMultiQueryC_dl, fsMultiQueryC_ij]; omega)
    · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
      have haAI : A.adaptAIn.cost ≤ 20 := by dsimp [A, ckaToFig8Adapters, Expr.cost]; omega
      have haAO : A.adaptAOut.cost ≤ 20 := by dsimp [A, ckaToFig8Adapters, Expr.cost]; omega
      have haO : A.adaptOut.cost ≤ 20 := by dsimp [A, ckaToFig8Adapters, Expr.cost]; omega
      have hsI : A.splitIn.cost ≤ _ := this
      omega
    · have h1 := SessionCostedFig8.BundlesAdapters.fig8AdaptQ_cost ℓ Pt C Dh encPt encT lam
      have h2 := SessionCostedFig8.BundlesAdapters.fig8AdaptR_cost ℓ Pt C Dh encPt encT lam
      exact (Nat.add_le_add h1 h2).trans (by norm_num)
  have hSQ : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) ≤ (fun _ => 0) s :=
    fun s => by cases s <;> rfl
  have hQQ : ∀ g, (M.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ (fun _ => 1) g :=
    fun g => by cases g <;> (dsimp [M, fsMultiPureAuxBundle, Comp.queries]; omega)
  have hqi := compilePureAuxComp_queries_le M _ _ _ _ hSQ hQQ R.init
  have hqh := compilePureAuxComp_queries_le M _ _ _ _ hSQ hQQ R.handle
  have hqf := compilePureAuxComp_queries_le M _ _ _ _ hSQ hQQ R.finish
  have hQi : (compilePureAuxRed M A R).init.queries (fun _ => 1) (fun _ => 0) ≤
      R.init.queries (fun _ => 1) (fun _ => 0) := by
    simp only [compilePureAuxRed, Comp.queries, Comp.renameM_queries, zero_add, add_zero]
    exact hqi
  have hQh : (compilePureAuxRed M A R).handle.queries (fun _ => 1) (fun _ => 0) ≤
      R.handle.queries (fun _ => 1) (fun _ => 0) := by
    simp only [compilePureAuxRed, Comp.queries, Comp.renameM_queries, zero_add, add_zero]
    exact hqh
  have hQf : (compilePureAuxRed M A R).finish.queries (fun _ => 1) (fun _ => 0) ≤
      R.finish.queries (fun _ => 1) (fun _ => 0) := by
    simp only [compilePureAuxRed, Comp.queries, Comp.renameM_queries, zero_add, add_zero]
    exact hqf
  have hSL : ∀ s, compListMNodes (M.sampMacro s) = 0 := fun s => by cases s <;> rfl
  have hQL : ∀ g, compListMNodes (M.queryMacro g) = 0 := fun g => by cases g <;> rfl
  have hLi : compListMNodes (compilePureAuxRed M A R).init ≤ compListMNodes R.init := by
    dsimp [compilePureAuxRed, Comp.wkTop2]
    simp only [compListMNodes_renameM', zero_add]
    exact compListMNodes_compilePureAuxComp_le' M hSL hQL R.init
  have hLh : compListMNodes (compilePureAuxRed M A R).handle ≤ compListMNodes R.handle := by
    dsimp [compilePureAuxRed, Comp.wkTop3]
    simp only [compListMNodes_renameM', zero_add]
    exact compListMNodes_compilePureAuxComp_le' M hSL hQL R.handle
  have hLf : compListMNodes (compilePureAuxRed M A R).finish ≤ compListMNodes R.finish := by
    dsimp [compilePureAuxRed, Comp.wkTop3]
    simp only [compListMNodes_renameM', zero_add]
    exact compListMNodes_compilePureAuxComp_le' M hSL hQL R.finish
  -- (b) the router substitution, per phase.
  have hsPos : ∀ s, 1 ≤ (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sCost s := fun s => by
    rcases s with _ | N | (_ | _) <;>
      (dsimp [fsaeadMultiAtomicIface, atomicSamplers, ReductionDsl.unifSamplers,
        AtomicUnifBase.cost]
       try have := ReductionDsl.one_le_bits N
       omega)
  have hSamp : ∀ s {Δ} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ _),
      (Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := fsaeadHeaderIface ℓ Pt)
        s e).cost ≤ e.cost + (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sCost s :=
    fun s {_} e => by dsimp [Comp.cost, fsaeadHeaderIface, fsaeadMultiAtomicIface]; omega
  have hQuery := fun g => (routerQueryMacro_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ stage la
    (qR := qR) hj g).1
  have hrInit : (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).cost ≤ 10 := by
    dsimp [initRouterStExpr, Expr.cost]; omega
  generalize compilePureAuxRed M A R = R' at hR' hQi hQh hQf hLi hLh hLf
  have hi := substQueryComp_cost_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR) (fun _ => 76000000)
    hsPos hSamp hQuery envId1 envId1_cost (initRouterStExpr ℓ Pt C Dh encPt encT lam) R'.init
  have hh := substQueryComp_cost_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR) (fun _ => 76000000)
    hsPos hSamp hQuery envFst2 envFst2_cost (.snd (.var .zero)) R'.handle
  have hf := substQueryComp_cost_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR) (fun _ => 76000000)
    hsPos hSamp hQuery envFst2 envFst2_cost (.snd (.var .zero)) R'.finish
  rw [comp_queries_const_mul'] at hi hh hf
  simp only [Expr.cost] at hh hf
  obtain ⟨hc1, hc2, hc3⟩ := hR'
  have hNi := Nat.mul_le_mul (Nat.mul_le_mul_left 96 (hLi.trans (show compListMNodes R.init ≤ 50
    by omega))) (show R'.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 by omega)
  have hNh := Nat.mul_le_mul (Nat.mul_le_mul_left 96 (hLh.trans (show compListMNodes R.handle ≤ 50
    by omega))) (show R'.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 by omega)
  have hNf := Nat.mul_le_mul (Nat.mul_le_mul_left 96 (hLf.trans (show compListMNodes R.finish ≤ 50
    by omega))) (show R'.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 by omega)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [substQueryRed, Comp.cost, Expr.cost] <;> omega

/-- `compileFsMultiAtomic_phaseLe` for the concrete `redFSAuthMultiBucketAtomic` router reduction
(the body of `fig8RedsInst.redFSAuth`). -/
theorem redFSAuthMultiBucketAtomic_phaseLe (stage la : Bool) (idx q qep qR B0 : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par : Bool)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (hqR : qR ≤ 2 * q + 2)
    (htL : ∀ x, tL = some x → x ≤ qep + 3) :
    PhaseLe (redFSAuthMultiBucketAtomic ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0
      (q + 1) gMain tL par) (12 * fig8AtomicStepBound q qep) := by
  let _ : Inhabited Pt := ⟨0⟩
  obtain ⟨hLM, -⟩ :
      let R := redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep gMain la
        tL par
      compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 ∧
        _root_.Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compQueryCount R.init +
          _root_.Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compQueryCount
            R.handle +
          _root_.Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compQueryCount
            R.finish ≤ 60 := by
    dsimp only [redFSAuthMultiBucketShallow]
    exact redFSAuthMultiBucketProg_listM_and_qCount (q + 1) B0 1 qep maxForwardJumps gMain la tL
      par
  have hQ1 : (redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep gMain la
      tL par).totalQueries (fun _ => 1) (fun _ => 0) 1 ≤ 2 * 1 := by
    dsimp only [redFSAuthMultiBucketShallow]
    exact Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redFSAuthMultiBucketProg_totalQueries
      (q + 1) B0 1 qep maxForwardJumps gMain la tL par 1
  simp only [CostedReduction.totalQueries, one_mul] at hQ1
  dsimp only [redFSAuthMultiBucketAtomic]
  exact compileFsMultiAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0 _ q
    (redFSAuthMultiBucketProg_parts_le ℓ Pt C Dh encPt encT idOf lam q qep qR B0 gMain la tL par
      hB0 hqR htL) (by omega) hLM

end Router

/-! ## §2. `fig8RedsInst.redFSAuth` and the epoch clamp -/

section Field

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem fig8RedsInst_redFSAuth_phaseLe (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : CryptoGames.Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1)) :
    PhaseLe ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSAuth stage la j tL t)
      (12 * fig8AtomicStepBound q qep) := by
  have htL_all : ∀ x, tL = some x → x ≤ qep + 3 := by
    intro x hx
    subst hx
    simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      reduceCtorEq, Option.some.injEq, false_or] at htL
    rcases htL with ⟨y, hy, rfl⟩
    omega
  dsimp only [fig8RedsInst]
  exact redFSAuthMultiBucketAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam stage la
    ((q + 1) * (t - CryptoGames.SM.Construction.healEpoch tL) + j) q qep (min (2 * q) (q + 2))
    ((q + 1) * (maxForwardJumps + 1)) (decide (j = 0)) tL
    (decide (CryptoGames.Party.senderOf t == .A)) rfl (by omega) htL_all

variable (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (qep q : ℕ)

/-- **Clamped `redFSAuth` phase bound**, uniform in `qep` (cap `12 * fig8SrcCap q`). -/
theorem clamped_redFSAuth_phaseLe (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2)) :
    PhaseLe ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redFSAuth stage la j tL t) (12 * fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe (R.redFSAuth stage la j tL t) (12 * fig8SrcCap q)) (fun hq => ?_)
    (fun _ => ?_)
  · exact (fig8RedsInst_redFSAuth_phaseLe Dh encPt C protoSignalCodec ℓ encT
      (CryptoVerification.E2E.idsOf idA idB) lam (qep + 1) q stage la j tL t htL).mono
      (Nat.mul_le_mul_left 12 (fig8AtomicStepBound_mono (by omega)))
  · dsimp only [clampFig8CostedReds]
    split_ifs with hc
    · exact fig8RedsInst_redFSAuth_phaseLe Dh encPt C protoSignalCodec ℓ encT
        (CryptoVerification.E2E.idsOf idA idB) lam (q + 4 + 1) q stage la j tL t hc.1
    · exact (dummyFig8SmRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)).mono (by
        dsimp only [fig8SrcCap]; omega)

end Field

/-! ## §3. The `240 ×` arithmetic -/

/-- `20 ×` (liftC) the `12 ×` router cap still fits `fig8PhaseCostCap q = 2 ^ 40 * (q + 2)`. -/
theorem twoforty_fig8SrcCap_le {q : ℕ} (hq : q < 2 ^ 192) :
    20 * (12 * fig8SrcCap q) ≤ fig8PhaseCostCap q := by
  have hb : bits (q + 5) ≤ 2 ^ 20 :=
    (ReductionDsl.bits_le_of_lt (k := 193) (by omega) (by omega)).trans (by norm_num)
  unfold fig8SrcCap fig8AtomicStepBound fig8PhaseCostCap
  dsimp only
  have hm : maxForwardJumps = 25000 := rfl
  rw [hm]
  generalize bits (q + 5) = b at hb ⊢
  have h1 := Nat.mul_le_mul_left (q + 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hb) 60)
  norm_num at h1 ⊢
  nlinarith


/-! ## §4. The ten `hCost` consumer wrappers (exact `fig8Sim_of_simCert` shape) -/

section Wrappers

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hWin hW

theorem fig8SimHCost_challSim :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) (fig8ToSessOps K decT
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.challSim))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_challSim_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q)
    (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

theorem fig8SimHCost_privRedB (i : ℕ) (hi : i < qep + 1 + 1) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.privRedB i)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_privRedB_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q i (by omega))
    (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

theorem fig8SimHCost_redCKAAuth (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.redCKAAuth tL)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_redCKAAuth_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q tL htL)
    (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

theorem fig8SimHCost_redPRNGAuth (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) (t : ℕ)
    (ht : t ∈ Finset.Ico (CryptoGames.SM.Construction.healEpoch tL) (qep + 1 + 2)) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.redPRNGAuth tL t)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_redPRNGAuth_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q tL htL t
      (Finset.mem_Ico.mp ht).2)
    (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

theorem fig8SimHCost_redFSAuth (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.redFSAuth stage la j tL t)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_redFSAuth_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q stage la j tL t htL)
    (twoforty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

theorem fig8SimHCost_redCKAPriv (tL : Option ℕ) (i : ℕ) (hi : i < qep + 1 + 1)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.redCKAPriv tL i)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_redCKAPriv_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q tL i (by omega) htL)
    (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

theorem fig8SimHCost_redCKAPrivU (tL : Option ℕ) (i : ℕ) (hi : i < qep + 1 + 1)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.redCKAPrivU tL i)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_redCKAPrivU_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q tL i (by omega) htL)
    (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

theorem fig8SimHCost_redPRNGPriv (tL : Option ℕ) (i : ℕ) (hi : i < qep + 1 + 1)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.redPRNGPriv tL i)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_redPRNGPriv_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q tL i (by omega) htL)
    (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

theorem fig8SimHCost_redFSPriv (i : ℕ) (hi : i < qep + 1 + 1) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.redFSPriv i)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_redFSPriv_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q i (by omega))
    (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

theorem fig8SimHCost_redFSPrivCoin (i : ℕ) (hi : i < qep + 1 + 1) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).fig8.redFSPrivCoin i)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q :=
  fig8_hCost_of_phaseLe hWin _
    (clamped_redFSPrivCoin_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q i (by omega))
    (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

end Wrappers

/-! ## §5. Satisfiability witnesses for the slice width hypotheses (regimes A/B)

The wrappers' only non-guard hypotheses are `hWin` and `hW`; they are exactly the `Fig8Slice`
hypotheses and the only consequence used is `q < 2 ^ 192`, which holds in both regimes. -/


end Computational.Proofs.WordRAM.Session.Fig8SimHCost
