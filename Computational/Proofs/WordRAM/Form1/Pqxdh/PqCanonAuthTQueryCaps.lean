/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Scoped T-Arm `Auth.{sig, gdh}` `queryCaps` Closers (`PqCanonAuthTQueryCaps`)

Untrusted proof module (`std3` axioms only). Discharges `AuthSigQCT` (`#4`, `PQ-AU-RES-sig`) and
`AuthGdhQCT` (`#5`, `PQ-AU-RES-gdh`) — plus `AuthCpaQC` (`#9`, `PQ-AU-RES-cpa`) — directly from
`CanonAuHeadlineT.AuthSimHoleHypsT S` with **zero `ImplAnsOK` residual** and **zero `n ≤ ramWireMax`
assumption**:

1. **Universal `ImplAnsOK` Monotonicity Under `canonAuTruncR` (§1):**
   * `layEnc_truncE_le`: structural layout induction showing `truncE` never increases native
     `layEnc` bit length (`(bs.take k).length ≤ bs.length`).
   * `implAnsOK_canonAuTruncR_of_canonAuthSigDdhR`: along `(auSigDdhRestrictImpl w hw,
     auAuthSigDdhCapG cap)`, post-composing `KiTruncTag` answers with `truncE` maps `ShortAnsAt
     pqChalAnsBudget` into itself while unconditionally satisfying `auAuthSigDdhCapG cap` on all
     non-variable tags, and the 32-byte input guards of `CanonAuFuelsT.canonAuTruncR` on
     `.isCanonical` / `.ddh` (slots 1 & 2) only substitute the query input while keeping `Bool`
     answers (always in support and within the `2 ^ 17` budget), so `support` of the
     `ansGuard`-instrumented wire execution of `canonAuTruncR W R0` is a subset of that of
     `canonAuthSigDdhR W R0`.
   * Instantiating with `PqCanonAuthQueryCaps.au_sig_implAnsOK_cap` and `au_gdh_implAnsOK_cap`
     yields `au_tSig_implAnsOK_cap` and `au_tGdh_implAnsOK_cap` across all `0 < w` and all `cap`
     with `authMinAnsCap n ≤ cap`.
2. **Parametric-`cap` `queryCaps` & Zero-Residual `AuthSigQCT` / `AuthGdhQCT` / `AuthCpaQC` (§2):**
   * `au_tSig_queryCaps_cap` & `au_tGdh_queryCaps_cap`: combine `au_t{Sig,Gdh}_implAnsOK_cap` with
     `canonAuTruncR_eval_isQueryBoundP` (CPS `IsQueryBoundP` preservation: `truncE` is pure and the
     32-byte guards substitute only inputs the `sig`/`gdh` challenge predicates cannot see) and
     `reSampR_eval_isQueryBoundP`.
   * `authSigQCT_of_simHoles`, `authGdhQCT_of_simHoles`, and `authCpaQC_of_simHolesT`: close
     `AuthSigQCT S`, `AuthGdhQCT S`, and `AuthCpaQC S` directly from `AuthSimHoleHypsT S`.
   * `authQueryCapHypsT_of_simHoles` and `pqxdhAuth1KeyAbstractδ{At_38,}_of_simHolesT`: assemble
     `AuthQueryCapHypsT S` and Lemma 1b Word-RAM headlines with `{sig, gdh, cpa}` discharged from
     `AuthSimHoleHypsT S`.
3. **Real-Hook Multi-Query Non-Empty Regime A & Regime B Satisfiability Witness (§3):**
   * `au_tQueryCaps_guards_satisfiable`: instantiates `au_tSig_implAnsOK_cap`,
     `au_tGdh_implAnsOK_cap`, and `canonAuTruncR_eval_isQueryBoundP` on multi-query `oaAuthMulti`
     (coin draw + `initPrin` + `genSPK` + 96B `roQuery` + 64B `roRootQuery`) and non-empty
     `realPk32` (`32` bytes) / `realUV32` (`(32, 32)` bytes, both passing the 32-byte guards)
     simultaneously at Regime A
     (`w = 64, n = 2 ^ 20, cap = authAnsCap = 2 ^ 23`), cross-regime (`w = 192, n = 2 ^ 20`), and
     Regime B (`w = 192, n = 2 ^ 130 + 2 ^ 18, cap = 2 ^ 133` with `ramWireMax < n`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthTQueryCaps

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMMacros RAMWidthOK
  RAMWordWindow ShortAnsAt TransducerWireSpec ramWireMax restrictAnsAt specAnsAt)
open _root_.MainSecurity.RAMBound (unifAssocBridge)
open _root_.ReductionDsl (AtomicSort Comp CostedReduction Env Expr GameCodec Iface PB Ty anyML
  consumeFirstML findML foldML handlerImpl iterM mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes PrimBaseSpec QueryBudget Setup authSpec
  gdhPrimQueryBudget primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire gdhWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAuth1KeyAbstractδ PqxdhAuth1KeyAbstractδAt
  authAdviceBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH (a1g2KindProgH_primBounded_gdhPrimQueryBudget a1s2KindProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
  (a1g2KindProgH_ddhBounded a1g2KindProgH_sigBounded a1s2KindProgH_ddhBounded a1s2KindProgH_sigBounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (simulateQ_wireRedR wireHandlerImpl wireRed
  wireRedR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (AuthChainHonestHypsT AuthGdhQCT
  AuthQueryCapHypsT AuthSigQCT AuthSimHoleHypsT canonAuthHeadlineRedsT canonAuthHeadlineRedsT_cpa_eq
  form1Auth1KeyForAbstract_38_of_leavesT form1Auth1KeyForAbstract_of_leavesT
  pqxdhAuth1KeyAbstractδAt_38_of_leavesT pqxdhAuth1KeyAbstractδ_of_leavesT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery
  canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths
  canonAuthSigDdhC_eval canonAuthPTagQuery
  canonAuthSigDdhC canonAuthSigDdhQuery canonAuthSigDdhR mapQueryComp mapQueryRed
  pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange a1s2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (KiTruncTag canonKiTruncQuery truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (pqAuthSigDdh_tight_wireCompat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 WireCompat pqBaseSampFn
  pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCaps (au_cpa_queryCaps_cap
  au_gdh_implAnsOK_cap au_sig_implAnsOK_cap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase (AuSigDdhShortY ImplAnsOK
  assocPred auSigDdhRestrictImpl auSide_w_pos authMinAnsCap authMinAnsCap_le_authAnsCap
  encode_bytes_length eq_of_implA_along reSampAns res1_assoc_queryCaps_along restrictAssoc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampIn1
  clampIn1_eval_eq_clamped redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthCkQC AuthCpaQC AuthIntQC
  AuthMkQC AuthShcrQC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps (reSampR_eval_isQueryBoundP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonWitnessBudgetA
  pqCanonWitnessBudgetB pqCanonWitnessSetup)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG
  auAuthSigDdhCapG_of_shortAnsAt auAuthSigDdhCapG_le nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  Form1Auth1KeyForAbstract GdhInHonest SigInHonest UnboundedAuthSide authNIO gdhChalPreds
  isQueryBoundP_mono_pred liftChalPred pqChalAnsBudget pqxdhRAMTimeMin sigChalPreds)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay layEnc tagPay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagAnsFwd authPTag_ansFwd_dec
  authPTag_dec_ansFwd pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (simulateQ_evalKernel_transport)

/-! ## 1. Universal `ImplAnsOK` Monotonicity Under `canonAuTruncR` -/

section TruncImplAnsOK

set_option allowUnsafeReducibility true
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface
  Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
  Computational.Proofs.WordRAM.Compile.Interface.wireSpec

mutual

/-- Declared-width truncation `truncE` never increases native `layEnc` bit length. -/
private theorem layEnc_truncE_le :
    ∀ {u : Ty pqAtomicSig} (L : Lay u) {Γ : List (Ty pqAtomicSig)}
      (e : Expr pqAtomicOps Γ u) (ρ : Env Γ),
      (layEnc sEnc L ((truncE u e).eval ρ)).length ≤ (layEnc sEnc L (e.eval ρ)).length
  | _, .unit, _, _, _ | _, .bool, _, _, _ | _, .nat, _, _, _ | _, .natFix _, _, _, _
  | _, .sum _ _, _, _, _ | _, .list _, _, _, _ => le_rfl
  | _, .tag tl, _, e, ρ => by
      simp only [layEnc]
      exact tagLay_truncE_le tl e ρ
  | _, .base (AtomicSort.pbytes k) _, _, e, ρ => by
      simp only [truncE, Expr.eval, layEnc]
      change (BitCodec.encode ((e.eval ρ).take k : Bytes)).length ≤
        (BitCodec.encode (e.eval ρ : Bytes)).length
      rw [encode_bytes_length, encode_bytes_length, List.length_take]
      omega
  | _, .base (AtomicSort.bytes _) _, _, _, _ | _, .base AtomicSort.pu32 _, _, _, _
  | _, .base AtomicSort.u8 _, _, _, _ | _, .base AtomicSort.u32 _, _, _, _
  | _, .base AtomicSort.u64 _, _, _, _ | _, .base AtomicSort.bv128 _, _, _, _
  | _, .base AtomicSort.bv256 _, _, _, _ | _, .base AtomicSort.bv512 _, _, _, _
  | _, .base (AtomicSort.fin _) _, _, _, _ | _, .base AtomicSort.pk _, _, _, _
  | _, .base AtomicSort.idKey _, _, _, _ | _, .base AtomicSort.plain _, _, _, _
  | _, .base AtomicSort.pt _, _, _, _ | _, .base AtomicSort.ghostSt _, _, _, _
  | _, .base AtomicSort.binSt _, _, _, _ => le_rfl
  | _, .prod ly1 ly2, _, e, ρ => by
      have h1 := layEnc_truncE_le ly1 (.fst e) ρ
      have h2 := layEnc_truncE_le ly2 (.snd e) ρ
      simp only [truncE, Expr.eval, layEnc, List.length_append] at h1 h2 ⊢
      omega
  | _, .opt ly, _, e, ρ => by
      rcases hv : e.eval ρ with _ | x
      · simp only [truncE, Expr.eval, hv, le_rfl]
      · have ih := layEnc_truncE_le ly (.var .zero) (.cons x ρ)
        simp only [truncE, Expr.eval, Env.get, hv, layEnc, List.length_cons] at ih ⊢
        omega

private theorem tagLay_truncE_le :
    ∀ {u : Ty pqAtomicSig} (tl : TagLay u) {Γ : List (Ty pqAtomicSig)}
      (e : Expr pqAtomicOps Γ u) (ρ : Env Γ),
      (BitCodec.encode (tl.idx ((truncE u e).eval ρ)) ++
        tagPay sEnc tl ((truncE u e).eval ρ)).length ≤
      (BitCodec.encode (tl.idx (e.eval ρ)) ++ tagPay sEnc tl (e.eval ρ)).length
  | _, .one ly, _, e, ρ => by
      have ih := layEnc_truncE_le ly e ρ
      simp only [TagLay.idx, tagPay, List.length_append]
      omega
  | _, .cons _ _, _, _, _ => le_rfl

end

private theorem auSigDdhRestrictImpl_shortY' {w : ℕ} (hw : 0 < w)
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

private theorem mem_support_auSigDdhRestrictImpl_of_shortY {w : ℕ} (hw : 0 < w)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hy : AuSigDdhShortY g x y) :
    y ∈ support (auSigDdhRestrictImpl w hw (.inr ⟨g, x⟩)) := by
  let J := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
  have h1 : auSigDdhRestrictImpl w hw (.inr ⟨g, x⟩) =
      J.dec g x <$> restrictAssoc (X := sigAndDdhSpec) (J.enc g x) := by
    change simulateQ (restrictAssoc (X := sigAndDdhSpec))
      (J.dec g x <$> liftM ((PrimBaseSpec + sigAndDdhSpec).query (J.enc g x))) = _
    rw [simulateQ_map, simulateQ_spec_query]
  suffices h : y ∈ support (J.dec g x <$> restrictAssoc (X := sigAndDdhSpec) (J.enc g x)) from
    h1.symm ▸ h
  clear h1
  rw [support_map]
  rcases g with t | (m | ⟨⟩)
  · refine ⟨authPTagAnsFwd t x y, ?_, authPTag_dec_ansFwd t x y⟩
    dsimp only [J, reSampI, pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface]
    change authPTagAnsFwd t x y ∈ support (Subtype.val <$> _)
    rw [support_map]
    exact ⟨⟨authPTagAnsFwd t x y, hy⟩, by simp only [query, support_liftM]; exact ⟨_, rfl⟩, rfl⟩
  · refine ⟨y, ?_, rfl⟩
    dsimp only [J, reSampI, pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface,
      SignalPqxdh.Costed.sigAndDdhOracle]
    change y ∈ support (Subtype.val <$> _)
    rw [support_map]
    exact ⟨⟨y, hy⟩, by simp only [query, support_liftM]; exact ⟨_, rfl⟩, rfl⟩
  · refine ⟨y, ?_, rfl⟩
    dsimp only [J, reSampI, pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface,
      SignalPqxdh.Costed.sigAndDdhOracle]
    change y ∈ support (Subtype.val <$> _)
    rw [support_map]
    exact ⟨⟨y, hy⟩, by simp only [query, support_liftM]; exact ⟨_, rfl⟩, rfl⟩

private theorem auSigDdhShortY_truncE (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y₀ : (pqAuthSigAndDdhIface.cod g).denote)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    (h0 : AuSigDdhShortY g x y₀) :
    AuSigDdhShortY g x ((truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)).eval (.cons y₀ ρ)) := by
  let y := (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)).eval (.cons y₀ ρ)
  have hle : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g) y).length ≤
      (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g) y₀).length :=
    layEnc_truncE_le (pqAuthSigDdhAnsBridge.codLay g) (.var .zero) (.cons y₀ ρ)
  have hsp0 := pqAuthSigDdhAnsBridge.pair_encode_split g x y₀
  have hsp := pqAuthSigDdhAnsBridge.pair_encode_split g x y
  unfold AuSigDdhShortY ShortAnsAt at h0 ⊢
  change (BitCodec.encode
      (⟨pqAuthSigDdhAnsBridge.toQ g x, pqAuthSigDdhAnsBridge.ansFwd g x y₀⟩ :
        Σ q' : (primSpec + sigAndDdhSpec).Domain, (primSpec + sigAndDdhSpec).Range q')).length ≤
    (BitCodec.encode (pqAuthSigDdhAnsBridge.toQ g x)).length +
      pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ g x) at h0
  change (BitCodec.encode
      (⟨pqAuthSigDdhAnsBridge.toQ g x, pqAuthSigDdhAnsBridge.ansFwd g x y⟩ :
        Σ q' : (primSpec + sigAndDdhSpec).Domain, (primSpec + sigAndDdhSpec).Range q')).length ≤
    (BitCodec.encode (pqAuthSigDdhAnsBridge.toQ g x)).length +
      pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ g x)
  rw [hsp0, List.length_append] at h0
  rw [hsp, List.length_append]
  omega

private noncomputable abbrev guardSim {w : ℕ} (hw : 0 < w) (A : AnsPred pqAuthSigAndDdhIface)
    {α : Type}
    (Z : OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) α) :
    OracleComp (unifSpec + specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget) (Option α) :=
  simulateQ (auSigDdhRestrictImpl w hw)
    (simulateQ (ansGuard (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (reSampAns (pqBaseSampFn w hw) A)) Z).run

private def GuardSub {w : ℕ} (hw : 0 < w) (A : AnsPred pqAuthSigAndDdhIface) {α : Type}
    (Z₁ Z₂ :
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) α) :
    Prop :=
  support (guardSim hw A Z₁) ⊆ support (guardSim hw A Z₂)

private theorem guardSim_bind {w : ℕ} (hw : 0 < w) (A : AnsPred pqAuthSigAndDdhIface) {α β : Type}
    (Z : OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) α)
    (k : α →
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) β) :
    guardSim hw A (Z >>= k) =
      guardSim hw A Z >>= fun o =>
        match o with
        | none => pure none
        | some x => guardSim hw A (k x) := by
  unfold guardSim
  rw [simulateQ_bind, OptionT.run_bind]
  dsimp only [Option.elimM]
  rw [simulateQ_bind]
  refine bind_congr fun o => ?_
  cases o <;> simp

private theorem GuardSub.refl {w : ℕ} {hw : 0 < w} {A : AnsPred pqAuthSigAndDdhIface} {α : Type}
    (Z : OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) α) :
    GuardSub hw A Z Z :=
  Set.Subset.rfl

private theorem GuardSub.bind {w : ℕ} {hw : 0 < w} {A : AnsPred pqAuthSigAndDdhIface} {α β : Type}
    {Z₁ Z₂ :
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) α}
    {k₁ k₂ : α →
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) β}
    (hZ : GuardSub hw A Z₁ Z₂) (hk : ∀ x, GuardSub hw A (k₁ x) (k₂ x)) :
    GuardSub hw A (Z₁ >>= k₁) (Z₂ >>= k₂) := by
  intro o ho
  rw [guardSim_bind] at ho ⊢
  rw [mem_support_bind_iff] at ho ⊢
  obtain ⟨o₀, ho₀, ho'⟩ := ho
  refine ⟨o₀, hZ ho₀, ?_⟩
  cases o₀ with
  | none => exact ho'
  | some x => exact hk x ho'

private theorem GuardSub.map {w : ℕ} {hw : 0 < w} {A : AnsPred pqAuthSigAndDdhIface} {α β : Type}
    (f : α → β)
    {Z₁ Z₂ :
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) α}
    (hZ : GuardSub hw A Z₁ Z₂) :
    GuardSub hw A (f <$> Z₁) (f <$> Z₂) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact GuardSub.bind hZ fun _ => GuardSub.refl _

private theorem GuardSub.iterM {w : ℕ} {hw : 0 < w} {A : AnsPred pqAuthSigAndDdhIface} {α : Type}
    {f₁ f₂ : α →
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) α}
    (hf : ∀ a, GuardSub hw A (f₁ a) (f₂ a)) :
    ∀ (n : ℕ) (a : α), GuardSub hw A (iterM f₁ n a) (iterM f₂ n a)
  | 0, _ => GuardSub.refl _
  | n + 1, a => GuardSub.bind (hf a) fun a' => GuardSub.iterM hf n a'

private theorem GuardSub.findML {w : ℕ} {hw : 0 < w} {A : AnsPred pqAuthSigAndDdhIface} {α : Type}
    {p₁ p₂ : α →
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) Bool}
    (hp : ∀ a, GuardSub hw A (p₁ a) (p₂ a)) :
    ∀ (l : List α), GuardSub hw A (findML p₁ l) (findML p₂ l)
  | [] => GuardSub.refl _
  | x :: xs => GuardSub.bind (hp x) fun b => by
      cases b
      · exact GuardSub.findML hp xs
      · exact GuardSub.refl _

private theorem GuardSub.anyML {w : ℕ} {hw : 0 < w} {A : AnsPred pqAuthSigAndDdhIface} {α : Type}
    {p₁ p₂ : α →
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) Bool}
    (hp : ∀ a, GuardSub hw A (p₁ a) (p₂ a)) :
    ∀ (l : List α), GuardSub hw A (anyML p₁ l) (anyML p₂ l)
  | [] => GuardSub.refl _
  | x :: xs => GuardSub.bind (hp x) fun b => by
      cases b
      · exact GuardSub.anyML hp xs
      · exact GuardSub.refl _

private theorem GuardSub.mapML {w : ℕ} {hw : 0 < w} {A : AnsPred pqAuthSigAndDdhIface}
    {α β : Type}
    {f₁ f₂ : α →
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) β}
    (hf : ∀ a, GuardSub hw A (f₁ a) (f₂ a)) :
    ∀ (l : List α), GuardSub hw A (mapML f₁ l) (mapML f₂ l)
  | [] => GuardSub.refl _
  | x :: xs => GuardSub.bind (hf x) fun _ =>
      GuardSub.bind (GuardSub.mapML hf xs) fun _ => GuardSub.refl _

private theorem GuardSub.consumeFirstML {w : ℕ} {hw : 0 < w} {A : AnsPred pqAuthSigAndDdhIface}
    {α : Type}
    {p₁ p₂ : α →
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) Bool}
    (mark : α → α) (hp : ∀ a, GuardSub hw A (p₁ a) (p₂ a)) :
    ∀ (l : List α), GuardSub hw A (consumeFirstML p₁ mark l) (consumeFirstML p₂ mark l)
  | [] => GuardSub.refl _
  | x :: xs => GuardSub.bind (hp x) fun b => by
      cases b
      · exact GuardSub.bind (GuardSub.consumeFirstML mark hp xs) fun _ => GuardSub.refl _
      · exact GuardSub.refl _

private theorem GuardSub.foldML {w : ℕ} {hw : 0 < w} {A : AnsPred pqAuthSigAndDdhIface}
    {α β : Type}
    {f₁ f₂ : α → β →
      OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) β}
    (hf : ∀ a b, GuardSub hw A (f₁ a b) (f₂ a b)) :
    ∀ (b : β) (l : List α), GuardSub hw A (foldML f₁ b l) (foldML f₂ b l)
  | _, [] => GuardSub.refl _
  | b, x :: xs => GuardSub.bind (hf x b) fun b' => GuardSub.foldML hf b' xs

open Classical in
private theorem guardSim_query {w : ℕ} (hw : 0 < w) (A : AnsPred pqAuthSigAndDdhIface)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote) :
    guardSim hw A
      (query (spec := unifSpec +
          wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) (.inr ⟨g, x⟩) :
        OracleComp (unifSpec +
          wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)))
          (pqAuthSigAndDdhIface.cod g).denote) =
      auSigDdhRestrictImpl w hw (.inr ⟨g, x⟩) >>= fun y =>
        if A g x y then pure (some y) else pure none := by
  let J := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
  let A' : AnsPred J := reSampAns (pqBaseSampFn w hw) A
  unfold guardSim
  change simulateQ (auSigDdhRestrictImpl w hw)
    (simulateQ (ansGuard J A')
      (liftM ((unifSpec + wireSpec J).query (Sum.inr ⟨g, x⟩)) >>= pure)).run = _
  rw [run_simulateQ_ansGuard_inr, simulateQ_bind, simulateQ_spec_query]
  refine bind_congr fun y => ?_
  by_cases hAy : A g x y <;> simp [A', reSampAns, hAy]

open Classical in
private theorem guardSub_truncQ_query {w cap : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag) (hg : KiTruncTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) :
    GuardSub hw (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap))
      (wireEval (reSampC (pqBaseSampFn w hw) (truncQ (.query g e))) ρ)
      (wireEval (reSampC (pqBaseSampFn w hw) (.query g e)) ρ) := by
  let x := e.eval ρ
  unfold GuardSub
  intro o ho
  dsimp only [truncQ, reSampC, wireEval] at ho ⊢
  rw [guardSim_bind, guardSim_query] at ho
  rw [guardSim_query]
  rw [mem_support_bind_iff] at ho ⊢
  obtain ⟨o₀, ho₀, ho'⟩ := ho
  rw [mem_support_bind_iff] at ho₀
  obtain ⟨y₀, hy₀, ho₀'⟩ := ho₀
  by_cases hAy₀ : nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap) g (e.eval ρ) y₀
  · simp only [hAy₀, ↓reduceIte, support_pure, Set.mem_singleton_iff] at ho₀'
    subst ho₀'
    simp only [guardSim, simulateQ_pure, OptionT.run_pure, support_pure,
      Set.mem_singleton_iff] at ho'
    subst ho'
    let y := (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)).eval (.cons y₀ ρ)
    have hyS : AuSigDdhShortY g x y :=
      auSigDdhShortY_truncE g x y₀ ρ (auSigDdhRestrictImpl_shortY' hw g x y₀ hy₀)
    have hyMem : y ∈ support (auSigDdhRestrictImpl w hw (.inr ⟨g, x⟩)) :=
      mem_support_auSigDdhRestrictImpl_of_shortY hw g x y hyS
    have hAy : nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap) g (e.eval ρ) y := by
      rcases g with (t | t) | (m | u)
      · exact auAuthSigDdhCapG_of_shortAnsAt (.inl (.inl t)) x y hyS (fun hv => by cases hv)
      · exact hg.elim
      · exact auAuthSigDdhCapG_of_shortAnsAt (.inr (.inl m)) x y hyS (fun hv => by cases hv)
      · exact hg.elim
    exact ⟨y, hyMem, by simp [hAy, y]⟩
  · simp only [hAy₀, ↓reduceIte, support_pure, Set.mem_singleton_iff] at ho₀'
    subst ho₀'
    simp only [support_pure, Set.mem_singleton_iff] at ho'
    subst ho'
    exact ⟨y₀, hy₀, by simp [hAy₀]⟩

private theorem guardSub_canonKiTruncQuery (W : CanonWidths) {w cap : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) :
    GuardSub hw (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap))
      (wireEval (reSampC (pqBaseSampFn w hw) (canonKiTruncQuery W g e)) ρ)
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthSigDdhQuery W g e)) ρ) := by
  rcases g with (t | t) | (m | ⟨⟩)
  · cases t <;>
      dsimp only [canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery] <;>
      exact guardSub_truncQ_query hw (.inl (.inl _)) trivial _ ρ
  · exact GuardSub.refl _
  · dsimp only [canonKiTruncQuery, canonAuthSigDdhQuery]
    exact guardSub_truncQ_query hw (.inr (.inl W.sig)) trivial _ ρ
  · exact GuardSub.refl _

/-- Every `Bool` answer is in the support of `auSigDdhRestrictImpl` on `.isCanonical` and passes
`auAuthSigDdhCapG cap` (fixed 1-bit layout, `≤ 2 ^ 17`). -/
private theorem boolFull_isCanonical {w cap : ℕ} (hw : 0 < w)
    (x : (pqAuthSigAndDdhIface.dom (Sum.inl (Sum.inl .isCanonical))).denote)
    (y : (pqAuthSigAndDdhIface.cod (Sum.inl (Sum.inl .isCanonical))).denote) :
    y ∈ support (auSigDdhRestrictImpl w hw (.inr ⟨Sum.inl (Sum.inl .isCanonical), x⟩)) ∧
      nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)
        (Sum.inl (Sum.inl .isCanonical)) x y := by
  have hS : AuSigDdhShortY (Sum.inl (Sum.inl .isCanonical)) x y := by
    unfold AuSigDdhShortY ShortAnsAt
    rw [pqAuthSigDdhAnsBridge.pair_encode_split, List.length_append]
    let b : Bool := y
    have hb :
        (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay (Sum.inl (Sum.inl .isCanonical))) y).length =
        (layEnc sEnc (Lay.bool (S := pqAtomicSig)) b).length := rfl
    have hB : pqChalAnsBudget (X := sigAndDdhSpec)
        (pqAuthSigDdhAnsBridge.toQ (Sum.inl (Sum.inl .isCanonical)) x) = 2 ^ 17 := rfl
    rw [hb, Native.PqAnsBridge.bool_layEnc, hB]
    have : (BitCodec.encode b).length ≤ 2 ^ 17 := by cases b <;> decide
    omega
  exact ⟨mem_support_auSigDdhRestrictImpl_of_shortY hw _ x y hS,
    auAuthSigDdhCapG_of_shortAnsAt _ x y hS (fun hv => by cases hv)⟩

/-- Every `Bool` answer is in the support of `auSigDdhRestrictImpl` on `.ddh` and passes
`auAuthSigDdhCapG cap` (fixed 1-bit layout, `≤ 2 ^ 17`). -/
private theorem boolFull_ddh {w cap : ℕ} (hw : 0 < w)
    (x : (pqAuthSigAndDdhIface.dom (Sum.inr (Sum.inr ()))).denote)
    (y : (pqAuthSigAndDdhIface.cod (Sum.inr (Sum.inr ()))).denote) :
    y ∈ support (auSigDdhRestrictImpl w hw (.inr ⟨Sum.inr (Sum.inr ()), x⟩)) ∧
      nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap) (Sum.inr (Sum.inr ())) x y := by
  have hS : AuSigDdhShortY (Sum.inr (Sum.inr ())) x y := by
    unfold AuSigDdhShortY ShortAnsAt
    rw [pqAuthSigDdhAnsBridge.pair_encode_split, List.length_append]
    let b : Bool := y
    have hb : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay (Sum.inr (Sum.inr ()))) y).length =
        (layEnc sEnc (Lay.bool (S := pqAtomicSig)) b).length := rfl
    have hB : pqChalAnsBudget (X := sigAndDdhSpec)
        (pqAuthSigDdhAnsBridge.toQ (Sum.inr (Sum.inr ())) x) = 2 ^ 17 := rfl
    rw [hb, Native.PqAnsBridge.bool_layEnc, hB]
    have : (BitCodec.encode b).length ≤ 2 ^ 17 := by cases b <;> decide
    omega
  exact ⟨mem_support_auSigDdhRestrictImpl_of_shortY hw _ x y hS,
    auAuthSigDdhCapG_of_shortAnsAt _ x y hS (fun hv => by cases hv)⟩

open Classical in
/-- A query on a tag whose every answer is admissible (in support and `A`-accepted, for every
input), post-processed by any `f`, is `GuardSub`-dominated by the same tag queried on any input. -/
private theorem guardSub_query_map_of_full {w : ℕ} (hw : 0 < w) (A : AnsPred pqAuthSigAndDdhIface)
    (g : pqAuthSigAndDdhIface.Tag) (x x' : (pqAuthSigAndDdhIface.dom g).denote)
    (f : (pqAuthSigAndDdhIface.cod g).denote → (pqAuthSigAndDdhIface.cod g).denote)
    (hfull : ∀ (x₀ : (pqAuthSigAndDdhIface.dom g).denote) (y : (pqAuthSigAndDdhIface.cod g).denote),
      y ∈ support (auSigDdhRestrictImpl w hw (.inr ⟨g, x₀⟩)) ∧ A g x₀ y) :
    GuardSub hw A
      ((query (spec := unifSpec +
          wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) (.inr ⟨g, x'⟩) :
        OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)))
          (pqAuthSigAndDdhIface.cod g).denote) >>= fun y => pure (f y))
      (query (spec := unifSpec +
          wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))) (.inr ⟨g, x⟩) :
        OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)))
          (pqAuthSigAndDdhIface.cod g).denote) := by
  intro o ho
  rw [guardSim_bind, guardSim_query, mem_support_bind_iff] at ho
  obtain ⟨o₀, ho₀, ho'⟩ := ho
  rw [mem_support_bind_iff] at ho₀
  obtain ⟨y₀, hy₀, ho₀'⟩ := ho₀
  have hAy₀ : A g x' y₀ := (hfull x' y₀).2
  simp only [hAy₀, ↓reduceIte, support_pure, Set.mem_singleton_iff] at ho₀'
  subst ho₀'
  simp only [guardSim, simulateQ_pure, OptionT.run_pure, support_pure,
    Set.mem_singleton_iff] at ho'
  subst ho'
  rw [guardSim_query, mem_support_bind_iff]
  exact ⟨f y₀, (hfull x (f y₀)).1, by simp [(hfull x (f y₀)).2]⟩

private theorem guardSub_canonAuTruncQuery (W : CanonWidths) {w cap : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) :
    GuardSub hw (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap))
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuTruncQuery W g e)) ρ)
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthSigDdhQuery W g e)) ρ) := by
  rcases g with (t | t) | (m | u)
  · cases t with
    | isCanonical =>
      dsimp only [canonAuTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery, reSampC, wireEval]
      simp only [pure_bind]
      exact guardSub_query_map_of_full hw _ _ _ _ _ (boolFull_isCanonical hw)
    | _ => exact guardSub_canonKiTruncQuery W hw _ e ρ
  · exact guardSub_canonKiTruncQuery W hw _ e ρ
  · exact guardSub_canonKiTruncQuery W hw _ e ρ
  · cases u
    dsimp only [canonAuTruncQuery, canonAuthSigDdhQuery, reSampC, wireEval]
    simp only [pure_bind]
    exact guardSub_query_map_of_full hw _ _ _ _ _ (boolFull_ddh hw)

private theorem guardSub_canonAuTruncC (W : CanonWidths) {w cap : ℕ} (hw : 0 < w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (ρ : Env Γ),
      GuardSub hw (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap))
        (wireEval (reSampC (pqBaseSampFn w hw) (canonAuTruncC W c)) ρ)
        (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthSigDdhC W c)) ρ)
  | _, _, .ret _, _ => GuardSub.refl _
  | _, _, .sample _ _, _ => GuardSub.refl _
  | _, _, .query g e, ρ => guardSub_canonAuTruncQuery W hw g e ρ
  | _, _, .bind c k, ρ =>
      GuardSub.bind (guardSub_canonAuTruncC W hw c ρ) fun x =>
        guardSub_canonAuTruncC W hw k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      dsimp only [canonAuTruncC, canonAuthSigDdhC, mapQueryComp, reSampC, wireEval]
      split
      · exact guardSub_canonAuTruncC W hw c ρ
      · exact guardSub_canonAuTruncC W hw d ρ
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [canonAuTruncC, canonAuthSigDdhC, mapQueryComp, reSampC, wireEval]
      split
      · exact guardSub_canonAuTruncC W hw n ρ
      · exact guardSub_canonAuTruncC W hw s _
  | _, _, .caseSum e l r, ρ => by
      dsimp only [canonAuTruncC, canonAuthSigDdhC, mapQueryComp, reSampC, wireEval]
      split
      · exact guardSub_canonAuTruncC W hw l _
      · exact guardSub_canonAuTruncC W hw r _
  | _, _, .iter n e body, ρ =>
      GuardSub.iterM (fun a => guardSub_canonAuTruncC W hw body (.cons a ρ)) n _
  | _, _, .findM K l p, ρ =>
      GuardSub.findML (fun x => guardSub_canonAuTruncC W hw p (.cons x ρ)) _
  | _, _, .anyM K l p, ρ =>
      GuardSub.anyML (fun x => guardSub_canonAuTruncC W hw p (.cons x ρ)) _
  | _, _, .mapM K l g, ρ =>
      GuardSub.mapML (fun x => guardSub_canonAuTruncC W hw g (.cons x ρ)) _
  | _, _, .consumeFirstM K l p mk, ρ =>
      GuardSub.consumeFirstML _ (fun x => guardSub_canonAuTruncC W hw p (.cons x ρ)) _
  | _, _, .foldM K l z g, ρ =>
      GuardSub.foldML (fun x acc => guardSub_canonAuTruncC W hw g (.cons x (.cons acc ρ))) _ _

private theorem guardSub_wireHandlerImpl_au {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {σt : Ty pqAtomicSig} {w cap : ℕ} (hw : 0 < w)
    (W : CanonWidths) (h : Comp pqAtomicOps pqAuthSigAndDdhIface [σt, Cd.Q] (.prod Cd.R σt))
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (s0 : σt.denote),
      GuardSub hw (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap))
        ((simulateQ
            (wireHandlerImpl (C := Cd) (reSampC (pqBaseSampFn w hw) (canonAuTruncC W h)))
            oa).run s0)
        ((simulateQ
            (wireHandlerImpl (C := Cd) (reSampC (pqBaseSampFn w hw) (canonAuthSigDdhC W h)))
            oa).run s0) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; exact GuardSub.refl _
  | query_bind t mx ih =>
    intro s0
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      StateT.run_bind]
    refine GuardSub.bind ?_ fun p => ih p.1 p.2
    rcases t with u | t
    · exact GuardSub.refl _
    · dsimp only [wireHandlerImpl, StateT.run]
      exact GuardSub.map _ (guardSub_canonAuTruncC W hw h (.cons s0 (.cons (Cd.qenc t) .nil)))

private theorem guardSub_canonAuTruncR {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) {w cap : ℕ} (hw : 0 < w)
    (R0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    GuardSub hw (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap))
      (wireRedR (reSampR (pqBaseSampFn w hw) (canonAuTruncR W R0)) Adv x)
      (wireRedR (reSampR (pqBaseSampFn w hw) (canonAuthSigDdhR W R0)) Adv x) := by
  unfold wireRedR wireRed
  dsimp only [reSampR, canonAuTruncR, canonAuthSigDdhR, mapQueryRed]
  refine GuardSub.bind (guardSub_canonAuTruncC W hw R0.init (.cons x .nil)) fun p => ?_
  refine GuardSub.bind (guardSub_wireHandlerImpl_au hw W R0.handle (Adv p.1) p.2) fun q => ?_
  exact guardSub_canonAuTruncC W hw R0.finish (.cons q.2 (.cons q.1 .nil))

/-- **Universal `ImplAnsOK` monotonicity from `canonAuthSigDdhR` to `canonAuTruncR`:**
post-composing `KiTruncTag` answers with declared-width `truncE` preserves `ShortAnsAt
pqChalAnsBudget` and `auAuthSigDdhCapG cap`, and the 32-byte input guards on `.isCanonical` /
`.ddh` keep `Bool` answers (always admissible), so `canonAuTruncR W R0` never faults `ansGuard`
whenever `canonAuthSigDdhR W R0` never faults `ansGuard`. -/
theorem implAnsOK_canonAuTruncR_of_canonAuthSigDdhR {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) {w cap : ℕ} (hw : 0 < w)
    (R0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (hOK : ImplAnsOK (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (auSigDdhRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)))
      (wireRedR (reSampR (pqBaseSampFn w hw) (canonAuthSigDdhR W R0)) Adv x)) :
    ImplAnsOK (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (auSigDdhRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)))
      (wireRedR (reSampR (pqBaseSampFn w hw) (canonAuTruncR W R0)) Adv x) :=
  fun o ho => hOK o (guardSub_canonAuTruncR W hw R0 Adv x ho)

/-- **Unconditional parametric-`cap` `ImplAnsOK` discharger for T-arm `Auth.sig` (`canonAuTSigR`)**
from `AllGameQueriesFit n` and `authMinAnsCap n ≤ cap` (**zero** `n ≤ ramWireMax` assumption). -/
theorem au_tSig_implAnsOK_cap (S : Setup) (b : QueryBudget) {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap) (pk : Bytes) (hpk : SigInHonest pk)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    ImplAnsOK (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (auSigDdhRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)))
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))))
        (fun _ => oa) pk) :=
  implAnsOK_canonAuTruncR_of_canonAuthSigDdhR tightWidths hw
    (clampIn1 (a1s2KindProgH S b)) (fun _ => oa) pk
    (au_sig_implAnsOK_cap S b hw hcap pk hpk hFit)

/-- **Unconditional parametric-`cap` `ImplAnsOK` discharger for T-arm `Auth.gdh` (`canonAuTGdhR`)**
from `AllGameQueriesFit n` and `authMinAnsCap n ≤ cap` (**zero** `n ≤ ramWireMax` assumption). -/
theorem au_tGdh_implAnsOK_cap (S : Setup) (b : QueryBudget) {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap) (x : Bytes × Bytes) (hx : GdhInHonest x)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    ImplAnsOK (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (auSigDdhRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)))
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b))))
        (fun _ => oa) x) :=
  implAnsOK_canonAuTruncR_of_canonAuthSigDdhR tightWidths hw
    (clampIn1 (a1g2KindProgH S b)) (fun _ => oa) x
    (au_gdh_implAnsOK_cap S b hw hcap x hx hFit)

end TruncImplAnsOK

/-! ## 2. Parametric-`cap` `queryCaps` & Zero-Residual `AuthSigQCT` / `AuthGdhQCT` / `AuthCpaQC` -/

section AuthTQueryCaps

set_option allowUnsafeReducibility true
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface

private theorem a1s2_clamp_eval_bounds_t (S : Setup) (b : QueryBudget)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hAdvOK : AuthAdvOK S b oa)
    (pk : Bytes) (i : Fin 3) :
    ((clampIn1 (a1s2KindProgH S b)).eval (fun _ => oa) pk).IsQueryBoundP
      (fun t => assocPred (sigChalPreds i) t = true)
      (![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b] i) := by
  let A : BoundedAdv (AuthAdversary S) b := ⟨⟨oa⟩, hAdvOK⟩
  rw [clampIn1_eval_eq_clamped]
  let pk' := clampFixedVal (PB 32) pk
  rcases i with ⟨_ | _ | _ | _, hn⟩
  · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
      (a1s2KindProgH_sigBounded S b A pk')
    rcases t with (_ | _) | (_ | _) <;> exact ht
  · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
      (a1s2KindProgH_ddhBounded S b A pk')
    rcases t with (_ | _) | (_ | _) <;> exact ht
  · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
      (a1s2KindProgH_primBounded_gdhPrimQueryBudget S b A pk')
    rcases t with (_ | _) | (_ | _) <;> exact ht
  · omega

private theorem a1g2_clamp_eval_bounds_t (S : Setup) (b : QueryBudget)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hAdvOK : AuthAdvOK S b oa)
    (x : Bytes × Bytes) (i : Fin 3) :
    ((clampIn1 (a1g2KindProgH S b)).eval (fun _ => oa) x).IsQueryBoundP
      (fun t => assocPred (gdhChalPreds i) t = true)
      (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] i) := by
  let A : BoundedAdv (AuthAdversary S) b := ⟨⟨oa⟩, hAdvOK⟩
  rw [clampIn1_eval_eq_clamped]
  let uv' := clampFixedVal (.prod (PB 32) (PB 32)) x
  rcases i with ⟨_ | _ | _ | _, hn⟩
  · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
      (a1g2KindProgH_ddhBounded S b A uv'.1 uv'.2)
    rcases t with (_ | _) | (_ | _) <;> exact ht
  · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
      (a1g2KindProgH_sigBounded S b A uv'.1 uv'.2)
    rcases t with (_ | _) | (_ | _) <;> exact ht
  · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
      (a1g2KindProgH_primBounded_gdhPrimQueryBudget S b A uv'.1 uv'.2)
    rcases t with (_ | _) | (_ | _) <;> exact ht
  · omega

/-- `P` cannot tell apart two `.isCanonical` inputs (so the 32-byte guard's input substitution
`pk ↦ []` preserves every `P`-query count). -/
private def AuCanonPInv (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) : Prop :=
  ∀ x x' : (pqAuthSigAndDdhIface.dom (Sum.inl (Sum.inl .isCanonical))).denote,
    P (pqAuthSigAndDdhIface.enc (Sum.inl (Sum.inl .isCanonical)) x') ↔
      P (pqAuthSigAndDdhIface.enc (Sum.inl (Sum.inl .isCanonical)) x)

/-- `P` cannot tell apart two `.ddh` inputs (so the 32-byte guard's input substitution
`(X, Y, Z) ↦ ([], [], Z)` preserves every `P`-query count). -/
private def AuDdhPInv (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) : Prop :=
  ∀ x x' : (pqAuthSigAndDdhIface.dom (Sum.inr (Sum.inr ()))).denote,
    P (pqAuthSigAndDdhIface.enc (Sum.inr (Sum.inr ())) x') ↔
      P (pqAuthSigAndDdhIface.enc (Sum.inr (Sum.inr ())) x)

private theorem sigChalPreds_auCanonPInv (i : Fin 3) :
    AuCanonPInv (fun t => assocPred (sigChalPreds i) t = true) := by
  intro x x'
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> exact Iff.rfl

private theorem sigChalPreds_auDdhPInv (i : Fin 3) :
    AuDdhPInv (fun t => assocPred (sigChalPreds i) t = true) := by
  intro x x'
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> exact Iff.rfl

private theorem gdhChalPreds_auCanonPInv (i : Fin 3) :
    AuCanonPInv (fun t => assocPred (gdhChalPreds i) t = true) := by
  intro x x'
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> exact Iff.rfl

private theorem gdhChalPreds_auDdhPInv (i : Fin 3) :
    AuDdhPInv (fun t => assocPred (gdhChalPreds i) t = true) := by
  intro x x'
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> exact Iff.rfl

/-- One-query CPS transfer: replacing query `q` by a `P`-equivalent query `q'`, whose answers are
post-processed by `F` with every `F`-value reachable through `G` on `q`, preserves the bound. -/
private theorem query_bind_isQueryBoundP_transfer_au {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {γ β : Type} (q q' : ι) (hq : P q' ↔ P q)
    (G : T.Range q → γ) (F : T.Range q' → γ) (hsurj : ∀ u', ∃ u, G u = F u')
    (k₁ k₂ : γ → OracleComp T β)
    (hk : ∀ a N, (k₂ a).IsQueryBoundP P N → (k₁ a).IsQueryBoundP P N) (M : ℕ)
    (h : ((liftM (T.query q) : OracleComp T (T.Range q)) >>= fun u => k₂ (G u)).IsQueryBoundP P M) :
    ((liftM (T.query q') : OracleComp T (T.Range q')) >>= fun u => k₁ (F u)).IsQueryBoundP P M := by
  rw [isQueryBoundP_query_bind_iff] at h ⊢
  refine ⟨?_, fun u' => ?_⟩
  · rcases h.1 with h1 | h1
    · exact Or.inl fun hp => h1 (hq.mp hp)
    · exact Or.inr h1
  · obtain ⟨u, hu⟩ := hsurj u'
    have h2 := h.2 u
    rw [hu] at h2
    by_cases hp : P q
    · have hp' : P q' := hq.mpr hp
      simp only [hp, hp', ↓reduceIte] at h2 ⊢
      exact hk _ _ h2
    · have hp' : ¬ P q' := fun h' => hp (hq.mp h')
      simp only [hp, hp', ↓reduceIte] at h2 ⊢
      exact hk _ _ h2

/-- Per-query CPS step for `canonAuTruncQuery`: the 32-byte guards on `.isCanonical` / `.ddh`
substitute the query input only, which `P` cannot see (`AuCanonPInv`, `AuDdhPInv`). -/
private theorem canonAuTruncQuery_bind_isQueryBoundP (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hPc : AuCanonPInv P) (hPd : AuDdhPInv P)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (hg : QueriesIn (AuthSigDdhTagInRange W) (Comp.query (I := pqAuthSigAndDdhIface) g e))
    (ρ : Env Γ) {β : Type}
    (k₁ k₂ : (pqAuthSigAndDdhIface.cod g).denote → OracleComp (PrimBaseSpec + sigAndDdhSpec) β)
    (hk : ∀ a N, (k₂ a).IsQueryBoundP P N → (k₁ a).IsQueryBoundP P N) (M : ℕ)
    (h : ((Comp.query (I := pqAuthSigAndDdhIface) g e).eval ρ >>= k₂).IsQueryBoundP P M) :
    ((canonAuTruncQuery W g e).eval ρ >>= k₁).IsQueryBoundP P M := by
  rcases g with (t | t) | (m | u)
  · cases t with
    | isCanonical =>
      change ((pqAuthSigAndDdhIface.dec (Sum.inl (Sum.inl .isCanonical)) (e.eval ρ) <$>
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query
            (pqAuthSigAndDdhIface.enc (Sum.inl (Sum.inl .isCanonical)) (e.eval ρ))) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= k₂).IsQueryBoundP P M at h
      rw [bind_map_left] at h
      simp only [canonAuTruncQuery, Comp.eval, pure_bind, bind_assoc, bind_map_left]
      exact query_bind_isQueryBoundP_transfer_au P _ _ (hPc _ _) _ _
        (fun _ => PqCanonKiQueryCaps.pqAuthSigAndDdhIface_dec_surj _ _ _) k₁ k₂ hk M h
    | _ => exact PqCanonKiQueryCaps.canonKiTruncQuery_qble W P _ e hg ρ k₁ k₂ hk M h
  · exact PqCanonKiQueryCaps.canonKiTruncQuery_qble W P _ e hg ρ k₁ k₂ hk M h
  · exact PqCanonKiQueryCaps.canonKiTruncQuery_qble W P _ e hg ρ k₁ k₂ hk M h
  · cases u
    change ((pqAuthSigAndDdhIface.dec (Sum.inr (Sum.inr ())) (e.eval ρ) <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query
          (pqAuthSigAndDdhIface.enc (Sum.inr (Sum.inr ())) (e.eval ρ))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= k₂).IsQueryBoundP P M at h
    rw [bind_map_left] at h
    simp only [canonAuTruncQuery, Comp.eval, pure_bind, bind_assoc, bind_map_left]
    exact query_bind_isQueryBoundP_transfer_au P _ _ (hPd _ _) _ _
      (fun _ => PqCanonKiQueryCaps.pqAuthSigAndDdhIface_dec_surj _ _ _) k₁ k₂ hk M h

/-- **Exact `IsQueryBoundP` preservation under `canonAuTruncR`:** pure declared-width answer
truncation (`truncE`) on `PTag`/`sign` answers preserves every coin-ignoring `IsQueryBoundP`
bound `1:1`. -/
private theorem canonAuTruncR_eval_isQueryBoundP {κ : Type} {G : OracleSpec κ}
    {C : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hP0 : ∀ u, ¬ P (.inl (.inl u))) (hPc : AuCanonPInv P) (hPd : AuDdhPInv P)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G C rIn aIn aOut out)
    (hQ : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) {M : ℕ}
    (hR : (R.eval Adv x).IsQueryBoundP P M) :
    ((canonAuTruncR W R).eval Adv x).IsQueryBoundP P M := by
  let tr : PqCanonKiQueryCaps.CompStructTrans (O := pqAtomicOps)
      pqAuthSigAndDdhIface pqAuthSigAndDdhIface :=
    ⟨canonAuTruncC W, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
     fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
     fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hC : ∀ {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      QueriesIn (AuthSigDdhTagInRange W) c → ∀ ρ,
        PqCanonKiQueryCaps.QBLe P ((canonAuTruncC W c).eval ρ) (c.eval ρ) :=
    fun c hUc ρ => PqCanonKiQueryCaps.compTrans_qble P (AuthSigDdhTagInRange W) tr
      (fun s e ρ _ k₁ k₂ hk M h => by
        have hfwd : pqAuthSigAndDdhIface.fwdU = fun u =>
            (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl u)) :
              OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) := rfl
        change (simulateQ pqAuthSigAndDdhIface.fwdU
          (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ)) >>= k₂).IsQueryBoundP P M at h
        change (simulateQ pqAuthSigAndDdhIface.fwdU
          (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ)) >>= k₁).IsQueryBoundP P M
        rw [hfwd, PqCanonKiQueryCaps.simulateQ_coin_bind_isQueryBoundP_iff P hP0] at h ⊢
        exact fun a ha => hk a M (h a ha))
      (fun g e hg ρ _ k₁ k₂ hk M h => canonAuTruncQuery_bind_isQueryBoundP W P hPc hPd g e hg ρ k₁ k₂ hk M h)
      c hUc ρ
  exact PqCanonKiQueryCaps.redTrans_eval_isQueryBoundP (fun _ => rfl) (fun _ => rfl) P hP0 R
    (canonAuTruncC W R.init) (canonAuTruncC W R.handle) (canonAuTruncC W R.finish)
    (hC R.init hQ.init) (hC R.handle hQ.handle) (hC R.finish hQ.finish) Adv x hR

private theorem au_tSig_queryCaps_along {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    (Ans : AnsPred pqAuthSigAndDdhIface)
    {Rsig : OracleRAMTransducer} {pk : Bytes}
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (_hAdv : AdvGameBounded (sigWire (authGame S)).game b.q_total (authKindCounts b) n oa)
    (hAdvOK : AuthAdvOK S b oa)
    (hSim : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) Ans
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))
      (sigWire (authGame S)) Rsig w b.q_total oa pk)
    (hOK : ImplAnsOK (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (auSigDdhRestrictImpl w hw) (reSampAns (pqBaseSampFn w hw) Ans)
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))) (fun _ => oa) pk)) :
    ∀ j : Fin 3,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (Rsig.evalKernel w RAMMacros.none (sigWire (authGame S)) (fun _ => oa) pk b.q_total))
        (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (sigChalPreds j) q = true)
        (![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b] j) := by
  intro j
  let fs := pqBaseSampFn w hw
  have hInR := redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b)
  have hEv := a1s2_clamp_eval_bounds_t S b hAdvOK pk
  unfold auSigDdhRestrictImpl at hOK
  generalize clampIn1 (a1s2KindProgH S b) = R0 at hSim hOK hInR hEv
  refine res1_assoc_queryCaps_along (pqAuthSigDdhWireSecW tightWidths)
    pqAuthSigDdh_tight_wireCompat fs Ans
    (canonAuTruncR tightWidths R0) (sigWire (authGame S)) Rsig w b.q_total sigChalPreds
    ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
    oa pk hSim hOK (fun i => ?_) j
  exact reSampR_eval_isQueryBoundP fs (pqBaseSampFn_deq w hw)
    (fun _ => rfl) (fun t => assocPred (sigChalPreds i) t = true)
    (fun _ h => Bool.noConfusion h) (canonAuTruncR tightWidths R0) (fun _ => oa) pk
    (canonAuTruncR_eval_isQueryBoundP tightWidths
      (fun t => assocPred (sigChalPreds i) t = true)
      (fun _ h => Bool.noConfusion h) (sigChalPreds_auCanonPInv i) (sigChalPreds_auDdhPInv i) R0
          hInR (fun _ => oa) pk (hEv i))

private theorem au_tGdh_queryCaps_along {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    (Ans : AnsPred pqAuthSigAndDdhIface)
    {Rgdh : OracleRAMTransducer} {x : Bytes × Bytes}
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (_hAdv : AdvGameBounded (gdhWire (authGame S)).game b.q_total (authKindCounts b) n oa)
    (hAdvOK : AuthAdvOK S b oa)
    (hSim : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) Ans
      (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))
      (gdhWire (authGame S)) Rgdh w b.q_total oa x)
    (hOK : ImplAnsOK (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (auSigDdhRestrictImpl w hw) (reSampAns (pqBaseSampFn w hw) Ans)
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))) (fun _ => oa) x)) :
    ∀ j : Fin 3,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (Rgdh.evalKernel w RAMMacros.none (gdhWire (authGame S)) (fun _ => oa) x b.q_total))
        (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (gdhChalPreds j) q = true)
        (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] j) := by
  intro j
  let fs := pqBaseSampFn w hw
  have hInR := redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)
  have hEv := a1g2_clamp_eval_bounds_t S b hAdvOK x
  unfold auSigDdhRestrictImpl at hOK
  generalize clampIn1 (a1g2KindProgH S b) = R0 at hSim hOK hInR hEv
  refine res1_assoc_queryCaps_along (pqAuthSigDdhWireSecW tightWidths)
    pqAuthSigDdh_tight_wireCompat fs Ans
    (canonAuTruncR tightWidths R0) (gdhWire (authGame S)) Rgdh w b.q_total gdhChalPreds
    ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
    oa x hSim hOK (fun i => ?_) j
  exact reSampR_eval_isQueryBoundP fs (pqBaseSampFn_deq w hw)
    (fun _ => rfl) (fun t => assocPred (gdhChalPreds i) t = true)
    (fun _ h => Bool.noConfusion h) (canonAuTruncR tightWidths R0) (fun _ => oa) x
    (canonAuTruncR_eval_isQueryBoundP tightWidths
      (fun t => assocPred (gdhChalPreds i) t = true)
      (fun _ h => Bool.noConfusion h) (gdhChalPreds_auCanonPInv i) (gdhChalPreds_auDdhPInv i) R0
          hInR (fun _ => oa) x (hEv i))

/-- **Parametric-`cap` `queryCaps` closer for T-arm `Auth.sig` (`#4`, `PQ-AU-RES-sig` on
`canonAuTruncR`):** requires ONLY `authMinAnsCap n ≤ cap` and `KernelSim1` at
`auAuthSigDdhCapG cap` (zero `CanonDom1`, zero `ImplAnsOK` residual, zero `n ≤ ramWireMax`
assumption). -/
theorem au_tSig_queryCaps_cap {S : Setup} {b : QueryBudget} {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap)
    {Rsig : OracleRAMTransducer} {pk : Bytes} (hpk : SigInHonest pk)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (sigWire (authGame S)).game b.q_total (authKindCounts b) n oa)
    (hAdvOK : AuthAdvOK S b oa)
    (hSim : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap))
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))
      (sigWire (authGame S)) Rsig w b.q_total oa pk) :
    ∀ j : Fin 3,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (Rsig.evalKernel w RAMMacros.none (sigWire (authGame S)) (fun _ => oa) pk b.q_total))
        (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (sigChalPreds j) q = true)
        (![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b] j) :=
  au_tSig_queryCaps_along hw _ hAdv hAdvOK hSim
    (au_tSig_implAnsOK_cap S b hw hcap pk hpk hAdv.2.2)

/-- **Parametric-`cap` `queryCaps` closer for T-arm `Auth.gdh` (`#5`, `PQ-AU-RES-gdh` on
`canonAuTruncR`):** requires ONLY `authMinAnsCap n ≤ cap` and `KernelSim1` at
`auAuthSigDdhCapG cap` (zero `CanonDom1`, zero `ImplAnsOK` residual, zero `n ≤ ramWireMax`
assumption). -/
theorem au_tGdh_queryCaps_cap {S : Setup} {b : QueryBudget} {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap)
    {Rgdh : OracleRAMTransducer} {x : Bytes × Bytes} (hx : GdhInHonest x)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (gdhWire (authGame S)).game b.q_total (authKindCounts b) n oa)
    (hAdvOK : AuthAdvOK S b oa)
    (hSim : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap))
      (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))
      (gdhWire (authGame S)) Rgdh w b.q_total oa x) :
    ∀ j : Fin 3,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (Rgdh.evalKernel w RAMMacros.none (gdhWire (authGame S)) (fun _ => oa) x b.q_total))
        (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (gdhChalPreds j) q = true)
        (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] j) :=
  au_tGdh_queryCaps_along hw _ hAdv hAdvOK hSim
    (au_tGdh_implAnsOK_cap S b hw hcap x hx hAdv.2.2)

/-- **Zero-residual `AuthSigQCT S` (`#4`, `PQ-AU-RES-sig`) closer directly from
`AuthSimHoleHypsT S`.** -/
theorem authSigQCT_of_simHoles (S : Setup) (hSim : AuthSimHoleHypsT S) : AuthSigQCT S where
  ok b w n hs :=
    ⟨fun pk hpk _ oa hAGB hAdvOK =>
      au_tSig_queryCaps_cap (auSide_w_pos hs) (authMinAnsCap_le_authAnsCap hs.2.2.1) hpk hAGB
        hAdvOK ((hSim.kernel_sim b w n hs ⟨⟨oa⟩, hAdvOK⟩ hAGB.2.2).sig_kernel pk hpk)⟩

/-- **Zero-residual `AuthGdhQCT S` (`#5`, `PQ-AU-RES-gdh`) closer directly from
`AuthSimHoleHypsT S`.** -/
theorem authGdhQCT_of_simHoles (S : Setup) (hSim : AuthSimHoleHypsT S) : AuthGdhQCT S where
  ok b w n hs :=
    ⟨fun ⟨U, V⟩ hUV _ oa hAGB hAdvOK =>
      au_tGdh_queryCaps_cap (auSide_w_pos hs) (authMinAnsCap_le_authAnsCap hs.2.2.1) hUV hAGB
        hAdvOK ((hSim.kernel_sim b w n hs ⟨⟨oa⟩, hAdvOK⟩ hAGB.2.2).gdh_kernel U V hUV)⟩

/-- **Zero-residual `AuthCpaQC S` (`#9`, `PQ-AU-RES-cpa`) closer directly from
`AuthSimHoleHypsT S`** (reusing `.cpa` equality between `canonAuthHeadlineRedsT` and
`canonAuthHeadlineReds` at `64 ≤ w`). -/
theorem authCpaQC_of_simHolesT (S : Setup) (hSim : AuthSimHoleHypsT S) : AuthCpaQC S where
  ok b w n hs := by
    refine ⟨fun x₁ _x₂ _ hx₂ oa hAGB hAdvOK => ?_⟩
    cases x₁
    have hcpa := (hSim.kernel_sim b w n hs ⟨⟨oa⟩, hAdvOK⟩ hAGB.2.2).cpa_kernel
    rw [canonAuthHeadlineRedsT_cpa_eq S b hs.1.1 n] at hcpa
    obtain ⟨RelMid, hC, _, h2⟩ := hcpa
    exact au_cpa_queryCaps_cap
      (YOK := fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (auSide_w_pos hs) (authMinAnsCap_le_authAnsCap hs.2.2.1) hx₂ hAGB
      ⟨RelMid, hC, fun mid m hm y hy => (h2 mid m hm y hy).2⟩

/-- **Combined T-arm `AuthQueryCapHypsT S` constructor** assembling `{sig, gdh, cpa}` (`#4`, `#5`,
`#9`) directly from `AuthSimHoleHypsT S` (`0` extra hypotheses), `shcr` (`AuthShcrQC S`, `#6`), and
`{ck, msgk, int}` (`#7`, `#8`, `#10`). -/
theorem authQueryCapHypsT_of_simHoles (S : Setup) (hSim : AuthSimHoleHypsT S)
    (hShcr : AuthShcrQC S) (hCk : AuthCkQC S) (hMk : AuthMkQC S) (hInt : AuthIntQC S) :
    AuthQueryCapHypsT S :=
  ⟨authSigQCT_of_simHoles S hSim, authGdhQCT_of_simHoles S hSim, hShcr, hCk, hMk,
    authCpaQC_of_simHolesT S hSim, hInt⟩

end AuthTQueryCaps

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthTQueryCaps
