/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReachShort -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Dynamic Reachability, `compFitsW`, Response-Bit, & `compQFit` Glue for Audit-M5 `Auth.int` (`AuthM5WIntDynGlue`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Defines `AuHmM5DynReachG` / `AuHmM5DynReach` and discharges all non-`exactX` obligations
(`reachInit`, `reachStep0`, `reachStep1`, `fitsInit`, `fitsStep`, `fitsFin`, `respStep`,
`qShortStepOn`, `qShortStepOn_shortDom`) plus the `SitesOK` & `compQFitAll` certificates
used by `AuthM5WIntExactX`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynGlue

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (Comp Env Expr Iface PB Ty Var pqAtomicOps pqAtomicSig sampleIndex)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename mapComp mapExpr
  tlPrfHmac)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (authCodec authRdec pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (emptyMuE muStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ emptyRoBothAvlE roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (authM5AtomicTy
  emptyAuthM5StateE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (intArmAtomicTy
  intArmMB intArmMA intArmMS m5IntInitLegC prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (intShadowStHTy
  prfHmacM5FinishHC prfHmacM5HandleHC prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (authM5IntSplitNums authM5IntXF
  canonAuIntM5R)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps (exprCapsOK_of_noLoops
  m5IntCanon_capsOK m5IntHandle_noDhSecrets)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach (IntM5Reach2 armAFpS armBFpS armSFpS
  checkArmShortM5B checkArmWorstRespM5B checkFinM5B intArmFpS intM5BaseParams intM5FpSt
  intM5FpSt_meta_ok intM5N0 m5BaseFpS m5CompParamsFit m5IntArm1 m5IntArm10 m5IntArm11 m5IntArm12
  m5IntArm2 m5IntArm3 m5IntArm4 m5IntArm5 m5IntArm6 m5IntArm7 m5IntArm8 m5IntArm9 m5IntArms_worst_ok
  m5IntFinish_tight_ok m5Kmax muStM5FpS n3Lin roBothAvlFpS shFpS u01Lin u0Lin w14Free_shiftU0_intM5Fp
  w14Free_shiftU1_intM5Fp wf_shiftU0_intM5Fp wf_shiftU1_intM5Fp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReachShort (m5IntArms_short_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach (compFitsW_dispatchAuthQ
  compQFit_dispatchAuthQ gsupp_dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTagQuery
  canonPrfHmacC canonPrfHmacQuery castPB mapQueryComp tightWidths widenAeadDom widenDmkDom widenPBE
  widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynArgs (encode_authRdec_le_respMaxBits
  hmQueryParams hmQueryParams_props queryArgOK_to_auHmShortDom queryArgOK_to_authHmDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmShortAns_vshpOK hmWorstAns
  hmWorstAns_vshpOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue (authQenc_arm_kind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_ad_worst B_byte0
  EvalParams Lin10 VShp VShpOK compCapsOK cwTightB evalCompShp evalExprShp isTightByteCap leShp
  shiftU0Shp shiftU1Shp shpFitsB vshpOK_mono vshpOK_shiftU0_iff vshpOK_shiftU1_iff vshpOK_valFitsW
  vshpOK_w14Free wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (QueryArgOK compQFitAll
  compQFit_of_compQFitAll evalCompShp_sound evalExprShp_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_ad_short B_dom0 B_mk0
  B_pend_arg B_pend_expr B_resp_on_worst L_list0 N_nat0 hmN0 nat32Shp qFullShp qRecvArgShp
  qSendArgShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax (P_respMax checkRespShpB
  checkRespShpB_sound pureW0Shp respMaxBits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuHmShortDom AuIntSide auHmAns
  auHmShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfHmacG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compFitsW_reSampC_iff
  compQFit_reSampC_iff gsupp_reSampC_eq_of_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

/-! ## §1. Dynamic Reachability Contract `AuHmM5DynReachG` & `AuHmM5DynReach` -/

/-- `(Q_bare, Q_short, q_cap, AuIntSide)`-parametric 2-kind dynamic reachability contract for
Audit-M5 `canonAuIntM5R`. -/
structure AuHmM5DynReachG (S : Setup) (b : QueryBudget) {w n : ℕ}
    (Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop)
    (q_cap : ℕ) (hSide : AuIntSide S b w n) where
  Reach2 : ℕ → ℕ → (canonAuIntM5R S b w (by have := hSide.1.1; omega)).σ.denote → Prop
  reachInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (canonAuIntM5R S b w hw0).init (.cons () .nil)),
      Reach2 0 0 v.2
  reachStep0 :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
        (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 (c0 + 1) c1 v.2
  reachStep1 :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 < authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t ≠ 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
        (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 c0 (c1 + 1) v.2
  fitsInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    compFitsW w sEnc (auHmAns w hw0) (canonAuIntM5R S b w hw0).init (.cons () .nil)
  fitsStep :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auHmAns w hw0) (canonAuIntM5R S b w hw0).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))
  fitsFin :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auHmAns w hw0) (canonAuIntM5R S b w hw0).finish (.cons s (.cons bv .nil))
  xInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).init (.cons () .nil) ≤ 1000000000
  xStep :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        if (authGame S).kind t = 0 then
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (8800 * (authM5IntSplitNums S b).cOn +
              4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
        else
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  xFin :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
      Reach2 c0 c1 s →
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (canonAuIntM5R S b w hw0).finish (.cons s (.cons bv .nil)) ≤ authM5IntXF b
  respStep :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
        (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
  qShortStepOn :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auHmAns w hw0) Q_bare
        (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))
  qShortStepOn_shortDom :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auHmShortAns w hw0) Q_short
        (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))

abbrev AuHmM5DynReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : Type :=
  AuHmM5DynReachG S b (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) AuHmShortDom n
    (AuIntSide.of_unboundedAuthSide hs)

/-! ## §2. Shared Helpers (`vshpOK_mono_N0`, `m5IntQueryParams`, `canonPrfHmacC_dispatchAuthQ`) -/

private theorem lin10_eval_mono_N0 {P : EvalParams} {N0' : Nat} (hN : P.N0 ≤ N0') (l : Lin10) :
    l.eval P ≤ l.eval { P with N0 := N0' } := by
  dsimp only [Lin10.eval]
  have := Nat.mul_le_mul_left l.bN hN
  omega

/-- Monotonicity of `VShpOK` when increasing `P.N0` (reusable across Audit-M5 Int & CPA). -/
theorem vshpOK_mono_N0 {P : EvalParams} {N0' : Nat} (hN : P.N0 ≤ N0') :
    ∀ (t : Ty pqAtomicSig) (x : t.denote) (s : VShp),
      VShpOK P t x s → VShpOK { P with N0 := N0' } t x s := by
  intro t
  induction t with
  | base b =>
    intro x s h
    cases b <;> cases s <;> first | exact h | exact le_trans h (lin10_eval_mono_N0 hN _)
  | unit | bool =>
    intro x s h; cases s <;> exact h
  | nat =>
    intro x s h; cases s <;> first | exact h | exact le_trans h (lin10_eval_mono_N0 hN _)
  | opt t ih =>
    intro x s h; cases s <;> try exact h
    rcases x with _ | x0
    · exact h
    · exact ⟨h.1, ih x0 _ h.2⟩
  | prod t1 t2 ih1 ih2 =>
    intro x s h; cases s <;> try exact h
    exact ⟨ih1 x.1 _ h.1, ih2 x.2 _ h.2⟩
  | sum t1 t2 ih1 ih2 =>
    intro x s h; cases s <;> try exact h
    rcases x with x1 | x2
    · exact ⟨h.1, h.2.1, ih1 x1 _ h.2.2⟩
    · exact ⟨h.1, h.2.1, ih2 x2 _ h.2.2⟩
  | list t ih =>
    intro x s h; cases s <;> try exact h
    exact ⟨h.1, le_trans h.2.1 (lin10_eval_mono_N0 hN _), fun y hy => ih y _ (h.2.2 y hy)⟩
  | tbl t ih =>
    intro x s h; cases s <;> try exact h
    exact fun i => ih (x i) _ (h i)

/-- Query parameters for Audit-M5 `Auth.int` (same wire decomposition as `hmQueryParams`,
with `N0 := intM5N0 S b`). -/
@[expose] def m5IntQueryParams (S : Setup) (b : QueryBudget) (q_cap c0 c1 : ℕ)
    (t : AuthQuery S) : EvalParams :=
  { hmQueryParams S b q_cap c0 c1 t with N0 := intM5N0 S b }

theorem m5IntQueryParams_props {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ}
    (hFit : SetupFits32 S) (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ q_cap) :
    let P := m5IntQueryParams S b q_cap c0 c1 t
    P.u0 = c0 ∧ P.u1 = c1 ∧ P.N0 = intM5N0 S b ∧ P.W0 = q_cap / 9 ∧ P.r0 = 0 ∧ P.r1 = 0 ∧
    P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0 ∧ VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp := by
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    hmQueryParams_props (b := b) (c0 := c0) (c1 := c1) hFit t hlen
  have hLe : (hmQueryParams S b q_cap c0 c1 t).N0 ≤ intM5N0 S b := by
    rw [hN0]; unfold hmN0 intM5N0; omega
  exact ⟨hu0, hu1, rfl, hW0, hr0, hr1, hW, vshpOK_mono_N0 hLe _ _ _ hQ⟩

private theorem bByte0_eval_le (P' : EvalParams) (_hW0 : P'.W0 ≤ 116508) :
    B_byte0.eval P' ≤ 2500000 := by
  dsimp only [B_byte0, Lin10.const, Lin10.eval]; omega

private theorem bPendExpr_eval_le (P' : EvalParams) (hW0 : P'.W0 ≤ 116508) :
    B_pend_expr.eval P' ≤ 2500000 := by
  dsimp only [B_pend_expr, Lin10.eval]; omega

private theorem intM5N0_le (S : Setup) (b : QueryBudget) :
    intM5N0 S b ≤ 2 * (b.q_total + 1) := by
  unfold intM5N0; omega

private theorem evalParams_eq {A B : EvalParams}
    (h1 : A.u0 = B.u0) (h2 : A.u1 = B.u1) (h3 : A.N0 = B.N0)
    (h4 : A.w1 = B.w1) (h5 : A.w2 = B.w2) (h6 : A.w3 = B.w3) (h7 : A.w4 = B.w4)
    (h8 : A.W0 = B.W0) (h9 : A.r0 = B.r0) (h10 : A.r1 = B.r1) : A = B := by
  cases A; cases B; dsimp only at *; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

private theorem qenc_arm_vshpOK {P : EvalParams} {S : Setup} {qv : (authCodec S).Q.denote}
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    (∀ u, qv = .inl u → VShpOK P .nat u nat32Shp) ∧
    (∀ u, qv = .inr (.inl u) → VShpOK P .nat u nat32Shp) ∧
    (∀ x, qv = .inr (.inr (.inl x)) → VShpOK P (.prod .nat .nat) x (.prod nat32Shp nat32Shp)) ∧
    (∀ x, qv = .inr (.inr (.inr (.inl x))) →
      VShpOK P (.prod .nat (.prod .nat .nat)) x (.prod nat32Shp (.prod nat32Shp nat32Shp))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) → VShpOK P authSendQAtomicTy x qSendArgShp) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) → VShpOK P authSendQAtomicTy x qSendArgShp) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → VShpOK P authRecvQAtomicTy x qRecvArgShp) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → VShpOK P authRecvQAtomicTy x qRecvArgShp) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) →
      VShpOK P (PB 192) x (.bytes (Lin10.wireW 1))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) →
      VShpOK P (.prod (PB 32) (PB 32)) x (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) →
      VShpOK P .unit x .fixed) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) →
      VShpOK P (PB 32) x (.bytes (Lin10.wireW 1))) := by
  refine ⟨
    fun u hu => by subst hu; exact hQ.2.2,
    fun u hu => by subst hu; exact hQ.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem exprRename_castPB {k M : ℕ+} (hk : k = M)
    {Γ Δ : List (Ty pqAtomicSig)} (h : ∀ {x}, Var Γ x → Var Δ x)
    (e : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB k)) :
    exprRename h (castPB hk e) = castPB hk (exprRename h e) := by
  subst hk; rfl

@[simp] private theorem exprRename_widenPBE (k M : ℕ+)
    {Γ Δ : List (Ty pqAtomicSig)} (h : ∀ {x}, Var Γ x → Var Δ x)
    (e : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB k)) :
    exprRename h (widenPBE k M e) = widenPBE k M (exprRename h e) := by
  unfold widenPBE
  split_ifs with heq hlt
  · exact exprRename_castPB heq h e
  · simp only [exprRename, exprRename_castPB]
  · rfl

private theorem canonPrfHmacQuery_exprRename (W : CanonWidths)
    {Γ Δ : List (Ty pqAtomicSig)} (h : ∀ {x}, Var Γ x → Var Δ x)
    (g : pqPrfHmacIface.Tag) (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g)) :
    canonPrfHmacQuery W g (exprRename h e) = compRename h (canonPrfHmacQuery W g e) := by
  rcases g with (t0 | fm) | m
  · cases t0 with
    | sigSign ms | sigVerify ms =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, widenSigDom]
      split_ifs with h0
      · subst h0; rfl
      · simp only [compRename, exprRename, exprRename_widenPBE]; rfl
    | hkdfDerive96 mh =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, compRename]
      rw [exprRename_widenPBE]
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
      rfl
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | deriveMsgKeys s =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, widenDmkDom]
      split_ifs with h0
      · subst h0; rfl
      · simp only [compRename, exprRename, exprRename_widenPBE]; rfl
    | spqrInitSend p c =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with h0
      · obtain ⟨rfl, rfl⟩ := h0; rfl
      · simp only [compRename, exprRename, exprRename_widenPBE]; rfl
    | spqrInitRecv p c =>
      have hdom : widenSpqrRecvDom c W.spqrRecvC (exprRename h e) =
          exprRename h (widenSpqrRecvDom c W.spqrRecvC e) := by
        unfold widenSpqrRecvDom; split_ifs with h1
        · subst h1; rfl
        · simp only [exprRename, exprRename_widenPBE]; rfl
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hp
      · subst hp; dsimp only [compRename]; rw [hdom]
      · simp only [compRename, exprRename, exprRename_widenPBE]; rw [hdom]; rfl
    | aeadEnc a m c =>
      have hdom : widenAeadDom a m W.encA W.encM (exprRename h e) =
          exprRename h (widenAeadDom a m W.encA W.encM e) := by
        unfold widenAeadDom; split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := h1; rfl
        · simp only [exprRename, exprRename_widenPBE]; rfl
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hc
      · subst hc; dsimp only [compRename]; rw [hdom]
      · simp only [compRename, exprRename, exprRename_widenPBE]; rw [hdom]; rfl
    | aeadDec a c m =>
      have hdom : widenAeadDom a c W.decA W.decC (exprRename h e) =
          exprRename h (widenAeadDom a c W.decA W.decC e) := by
        unfold widenAeadDom; split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := h1; rfl
        · simp only [exprRename, exprRename_widenPBE]; rfl
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hm
      · subst hm; dsimp only [compRename]; rw [hdom]
      · simp only [compRename, exprRename, exprRename_widenPBE]; rw [hdom]; rfl
  · dsimp only [canonPrfHmacQuery, compRename]
    congr 1; symm; exact exprRename_widenPBE m W.hmac h e

private theorem canonPrfHmacC_compRename (W : CanonWidths) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (h : ∀ {x}, Var Γ x → Var Δ x) (c : Comp pqAtomicOps pqPrfHmacIface Γ t),
      canonPrfHmacC W (compRename h c) = compRename h (canonPrfHmacC W c) := by
  intro Γ Δ t h c
  induction c generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query g e => exact canonPrfHmacQuery_exprRename W h g e
  | bind c k ihc ihk =>
    dsimp only [canonPrfHmacC] at ihc ihk ⊢
    dsimp only [compRename, mapQueryComp]; rw [ihc h, ihk]
  | ite b c d ihc ihd =>
    dsimp only [canonPrfHmacC] at ihc ihd ⊢
    dsimp only [compRename, mapQueryComp]; rw [ihc h, ihd h]
  | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    dsimp only [canonPrfHmacC] at ihc ihd ⊢
    dsimp only [compRename, mapQueryComp]; rw [ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [canonPrfHmacC] at ih ⊢
    dsimp only [compRename, mapQueryComp]; rw [ih]

private theorem reSampC_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (h : ∀ {x}, Var Γ x → Var Δ x) (c : Comp pqAtomicOps I Γ t),
      reSampC f (compRename h c) = compRename h (reSampC f c) := by
  intro Γ Δ t h c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk => dsimp only [reSampC, compRename]; rw [ihc h, ihk]
  | ite b c d ihc ihd => dsimp only [reSampC, compRename]; rw [ihc h, ihd h]
  | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    dsimp only [reSampC, compRename]; rw [ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [reSampC, compRename]; rw [ih]

private theorem canonPrfHmacC_dispatchAuthQ (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (q : Expr pqAtomicOps Γ authQueryAtomicTy)
    (c1 : Comp pqAtomicOps pqPrfHmacIface (.nat :: Γ) t)
    (c2 : Comp pqAtomicOps pqPrfHmacIface (.nat :: Γ) t)
    (c3 : Comp pqAtomicOps pqPrfHmacIface (.prod .nat .nat :: Γ) t)
    (c4 : Comp pqAtomicOps pqPrfHmacIface (.prod .nat (.prod .nat .nat) :: Γ) t)
    (c5 : Comp pqAtomicOps pqPrfHmacIface (authSendQAtomicTy :: Γ) t)
    (c6 : Comp pqAtomicOps pqPrfHmacIface (authSendQAtomicTy :: Γ) t)
    (c7 : Comp pqAtomicOps pqPrfHmacIface (authRecvQAtomicTy :: Γ) t)
    (c8 : Comp pqAtomicOps pqPrfHmacIface (authRecvQAtomicTy :: Γ) t)
    (c9 : Comp pqAtomicOps pqPrfHmacIface (PB 192 :: Γ) t)
    (c10 : Comp pqAtomicOps pqPrfHmacIface (.prod (PB 32) (PB 32) :: Γ) t)
    (c11 : Comp pqAtomicOps pqPrfHmacIface (.unit :: Γ) t)
    (c12 : Comp pqAtomicOps pqPrfHmacIface (PB 32 :: Γ) t) :
    canonPrfHmacC W (dispatchAuthQ q c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) =
      dispatchAuthQ q (canonPrfHmacC W c1) (canonPrfHmacC W c2) (canonPrfHmacC W c3)
        (canonPrfHmacC W c4) (canonPrfHmacC W c5) (canonPrfHmacC W c6) (canonPrfHmacC W c7)
        (canonPrfHmacC W c8) (canonPrfHmacC W c9) (canonPrfHmacC W c10) (canonPrfHmacC W c11)
        (canonPrfHmacC W c12) := by
  have hfold : ∀ {Δ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrfHmacIface Δ u),
      mapQueryComp (canonPrfHmacQuery W) c = canonPrfHmacC W c := fun _ => rfl
  dsimp only [dispatchAuthQ]
  unfold canonPrfHmacC
  dsimp only [mapQueryComp]
  simp only [hfold, canonPrfHmacC_compRename]

private theorem reSampC_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (q : Expr pqAtomicOps Γ authQueryAtomicTy)
    (c1 : Comp pqAtomicOps I (.nat :: Γ) t)
    (c2 : Comp pqAtomicOps I (.nat :: Γ) t)
    (c3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) t)
    (c4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) t)
    (c5 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) t)
    (c6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) t)
    (c7 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) t)
    (c8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) t)
    (c9 : Comp pqAtomicOps I (PB 192 :: Γ) t)
    (c10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) t)
    (c11 : Comp pqAtomicOps I (.unit :: Γ) t)
    (c12 : Comp pqAtomicOps I (PB 32 :: Γ) t) :
    reSampC f (dispatchAuthQ q c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) =
      dispatchAuthQ q (reSampC f c1) (reSampC f c2) (reSampC f c3) (reSampC f c4)
        (reSampC f c5) (reSampC f c6) (reSampC f c7) (reSampC f c8) (reSampC f c9)
        (reSampC f c10) (reSampC f c11) (reSampC f c12) := by
  dsimp only [dispatchAuthQ, reSampC]
  simp only [reSampC_compRename]

private theorem canonHandle_eq_dispatch (S : Setup) (b : QueryBudget) :
    canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle =
      dispatchAuthQ (Γ := [intShadowStHTy, (authCodec S).Q]) .v1
        (canonPrfHmacC tightWidths (m5IntArm1 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm2 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm3 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm4 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm5 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm6 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm7 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm8 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm9 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm10 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm11 S))
        (canonPrfHmacC tightWidths (m5IntArm12 S)) :=
  canonPrfHmacC_dispatchAuthQ tightWidths (Γ := [intShadowStHTy, (authCodec S).Q]) .v1
    (m5IntArm1 S (AuthKindFuels.ofBudget S b)) (m5IntArm2 S (AuthKindFuels.ofBudget S b))
    (m5IntArm3 S (AuthKindFuels.ofBudget S b)) (m5IntArm4 S (AuthKindFuels.ofBudget S b))
    (m5IntArm5 S (AuthKindFuels.ofBudget S b)) (m5IntArm6 S (AuthKindFuels.ofBudget S b))
    (m5IntArm7 S (AuthKindFuels.ofBudget S b)) (m5IntArm8 S (AuthKindFuels.ofBudget S b))
    (m5IntArm9 S (AuthKindFuels.ofBudget S b)) (m5IntArm10 S (AuthKindFuels.ofBudget S b))
    (m5IntArm11 S) (m5IntArm12 S)

theorem m5Int_reSampHandle_eq_dispatch (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    let F := AuthKindFuels.ofBudget S b
    (canonAuIntM5R S b w hw0).handle =
      dispatchAuthQ .v1
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm1 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm2 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm3 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm4 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm5 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm6 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm7 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm8 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm9 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm10 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm11 S)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (m5IntArm12 S))) := by
  intro F
  dsimp only [canonAuIntM5R]
  change reSampC (pqBaseSampFn w hw0)
      (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle) = _
  rw [canonHandle_eq_dispatch S b]
  exact reSampC_dispatchAuthQ (I := pqPrfHmacIface) (pqBaseSampFn w hw0) .v1 _ _ _ _ _ _ _ _ _ _ _ _

private theorem mem_gsupp_auHm {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0) (reSampC (pqBaseSampFn w hw0) cm) ρ)) :
    v ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval cm ρ) := by
  have heq : gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0) (reSampC (pqBaseSampFn w hw0) cm) ρ) =
      gsupp pqPrfHmacIface hmWorstAns (wireEval cm ρ) :=
    gsupp_reSampC_eq_of_deq (I := pqPrfHmacIface) (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0)
      hmWorstAns cm ρ
  exact Eq.mp (congrArg (v ∈ ·) heq) hv

private theorem compFitsW_auHm_iff {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) :
    compFitsW (I := auHmJ w hw0) w sEnc (auHmAns w hw0) (reSampC (pqBaseSampFn w hw0) cm) ρ ↔
      compFitsW (I := pqPrfHmacIface) w sEnc hmWorstAns cm ρ :=
  compFitsW_reSampC_iff (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
    (fun sv xv => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sv xv))
    w sEnc hmWorstAns cm ρ

private theorem compQFit_auHm_iff {w : ℕ} (hw0 : 0 < w)
    (Q : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) :
    compQFit (I := auHmJ w hw0) (auHmAns w hw0) Q (reSampC (pqBaseSampFn w hw0) cm) ρ ↔
      compQFit (I := pqPrfHmacIface) hmWorstAns Q cm ρ :=
  compQFit_reSampC_iff (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
    (fun sv xv => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sv xv))
    hmWorstAns Q cm ρ

private theorem compQFit_auHmShort_iff {w : ℕ} (hw0 : 0 < w)
    (Q : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) :
    compQFit (I := auHmJ w hw0) (auHmShortAns w hw0) Q (reSampC (pqBaseSampFn w hw0) cm) ρ ↔
      compQFit (I := pqPrfHmacIface) (auHmShortAns w hw0 : AnsPred pqPrfHmacIface) Q cm ρ :=
  compQFit_reSampC_iff (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
    (fun sv xv => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sv xv))
    (auHmShortAns w hw0 : AnsPred pqPrfHmacIface) Q cm ρ

/-! ## §3. Direct `init` Reachability, `compFitsW`, `SitesOK`, & `compQFitAll` (Symbolic `mA/mS/mB`) -/

private theorem mem_support_sampleIndex_le {M x : ℕ} (hx : x ∈ support (sampleIndex M)) : x ≤ M := by
  unfold sampleIndex at hx
  split_ifs at hx with h0
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, -, rfl⟩
    exact le_of_lt y.isLt
  · simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact Nat.zero_le _

private abbrev eEmptyMu : Expr pqAtomicOps [.bool, .nat, .unit] (embedTy muStTy) :=
  mapExpr (emptyMuE (Γ := [.bool, .nat, .unit]))

private abbrev eEmptyM5 : Expr pqAtomicOps [intArmAtomicTy, .bool, .nat, .unit] authM5AtomicTy :=
  mapExpr (emptyAuthM5StateE
    (Γ := [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.intArmStateTy,
      .bool, .nat, .unit])
    (.var (.succ .zero)))

private abbrev eEmptyRo :
    Expr pqAtomicOps [.prod .unit (.prod authM5AtomicTy intArmAtomicTy), .unit] roBothAvlTy :=
  emptyRoBothAvlE

private theorem init_closed_exprs_ok :
    let rMu := evalExprShp false B_byte0 L_list0 N_nat0 [.fixed, .nat n3Lin, .fixed] eEmptyMu
    let rM5 := evalExprShp false B_byte0 L_list0 N_nat0
      [intArmFpS, .fixed, .nat n3Lin, .fixed] eEmptyM5
    let rRo := evalExprShp false B_byte0 L_list0 N_nat0
      [.prod .fixed (.prod m5BaseFpS intArmFpS), .fixed] eEmptyRo
    rMu.1 = true ∧ leShp rMu.2 muStM5FpS = true ∧ wfShp (embedTy muStTy) muStM5FpS = true ∧
    rM5.1 = true ∧ leShp rM5.2 m5BaseFpS = true ∧ wfShp authM5AtomicTy m5BaseFpS = true ∧
    rRo.1 = true ∧ leShp rRo.2 roBothAvlFpS = true ∧ wfShp roBothAvlTy roBothAvlFpS = true ∧
    shpFitsB B_byte0 L_list0 N_nat0 intArmFpS = true ∧
    shpFitsB B_byte0 L_list0 N_nat0 (.prod .fixed (.prod m5BaseFpS intArmFpS)) = true ∧
    shpFitsB B_byte0 L_list0 N_nat0 (.prod .fixed (.prod (.prod m5BaseFpS roBothAvlFpS) intArmFpS)) = true := by
  decide

private theorem m5IntInit_canon_eq (S : Setup) (b : QueryBudget) :
    canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).init =
      (prfHmacM5_1KeyKindProgH S b).init :=
  rfl

private theorem exprExtra_pair_le {w : ℕ} {cw : _root_.ReductionDsl.AtomicPureOp → ℕ}
    {Γ : List (Ty pqAtomicSig)} {t1 t2 : Ty pqAtomicSig}
    (a : Expr pqAtomicOps Γ t1) (b : Expr pqAtomicOps Γ t2) (ρ : Env Γ)
    (ha : exprExtra (pqAuthEMF w) a ρ ≤ opCharge cw a)
    (hb : exprExtra (pqAuthEMF w) b ρ ≤ opCharge cw b) :
    exprExtra (pqAuthEMF w) (.pair a b) ρ ≤ opCharge cw (.pair a b) :=
  Nat.add_le_add ha hb

set_option linter.style.haveILetI false in
private theorem m5IntInit_direct_all {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let cInit := canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).init
    let P := intM5BaseParams S b q_cap 0 0
    (∀ v ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval cInit (.cons () .nil)),
      IntM5Reach2 S b q_cap 0 0 v.2) ∧
    compFitsW w sEnc hmWorstAns cInit (.cons () .nil) ∧
    SitesOK hmWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cInit (.cons () .nil) ∧
    compQFitAll hmWorstAns (QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
      (B_byte0.eval P) (B_byte0.eval P)) cInit (.cons () .nil) := by
  intro hw0 cInit P
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit (B_byte := B_byte0) (B_ad := B_byte0) (B_arg := B_byte0)
    hSide hq_cap (Nat.zero_le _) ⟨rfl, rfl⟩ bByte0_eval_le
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ P rfl rfl (intM5N0_le S b) rfl rfl rfl (Nat.zero_le _)
  obtain ⟨hMu1, hMuLe, hMuWf, hM51, hM5Le, hM5Wf, hRo1, hRoLe, hRoWf,
    hArmShpFits, hV0ShpFits, hV1ShpFits⟩ := init_closed_exprs_ok
  have hTight : isTightByteCap B_byte0 = true := by decide
  have hBfit : Fits w (9 * B_byte0.eval P + 1536) :=
    fits_mono (by omega) hPF.1.2.2.2.2.2.1
  have hFits3N : Fits w (3 * intM5N0 S b) := by
    have hN : 3 * intM5N0 S b ≤ N_nat0.eval P := by
      dsimp only [N_nat0, Lin10.eval, P, intM5BaseParams, intM5N0]; omega
    exact fits_mono hN hPF.1.fitsN
  have hMA : intArmMA S b ≤ 3 * intM5N0 S b := by unfold intArmMA intM5N0; omega
  have hMS : intArmMS S b ≤ 3 * intM5N0 S b := by unfold intArmMS intM5N0; omega
  have hMAS : intArmMA S b + intArmMS S b ≤ 3 * intM5N0 S b := by
    unfold intArmMA intArmMS intM5N0; omega
  have hMSum : intArmMA S b + intArmMS S b + intArmMB S b ≤ 3 * intM5N0 S b := by
    unfold intArmMA intArmMS intArmMB intM5N0; omega
  have hFits0 : Fits w 0 := fits_mono (Nat.zero_le _) hFits3N
  have hFitsMA : Fits w (intArmMA S b) := fits_mono hMA hFits3N
  have hFitsMS : Fits w (intArmMS S b) := fits_mono hMS hFits3N
  have hFitsMAS : Fits w (intArmMA S b + intArmMS S b) := fits_mono hMAS hFits3N
  have hN3Eq : n3Lin.eval P = 3 * intM5N0 S b := by
    dsimp only [n3Lin, Lin10.eval, P, intM5BaseParams]; omega
  have hMuSound : ∀ (secb : Bool) (idx : ℕ), idx ≤ 3 * intM5N0 S b →
      VShpOK P (embedTy muStTy) (eEmptyMu.eval (.cons secb (.cons idx (.cons () .nil)))) muStM5FpS ∧
      exprFitsW w sEnc eEmptyMu (.cons secb (.cons idx (.cons () .nil))) ∧
      exprExtra (pqAuthEMF w) eEmptyMu (.cons secb (.cons idx (.cons () .nil))) ≤
        opCharge (cwTightB true P.W0 (B_byte0.eval P)) eEmptyMu := by
    intro secb idx hidx
    obtain ⟨v0, f0, x0⟩ := evalExprShp_sound eEmptyMu false [.fixed, .nat n3Lin, .fixed] P
      (.cons secb (.cons idx (.cons () .nil))) hPF.1 (exprCapsOK_of_noLoops _ rfl)
      ⟨trivial, by show idx ≤ n3Lin.eval P; omega, trivial, trivial⟩ hMu1
    rw [hTight] at x0
    exact ⟨vshpOK_mono (Nat.zero_le _) _ _ hMuWf hMuLe v0, f0, x0⟩
  have hM5Sound : ∀ (armSt : intArmAtomicTy.denote) (secb : Bool) (idx : ℕ),
      VShpOK P intArmAtomicTy armSt intArmFpS → idx ≤ 3 * intM5N0 S b →
      VShpOK P authM5AtomicTy
        (eEmptyM5.eval (.cons armSt (.cons secb (.cons idx (.cons () .nil))))) m5BaseFpS ∧
      exprFitsW w sEnc eEmptyM5 (.cons armSt (.cons secb (.cons idx (.cons () .nil)))) ∧
      exprExtra (pqAuthEMF w) eEmptyM5 (.cons armSt (.cons secb (.cons idx (.cons () .nil)))) ≤
        opCharge (cwTightB true P.W0 (B_byte0.eval P)) eEmptyM5 := by
    intro armSt secb idx harm hidx
    obtain ⟨v0, f0, x0⟩ := evalExprShp_sound eEmptyM5 false
      [intArmFpS, .fixed, .nat n3Lin, .fixed] P
      (.cons armSt (.cons secb (.cons idx (.cons () .nil)))) hPF.1 (exprCapsOK_of_noLoops _ rfl)
      ⟨harm, trivial, by show idx ≤ n3Lin.eval P; omega, trivial, trivial⟩ hM51
    rw [hTight] at x0
    exact ⟨vshpOK_mono (Nat.zero_le _) _ _ hM5Wf hM5Le v0, f0, x0⟩
  have hRoSound : ∀ (u0 : Unit) (mst : authM5AtomicTy.denote) (armSt : intArmAtomicTy.denote),
      VShpOK P authM5AtomicTy mst m5BaseFpS → VShpOK P intArmAtomicTy armSt intArmFpS →
      VShpOK P roBothAvlTy (eEmptyRo.eval (.cons (u0, (mst, armSt)) (.cons () .nil))) roBothAvlFpS ∧
      exprFitsW w sEnc eEmptyRo (.cons (u0, (mst, armSt)) (.cons () .nil)) ∧
      exprExtra (pqAuthEMF w) eEmptyRo (.cons (u0, (mst, armSt)) (.cons () .nil)) ≤
        opCharge (cwTightB true P.W0 (B_byte0.eval P)) eEmptyRo := by
    intro u0 mst armSt hmst harm
    obtain ⟨v0, f0, x0⟩ := evalExprShp_sound eEmptyRo false
      [.prod .fixed (.prod m5BaseFpS intArmFpS), .fixed] P
      (.cons (u0, (mst, armSt)) (.cons () .nil)) hPF.1 (exprCapsOK_of_noLoops _ rfl)
      ⟨⟨trivial, hmst, harm⟩, trivial, trivial⟩ hRo1
    rw [hTight] at x0
    exact ⟨vshpOK_mono (Nat.zero_le _) _ _ hRoWf hRoLe v0, f0, x0⟩
  rw [show cInit = (prfHmacM5_1KeyKindProgH S b).init from m5IntInit_canon_eq S b]
  dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC, shadowInitC, prfHmacM5InitC,
    m5IntInitLegC, mapComp]
  let armStExpr : Expr pqAtomicOps [.bool, .nat, .unit] intArmAtomicTy :=
    .ite (.lt (.var (.succ .zero)) (.nat (intArmMA S b)))
      (.inl (.pair (.var (.succ .zero)) (.pair .nil (.pair .nil (.pair (.nat 0) eEmptyMu)))))
      (.ite (.lt (.var (.succ .zero)) (.nat (intArmMA S b + intArmMS S b)))
        (.inr (.inl (.pair (.sub (.var (.succ .zero)) (.nat (intArmMA S b)))
          (.pair (.nat 0) (.pair .nil (.bool false))))))
        (.inr (.inr (.pair (.sub (.sub (.var (.succ .zero)) (.nat (intArmMA S b))) (.nat (intArmMS S b)))
          (.pair .nil (.pair .nil (.pair .none (.bool false))))))))
  have hArmProps : ∀ (secb : Bool) (idx : ℕ), idx ≤ 3 * intM5N0 S b →
      let ρ := Env.cons secb (.cons idx (.cons () .nil))
      VShpOK P intArmAtomicTy (armStExpr.eval ρ) intArmFpS ∧
      exprFitsW w sEnc armStExpr ρ ∧
      exprExtra (pqAuthEMF w) armStExpr ρ ≤
        opCharge (cwTightB true P.W0 (B_byte0.eval P)) armStExpr := by
    intro secb idx hidx ρ
    obtain ⟨vMu, fMu, xMu⟩ := hMuSound secb idx hidx
    have hget : ρ.get (.succ .zero) = idx := rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [armStExpr, Expr.eval]
      simp only [hget]
      by_cases h1 : idx < intArmMA S b
      · simp only [h1, decide_true, ↓reduceIte]
        refine ⟨rfl, rfl, by show idx ≤ n3Lin.eval P; omega,
          ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩,
          ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩,
          Nat.zero_le _, vMu⟩
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : idx < intArmMA S b + intArmMS S b
        · simp only [h2, decide_true, ↓reduceIte]
          refine ⟨rfl, rfl, rfl, rfl,
            by show idx - intArmMA S b ≤ n3Lin.eval P; omega,
            Nat.zero_le _, ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩, trivial⟩
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, rfl, rfl, rfl,
            by show idx - intArmMA S b - intArmMS S b ≤ n3Lin.eval P; omega,
            ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩,
            ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩, ⟨rfl, trivial⟩, trivial⟩
    · dsimp only [armStExpr, exprFitsW, Expr.eval]
      simp only [hget]
      refine ⟨⟨trivial, hFitsMA⟩, ?_⟩
      by_cases h1 : idx < intArmMA S b
      · simp only [h1, decide_true, ↓reduceIte]
        exact ⟨trivial, trivial, trivial, hFits0, fMu⟩
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨trivial, hFitsMAS⟩, ?_⟩
        by_cases h2 : idx < intArmMA S b + intArmMS S b
        · simp only [h2, decide_true, ↓reduceIte]
          exact ⟨⟨trivial, hFitsMA⟩, hFits0, trivial, trivial⟩
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨⟨⟨trivial, hFitsMA⟩, hFitsMS⟩, trivial, trivial, trivial, trivial⟩
    · dsimp only [armStExpr, exprExtra, opCharge]
      simp only [Nat.zero_add]
      exact max_le_max xMu le_rfl
  have hLegSupp : ∀ v ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (mapComp tlPrfHmac (m5IntInitLegC S b)) (.cons () .nil)),
      VShpOK P authM5AtomicTy v.2.1 m5BaseFpS ∧ VShpOK P intArmAtomicTy v.2.2 intArmFpS := by
    intro v hv
    dsimp only [m5IntInitLegC, mapComp, wireEval] at hv
    obtain ⟨idx, hidxG, hv1⟩ := mem_gsupp_bind hv
    have hidxLe : idx ≤ 3 * intM5N0 S b :=
      le_trans (mem_support_sampleIndex_le (gsupp_coins_subset hmWorstAns _ hidxG)) hMSum
    obtain ⟨secb, _, hv2⟩ := mem_gsupp_bind hv1
    obtain ⟨armSt, harmG, hv3⟩ := mem_gsupp_bind hv2
    have harmEq : armSt = armStExpr.eval (.cons secb (.cons idx (.cons () .nil))) :=
      mem_gsupp_pure harmG
    have hvEq : v = ((), (eEmptyM5.eval (.cons armSt (.cons secb (.cons idx (.cons () .nil)))), armSt)) :=
      mem_gsupp_pure hv3
    have harmV : VShpOK P intArmAtomicTy armSt intArmFpS :=
      harmEq ▸ (hArmProps secb idx hidxLe).1
    have hm5V := (hM5Sound armSt secb idx harmV hidxLe).1
    subst hvEq
    exact ⟨hm5V, harmV⟩
  have hV1Supp : ∀ v1 ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (prfHmacM5InitC S b) (.cons () .nil)),
      VShpOK P (.prod .unit (.prod (.prod authM5AtomicTy roBothAvlTy) intArmAtomicTy))
        v1 (.prod .fixed (.prod (.prod m5BaseFpS roBothAvlFpS) intArmFpS)) := by
    intro v1 hv1
    dsimp only [prfHmacM5InitC, wireEval] at hv1
    obtain ⟨v0, hv0, hv1'⟩ := mem_gsupp_bind hv1
    obtain ⟨hm5V, harmV⟩ := hLegSupp v0 hv0
    have hv1Eq : v1 = (v0.1, ((v0.2.1, eEmptyRo.eval (.cons v0 (.cons () .nil))), v0.2.2)) :=
      mem_gsupp_pure hv1'
    have hRoV := (hRoSound v0.1 v0.2.1 v0.2.2 hm5V harmV).1
    subst hv1Eq
    exact ⟨trivial, ⟨hm5V, hRoV⟩, harmV⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `IntM5Reach2 S b q_cap 0 0 v.2`
    intro v hv
    dsimp only [wireEval] at hv
    obtain ⟨v1, hv1, hv2⟩ := mem_gsupp_bind hv
    have hv1V := hV1Supp v1 hv1
    have hvEq : v = (v1.1, (v1.2, [])) := mem_gsupp_pure hv2
    subst hvEq
    exact ⟨hv1V.2, ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩⟩
  · -- 2. `compFitsW`
    refine ⟨⟨⟨⟨trivial, fun idx hidx => fits_mono (le_trans (mem_support_sampleIndex_le hidx) hMSum) hFits3N⟩,
      fun idx hidxG => ?_⟩, fun v0 hv0 => ?_⟩, fun v1 hv1 => ?_⟩
    · have hidxLe : idx ≤ 3 * intM5N0 S b :=
        le_trans (mem_support_sampleIndex_le (gsupp_coins_subset hmWorstAns _ hidxG)) hMSum
      refine ⟨fits_mono hidxLe hFits3N, ⟨trivial, fun _ _ => trivial⟩, fun secb _ => ?_⟩
      refine ⟨trivial, (hArmProps secb idx hidxLe).2.1, fun armSt harmG => ?_⟩
      have harmEq : armSt = armStExpr.eval (.cons secb (.cons idx (.cons () .nil))) :=
        mem_gsupp_pure harmG
      have harmV : VShpOK P intArmAtomicTy armSt intArmFpS :=
        harmEq ▸ (hArmProps secb idx hidxLe).1
      exact ⟨vshpOK_valFitsW (Nat.zero_le _) hBfit hPF.1.fitsL hPF.1.fitsN _ armSt hArmShpFits harmV,
        trivial, (hM5Sound armSt secb idx harmV hidxLe).2.1, trivial⟩
    · obtain ⟨hm5V, harmV⟩ := hLegSupp v0 hv0
      exact ⟨vshpOK_valFitsW (Nat.zero_le _) hBfit hPF.1.fitsL hPF.1.fitsN _ v0 hV0ShpFits
          ⟨trivial, hm5V, harmV⟩,
        trivial, ⟨trivial, (hRoSound v0.1 v0.2.1 v0.2.2 hm5V harmV).2.1⟩, trivial⟩
    · exact ⟨vshpOK_valFitsW (Nat.zero_le _) hBfit hPF.1.fitsL hPF.1.fitsN _ v1 hV1ShpFits
          (hV1Supp v1 hv1),
        trivial, trivial, trivial⟩
  · -- 3. `SitesOK`
    refine ⟨⟨⟨Nat.zero_le _, fun idx hidxG => ?_⟩, fun v0 hv0 => ?_⟩, fun _ _ => Nat.zero_le _⟩
    · have hidxLe : idx ≤ 3 * intM5N0 S b :=
        le_trans (mem_support_sampleIndex_le (gsupp_coins_subset hmWorstAns _ hidxG)) hMSum
      refine ⟨Nat.zero_le _, fun secb _ => ?_⟩
      refine ⟨(hArmProps secb idx hidxLe).2.2, fun armSt harmG => ?_⟩
      have harmEq : armSt = armStExpr.eval (.cons secb (.cons idx (.cons () .nil))) :=
        mem_gsupp_pure harmG
      have harmV : VShpOK P intArmAtomicTy armSt intArmFpS :=
        harmEq ▸ (hArmProps secb idx hidxLe).1
      exact exprExtra_pair_le _ _ _ (Nat.zero_le _)
        (exprExtra_pair_le _ _ _ (hM5Sound armSt secb idx harmV hidxLe).2.2 (Nat.zero_le _))
    · obtain ⟨hm5V, harmV⟩ := hLegSupp v0 hv0
      exact exprExtra_pair_le _ _ _ (Nat.zero_le _)
        (exprExtra_pair_le _ _ _
          (exprExtra_pair_le _ _ _ (Nat.zero_le _) (hRoSound v0.1 v0.2.1 v0.2.2 hm5V harmV).2.2)
          (Nat.zero_le _))
  · -- 4. `compQFitAll` (0 queries)
    exact ⟨⟨⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩,
      fun _ _ => trivial⟩, fun _ _ => trivial⟩

/-! ## §4. Per-Arm Worst, Short, & Dispatch Helpers -/

set_option linter.style.haveILetI false in
private theorem arm_worst_step {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    {argT : Ty pqAtomicSig} {argShp stOut : VShp} {B_resp : Lin10} {capResp : ℕ}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy))
    (hCaps : compCapsOK (m5Kmax b) (intM5N0 S b) cArm)
    (hArm : checkArmWorstRespM5B intM5FpSt stOut B_resp capResp argShp cArm = true)
    (hwfOut : wfShp intShadowStHTy stOut = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = intM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : argT.denote} {s : intShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P argT x argShp)
    (hSt : VShpOK P intShadowStHTy s intM5FpSt)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    (∀ v ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval cArm (.cons x (.cons s (.cons qv .nil)))),
      VShpOK P intShadowStHTy v.2 stOut ∧
      (NoDhSecretsAuth v.1 → (BitCodec.encode (authRdec v.1)).length ≤ capResp)) ∧
    compFitsW w sEnc hmWorstAns cArm (.cons x (.cons s (.cons qv .nil))) ∧
    compQFit hmWorstAns (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cArm
      (.cons x (.cons s (.cons qv .nil))) := by
  have hw0 : 0 < w := by have := hSide.1.1; omega
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit (B_byte := B_byte0) (B_ad := B_ad_worst) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 (hN0 ▸ intM5N0_le S b) hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (m5Kmax b) P.N0 cArm := hN0 ▸ hCaps
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0
    L_list0 N_nat0 [argShp, intM5FpSt, qFullShp] cArm
  have hArm0 : (match r.2 with
      | .prod rShp sOut =>
          r.1 && leShp sOut stOut && shpFitsB B_resp L_list0 N_nat0 rShp && checkRespShpB capResp rShp
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | ⟨rShp, sOut⟩ | _ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  simp only [Bool.and_eq_true] at hArm0
  have hResp0 : pureW0Shp rShp = true ∧ respMaxBits P_respMax rShp ≤ capResp :=
    checkRespShpB_sound hArm0.2
  obtain ⟨hSupp, hFits, hQAll, _⟩ := evalCompShp_sound hmWorstAns
    (fun P' hW' => hmWorstAns_vshpOK P' hW') cArm false [argShp, intM5FpSt, qFullShp] P
    (.cons x (.cons s (.cons qv .nil))) hPF hCaps'
    (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1.1
  have hdom : B_dom0.eval P ≤ 2 ^ 17 := by
    dsimp only [B_dom0, Lin10.wireW, Lin10.eval]; omega
  refine ⟨fun v hv => ?_, hFits,
    compQFit_of_compQFitAll (fun g xa hqa => queryArgOK_to_authHmDomShort hdom g xa hqa) cArm _ hQAll⟩
  have hvOut : VShpOK P (.prod (authCodec S).R intShadowStHTy) v (.prod rShp sOut) := by
    have := hSupp v hv; rwa [hr2] at this
  refine ⟨vshpOK_mono hW intShadowStHTy v.2 hwfOut hArm0.1.1.2 hvOut.2, fun hno => ?_⟩
  exact le_trans (encode_authRdec_le_respMaxBits hW (by omega) v.1 hno hResp0.1 hvOut.1) hResp0.2

set_option linter.style.haveILetI false in
private theorem arm_short_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    (hw0 : 0 < w)
    {argT : Ty pqAtomicSig} {argShp : VShp}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy))
    (hCaps : compCapsOK (m5Kmax b) (intM5N0 S b) cArm)
    (hArm : checkArmShortM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp_on_worst argShp cArm = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = intM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : argT.denote} {s : intShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P argT x argShp)
    (hSt : VShpOK P intShadowStHTy s intM5FpSt)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    compQFit (I := pqPrfHmacIface) (auHmShortAns w hw0 : AnsPred pqPrfHmacIface) AuHmShortDom cArm
      (.cons x (.cons s (.cons qv .nil))) := by
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit (B_byte := B_byte0) (B_ad := B_ad_short) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 (hN0 ▸ intM5N0_le S b) hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (m5Kmax b) P.N0 cArm := hN0 ▸ hCaps
  let r := evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0
    L_list0 N_nat0 [argShp, intM5FpSt, qFullShp] cArm
  have hArm0 : (match r.2 with
      | .prod rShp sOut =>
          r.1 && leShp sOut (shiftU0Shp intM5FpSt) && shpFitsB B_resp_on_worst L_list0 N_nat0 rShp
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | ⟨rShp, sOut⟩ | _ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  simp only [Bool.and_eq_true] at hArm0
  obtain ⟨_, _, hQAll, _⟩ := evalCompShp_sound (auHmShortAns w hw0 : AnsPred pqPrfHmacIface)
    (fun P' hW' => hmShortAns_vshpOK w hw0 P' hW') cArm false [argShp, intM5FpSt, qFullShp] P
    (.cons x (.cons s (.cons qv .nil))) hPF hCaps'
    (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1
  have hmk : B_mk0.eval P ≤ 16384 := by dsimp only [B_mk0, Lin10.const, Lin10.eval]; omega
  have hdom : B_dom0.eval P ≤ 131072 := by dsimp only [B_dom0, Lin10.wireW, Lin10.eval]; omega
  have had : B_ad_short.eval P ≤ 180000 := by dsimp only [B_ad_short, Lin10.eval]; omega
  exact compQFit_of_compQFitAll (fun g xa hqa => queryArgOK_to_auHmShortDom hmk hdom had g xa hqa)
    cArm _ hQAll

private theorem stOut0_reach {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ} {P : EvalParams}
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = intM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (v2 : intShadowStHTy.denote) (hv2 : VShpOK P intShadowStHTy v2 (shiftU0Shp intM5FpSt)) :
    IntM5Reach2 S b q_cap (c0 + 1) c1 v2 := by
  have h0 := vshpOK_w14Free P 0 0 0 0 intShadowStHTy v2 w14Free_shiftU0_intM5Fp hv2
  have heq : { P with w1 := 0, w2 := 0, w3 := 0, w4 := 0 } = intM5BaseParams S b q_cap c0 c1 :=
    evalParams_eq hu0 hu1 hN0 rfl rfl rfl rfl hW0 hr0 hr1
  rw [heq] at h0
  exact (vshpOK_shiftU0_iff (intM5BaseParams S b q_cap c0 c1) intShadowStHTy v2 intM5FpSt).mp h0

private theorem stOut1_reach {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ} {P : EvalParams}
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = intM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (v2 : intShadowStHTy.denote) (hv2 : VShpOK P intShadowStHTy v2 (shiftU1Shp intM5FpSt)) :
    IntM5Reach2 S b q_cap c0 (c1 + 1) v2 := by
  have h0 := vshpOK_w14Free P 0 0 0 0 intShadowStHTy v2 w14Free_shiftU1_intM5Fp hv2
  have heq : { P with w1 := 0, w2 := 0, w3 := 0, w4 := 0 } = intM5BaseParams S b q_cap c0 c1 :=
    evalParams_eq hu0 hu1 hN0 rfl rfl rfl rfl hW0 hr0 hr1
  rw [heq] at h0
  exact (vshpOK_shiftU1_iff (intM5BaseParams S b q_cap c0 c1) intShadowStHTy v2 intM5FpSt).mp h0

private structure ReachStepPost (S : Setup) (b : QueryBudget) (n q_cap c0 c1 : ℕ)
    (t : AuthQuery S) (v : ((authCodec S).R.prod intShadowStHTy).denote) : Prop where
  out :
    (if (authGame S).kind t = 0 then IntM5Reach2 S b q_cap (c0 + 1) c1 v.2
     else IntM5Reach2 S b q_cap c0 (c1 + 1) v.2) ∧
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
      if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000

set_option linter.style.haveILetI false in
private theorem arm_supp_u0 {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hcLe : c0 + c1 ≤ b.q_total)
    {argT : Ty pqAtomicSig} {argShp : VShp} {B_resp : Lin10}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy))
    (hCaps : compCapsOK (m5Kmax b) (intM5N0 S b) cArm)
    (hArm : checkArmWorstRespM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp 67108864 argShp cArm = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = intM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {s : intShadowStHTy.denote} {t : AuthQuery S}
    (hSt : VShpOK P intShadowStHTy s intM5FpSt)
    (hQ : VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp)
    (hk0 : (authGame S).kind t = 0)
    {x : argT.denote} (hArg : VShpOK P argT x argShp) :
    ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval cArm (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0 := by
  intro w0 hw0' hno'
  obtain ⟨hs', hr'⟩ := (arm_worst_step hSide hq_cap hcLe cArm hCaps hArm wf_shiftU0_intM5Fp
    P hu0 hu1 hN0 hW0 hr0 hr1 hW hArg hSt hQ).1 w0 hw0'
  have hrdec : (authCodec S).rdec t w0.1 = authRdec w0.1 := rfl
  refine ⟨?_⟩
  simp only [hk0, ↓reduceIte, hrdec]
  exact ⟨stOut0_reach hu0 hu1 hN0 hW0 hr0 hr1 _ hs', le_trans (hr' hno') (by omega)⟩

set_option linter.style.haveILetI false in
private theorem arm_supp_u1 {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hcLe : c0 + c1 ≤ b.q_total)
    {argT : Ty pqAtomicSig} {argShp : VShp} {B_resp : Lin10}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy))
    (hCaps : compCapsOK (m5Kmax b) (intM5N0 S b) cArm)
    (hArm : checkArmWorstRespM5B intM5FpSt (shiftU1Shp intM5FpSt) B_resp 3000 argShp cArm = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = intM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {s : intShadowStHTy.denote} {t : AuthQuery S}
    (hSt : VShpOK P intShadowStHTy s intM5FpSt)
    (hQ : VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp)
    (hkn : (authGame S).kind t ≠ 0)
    {x : argT.denote} (hArg : VShpOK P argT x argShp) :
    ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval cArm (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0 := by
  intro w0 hw0' hno'
  obtain ⟨hs', hr'⟩ := (arm_worst_step hSide hq_cap hcLe cArm hCaps hArm wf_shiftU1_intM5Fp
    P hu0 hu1 hN0 hW0 hr0 hr1 hW hArg hSt hQ).1 w0 hw0'
  have hrdec : (authCodec S).rdec t w0.1 = authRdec w0.1 := rfl
  refine ⟨?_⟩
  simp only [hkn, ↓reduceIte, hrdec]
  exact ⟨stOut1_reach hu0 hu1 hN0 hW0 hr0 hr1 _ hs', hr' hno'⟩

private theorem dispatch_worst_supp {S : Setup} {b : QueryBudget} {n q_cap c0 c1 : ℕ}
    (s : intShadowStHTy.denote) (t : AuthQuery S)
    (a1 a2 : Comp pqAtomicOps pqPrfHmacIface [.nat, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
    (a3 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat .nat, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
    (a4 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat (.prod .nat .nat), intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
    (a5 a6 : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
    (a7 a8 : Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
    (a9 : Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
    (a10 : Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
    (a11 : Comp pqAtomicOps pqPrfHmacIface [.unit, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
    (a12 : Comp pqAtomicOps pqPrfHmacIface [PB 32, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
    (s1 : ∀ u, (authCodec S).qenc t = .inl u → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a1 (.cons u (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s2 : ∀ u, (authCodec S).qenc t = .inr (.inl u) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a2 (.cons u (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s3 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inl x)) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a3 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s4 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inl x))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a4 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s5 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl x)))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a5 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s6 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl x))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a6 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s7 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a7 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s8 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a8 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s9 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a9 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s10 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a10 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s11 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a11 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s12 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a12 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (v : ((authCodec S).R.prod intShadowStHTy).denote)
    (hv1 : v ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hno : NoDhSecretsAuth v.1) :
    ReachStepPost S b n q_cap c0 c1 t v :=
  gsupp_dispatchAuthQ (Γ := [intShadowStHTy, (authCodec S).Q])
    (out := .prod (authCodec S).R intShadowStHTy)
    hmWorstAns .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (P := fun v' => NoDhSecretsAuth v'.1 → ReachStepPost S b n q_cap c0 c1 t v')
    s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 v hv1 hno

private theorem handle_to_dispatch_supp {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    (s : intShadowStHTy.denote) (qv : (authCodec S).Q.denote)
    {v : ((authCodec S).R.prod intShadowStHTy).denote}
    (hv : v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0) (canonAuIntM5R S b w hw0).handle (.cons s (.cons qv .nil)))) :
    v ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (dispatchAuthQ (Γ := [intShadowStHTy, (authCodec S).Q]) .v1
        (canonPrfHmacC tightWidths (m5IntArm1 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm2 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm3 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm4 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm5 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm6 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm7 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm8 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm9 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm10 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (m5IntArm11 S))
        (canonPrfHmacC tightWidths (m5IntArm12 S))) (.cons s (.cons qv .nil))) ∧
    NoDhSecretsAuth v.1 := by
  have hvRe : v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0)
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle))
        (.cons s (.cons qv .nil))) := hv
  have hv1 := mem_gsupp_auHm hw0 (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle)
    (.cons s (.cons qv .nil)) hvRe
  refine ⟨?_, m5IntHandle_noDhSecrets S b s qv v hv1⟩
  exact Eq.mp (congrArg
    (fun c => v ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval c (.cons s (.cons qv .nil))))
    (canonHandle_eq_dispatch S b)) hv1

private theorem m5IntQuery_stP {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ}
    (hFit : SetupFits32 S) {s : intShadowStHTy.denote} {t : AuthQuery S}
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : IntM5Reach2 S b q_cap c0 c1 s) :
    let P := m5IntQueryParams S b q_cap c0 c1 t
    VShpOK P intShadowStHTy s intM5FpSt := by
  intro P
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, _, _⟩ :=
    m5IntQueryParams_props (b := b) (c0 := c0) (c1 := c1) hFit t hlen
  have h0 := vshpOK_w14Free (intM5BaseParams S b q_cap c0 c1) P.w1 P.w2 P.w3 P.w4
    intShadowStHTy s intM5FpSt_meta_ok.2.2.1 hR
  have heq : { intM5BaseParams S b q_cap c0 c1 with w1 := P.w1, w2 := P.w2, w3 := P.w3, w4 := P.w4 } = P :=
    evalParams_eq hu0.symm hu1.symm hN0.symm rfl rfl rfl rfl hW0.symm hr0.symm hr1.symm
  rwa [heq] at h0

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handle_worst_supp {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < b.q_total)
    (hw0 : 0 < w) (s : intShadowStHTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : IntM5Reach2 S b q_cap c0 c1 s) :
    ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0) (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (if (authGame S).kind t = 0 then IntM5Reach2 S b q_cap (c0 + 1) c1 v.2
       else IntM5Reach2 S b q_cap c0 (c1 + 1) v.2) ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000 := by
  have hcLe : c0 + c1 ≤ b.q_total := le_of_lt hc
  let P := m5IntQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5IntQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5IntQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cp12⟩ := m5IntCanon_capsOK hSide
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := m5IntArms_worst_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hK := authQenc_arm_kind S t
  intro v hv
  obtain ⟨hvDisp, hno⟩ := handle_to_dispatch_supp hw0 s ((authCodec S).qenc t) hv
  exact (dispatch_worst_supp (n := n) s t _ _ _ _ _ _ _ _ _ _ _ _
    (fun u hu => arm_supp_u0 hSide hq_cap hcLe _ cp1 w1 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.1 u hu) (hQA.1 u hu))
    (fun u hu => arm_supp_u0 hSide hq_cap hcLe _ cp2 w2 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.1 u hu) (hQA.2.1 u hu))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp3 w3 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.1 x hx) (hQA.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp4 w4 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.1 x hx) (hQA.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp5 w5 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.1 x hx) (hQA.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp6 w6 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp7 w7 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp8 w8 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u1 hSide hq_cap hcLe _ cp9 w9 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u1 hSide hq_cap hcLe _ cp10 w10 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp11 w11 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp12 w12 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.2.2 x hx) (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx))
    v hvDisp hno).out

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handle_worst_fits_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < b.q_total)
    (hw0 : 0 < w) (s : intShadowStHTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : IntM5Reach2 S b q_cap c0 c1 s) :
    compFitsW w sEnc (auHmAns w hw0) (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    compQFit (auHmAns w hw0) (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  let P := m5IntQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5IntQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5IntQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cp12⟩ := m5IntCanon_capsOK hSide
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := m5IntArms_worst_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hcLe : c0 + c1 ≤ b.q_total := le_of_lt hc
  refine ⟨?_, ?_⟩
  · refine (compFitsW_auHm_iff hw0 (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle) _).mpr ?_
    rw [canonHandle_eq_dispatch S b]; apply compFitsW_dispatchAuthQ
    · trivial
    all_goals first
      | exact fun u hu => (arm_worst_step hSide hq_cap hcLe _ cp1 w1 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ).2.1
      | exact fun u hu => (arm_worst_step hSide hq_cap hcLe _ cp2 w2 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp3 w3 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp4 w4 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp5 w5 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp6 w6 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp7 w7 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp8 w8 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp9 w9 wf_shiftU1_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp10 w10 wf_shiftU1_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp11 w11 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp12 w12 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ).2.1
  · refine (compQFit_auHm_iff hw0 (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle) _).mpr ?_
    rw [canonHandle_eq_dispatch S b]
    exact compQFit_dispatchAuthQ hmWorstAns (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) .v1 _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun u hu => (arm_worst_step hSide hq_cap hcLe _ cp1 w1 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ).2.2)
      (fun u hu => (arm_worst_step hSide hq_cap hcLe _ cp2 w2 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp3 w3 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp4 w4 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp5 w5 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp6 w6 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp7 w7 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp8 w8 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp9 w9 wf_shiftU1_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp10 w10 wf_shiftU1_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp11 w11 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp12 w12 wf_shiftU0_intM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ).2.2)

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handle_short_qfit_on {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < b.q_total)
    (hw0 : 0 < w) (s : intShadowStHTy.denote) (t : AuthQuery S)
    (hk0 : (authGame S).kind t = 0) (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hR : IntM5Reach2 S b q_cap c0 c1 s) :
    compQFit (auHmShortAns w hw0) AuHmShortDom (canonAuIntM5R S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  let P := m5IntQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5IntQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5IntQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, _, _, cp11, cp12⟩ := m5IntCanon_capsOK hSide
  obtain ⟨sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh11, sh12⟩ := m5IntArms_short_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hcLe : c0 + c1 ≤ b.q_total := le_of_lt hc
  have hNoRo :
      (∀ x, ((authCodec S).qenc t) ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) ∧
      (∀ x, ((authCodec S).qenc t) ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) := by
    have hK := authQenc_arm_kind S t
    exact ⟨fun x hx => hK.2.2.2.2.2.2.2.2.1 x hx hk0, fun x hx => hK.2.2.2.2.2.2.2.2.2.1 x hx hk0⟩
  refine (compQFit_auHmShort_iff hw0 AuHmShortDom (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle) _).mpr ?_
  rw [canonHandle_eq_dispatch S b]
  exact compQFit_dispatchAuthQ _ AuHmShortDom .v1 _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun u hu => arm_short_qfit hSide hq_cap hcLe hw0 _ cp1 sh1 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ)
    (fun u hu => arm_short_qfit hSide hq_cap hcLe hw0 _ cp2 sh2 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp3 sh3 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp4 sh4 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp5 sh5 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp6 sh6 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp7 sh7 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp8 sh8 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => False.elim (hNoRo.1 x hx)) (fun x hx => False.elim (hNoRo.2 x hx))
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp11 sh11 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp12 sh12 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ)

/-! ## §5. Assembly of `auHmM5DynReachG_of_exactX` & `SitesOK`/`compQFitAll` Exports -/

set_option linter.style.haveILetI false in
def auHmM5DynReachG_of_exactX (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20)
    (hxInit :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (canonAuIntM5R S b w hw0).init (.cons () .nil) ≤ 1000000000)
    (hxStep :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ q_cap →
        IntM5Reach2 S b q_cap c0 c1 s →
        exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
          (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (8800 * (authM5IntSplitNums S b).cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000))
    (hxFin :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} (bv : Bool),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
        IntM5Reach2 S b q_cap c0 c1 s →
        exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
          (canonAuIntM5R S b w hw0).finish (.cons s (.cons bv .nil)) ≤ authM5IntXF b) :
    AuHmM5DynReachG S b (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) AuHmShortDom q_cap hSide where
  Reach2 := IntM5Reach2 S b q_cap
  reachInit := fun v hv =>
    (m5IntInit_direct_all hSide hq_cap).1 v
      (mem_gsupp_auHm (by have := hSide.1.1; omega)
        (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).init) (.cons () .nil) hv)
  reachStep0 := fun _ _ hc hk0 hlen hR v hv => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    have h := handle_worst_supp hSide hq_cap hc hw0 _ _ hlen hR v hv
    simpa [hk0] using h.1
  reachStep1 := fun _ _ hc hkn hlen hR v hv => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    have h := handle_worst_supp hSide hq_cap hc hw0 _ _ hlen hR v hv
    simpa [hkn] using h.1
  fitsInit :=
    (compFitsW_auHm_iff (by have := hSide.1.1; omega)
      (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).init) (.cons () .nil)).mpr
      (m5IntInit_direct_all hSide hq_cap).2.1
  fitsStep := fun _ _ hc _ _ hlen hR => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    exact (handle_worst_fits_qfit hSide hq_cap hc hw0 _ _ hlen hR).1
  fitsFin := fun {c0 c1 s} bv _ _ hc hR => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let F := AuthKindFuels.ofBudget S b
    let cFin := canonPrfHmacC tightWidths (prfHmacM5FinishHC F)
    let P := intM5BaseParams S b q_cap c0 c1
    have hPF := m5CompParamsFit (B_byte := B_pend_expr) (B_ad := B_pend_expr) (B_arg := B_pend_arg)
      hSide hq_cap hc ⟨rfl, rfl⟩ bPendExpr_eval_le
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ P rfl rfl (intM5N0_le S b) rfl rfl rfl (Nat.zero_le _)
    have hCaps : compCapsOK (m5Kmax b) P.N0 cFin := (m5IntCanon_capsOK hSide).2.1
    have hFinOK := (m5IntFinish_tight_ok F).2
    obtain ⟨_, hFits, _, _⟩ := evalCompShp_sound hmWorstAns
      (fun P' hW' => hmWorstAns_vshpOK P' hW') cFin false [intM5FpSt, .fixed] P
      (.cons s (.cons bv .nil)) hPF hCaps (And.intro hR (And.intro trivial trivial)) hFinOK
    exact (compFitsW_auHm_iff _ cFin (.cons s (.cons bv .nil))).mpr hFits
  xInit := hxInit
  xStep := hxStep
  xFin := hxFin
  respStep := fun _ _ hc _ _ hlen hR v hv => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    exact (handle_worst_supp hSide hq_cap hc hw0 _ _ hlen hR v hv).2
  qShortStepOn := fun _ _ hc _ hlen hR => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    exact (handle_worst_fits_qfit hSide hq_cap hc hw0 _ _ hlen hR).2
  qShortStepOn_shortDom := fun _ _ hc hk0 hlen hR => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    exact handle_short_qfit_on hSide hq_cap hc hw0 _ _ hk0 hlen hR

def auHmM5DynReach_of_exactX (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (hxInit :
      let hw0 : 0 < w := by have := hs.1.1; omega
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (canonAuIntM5R S b w hw0).init (.cons () .nil) ≤ 1000000000)
    (hxStep :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ n →
        IntM5Reach2 S b n c0 c1 s →
        exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
          (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (8800 * (authM5IntSplitNums S b).cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000))
    (hxFin :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} (bv : Bool),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
        IntM5Reach2 S b n c0 c1 s →
        exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
          (canonAuIntM5R S b w hw0).finish (.cons s (.cons bv .nil)) ≤ authM5IntXF b) :
    AuHmM5DynReach S b hs :=
  auHmM5DynReachG_of_exactX S b (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hxInit hxStep hxFin

set_option linter.style.haveILetI false in
theorem m5IntInit_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let cInit := canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).init
    let P := intM5BaseParams S b q_cap 0 0
    SitesOK hmWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cInit (.cons () .nil) ∧
    compQFitAll hmWorstAns (QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
      (B_byte0.eval P) (B_byte0.eval P)) cInit (.cons () .nil) :=
  let h := m5IntInit_direct_all hSide hq_cap
  ⟨h.2.2.1, h.2.2.2⟩

set_option linter.style.haveILetI false in
theorem m5IntFin_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    (s : intShadowStHTy.denote) (bv : Bool) (hR : IntM5Reach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let F := AuthKindFuels.ofBudget S b
    let cFin := canonPrfHmacC tightWidths (prfHmacM5FinishHC F)
    let P := intM5BaseParams S b q_cap c0 c1
    SitesOK hmWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_pend_expr.eval P)) e')
      cFin (.cons s (.cons bv .nil)) ∧
    compQFitAll hmWorstAns (QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
      (B_pend_expr.eval P) (B_pend_arg.eval P)) cFin (.cons s (.cons bv .nil)) := by
  intro hw0 F cFin P
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit (B_byte := B_pend_expr) (B_ad := B_pend_expr) (B_arg := B_pend_arg)
    hSide hq_cap hc ⟨rfl, rfl⟩ bPendExpr_eval_le
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ P rfl rfl (intM5N0_le S b) rfl rfl rfl (Nat.zero_le _)
  have hCaps : compCapsOK (m5Kmax b) P.N0 cFin := (m5IntCanon_capsOK hSide).2.1
  have hFinOK := (m5IntFinish_tight_ok F).2
  obtain ⟨_, _, hQAll, hSites⟩ := evalCompShp_sound hmWorstAns
    (fun P' hW' => hmWorstAns_vshpOK P' hW') cFin false [intM5FpSt, .fixed] P
    (.cons s (.cons bv .nil)) hPF hCaps (And.intro hR (And.intro trivial trivial)) hFinOK
  have ht : isTightByteCap B_pend_expr = true := by decide
  rw [ht] at hSites
  exact ⟨hSites, hQAll⟩

set_option linter.style.haveILetI false in
private theorem arm_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    {argT : Ty pqAtomicSig} {argShp stOut : VShp} {B_resp : Lin10} {capResp : ℕ}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy))
    (hCaps : compCapsOK (m5Kmax b) (intM5N0 S b) cArm)
    (hArm : checkArmWorstRespM5B intM5FpSt stOut B_resp capResp argShp cArm = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = intM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : argT.denote} {s : intShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P argT x argShp)
    (hSt : VShpOK P intShadowStHTy s intM5FpSt)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    SitesOK hmWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cArm (.cons x (.cons s (.cons qv .nil))) ∧
    compQFitAll hmWorstAns (QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
      (B_ad_worst.eval P) (B_byte0.eval P)) cArm (.cons x (.cons s (.cons qv .nil))) := by
  intro hw0
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit (B_byte := B_byte0) (B_ad := B_ad_worst) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 (hN0 ▸ intM5N0_le S b) hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (m5Kmax b) P.N0 cArm := hN0 ▸ hCaps
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0
    L_list0 N_nat0 [argShp, intM5FpSt, qFullShp] cArm
  have hArm0 : (match r.2 with
      | .prod rShp sOut =>
          r.1 && leShp sOut stOut && shpFitsB B_resp L_list0 N_nat0 rShp && checkRespShpB capResp rShp
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | ⟨rShp, sOut⟩ | _ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  simp only [Bool.and_eq_true] at hArm0
  obtain ⟨_, _, hQAll, hSites⟩ := evalCompShp_sound hmWorstAns
    (fun P' hW' => hmWorstAns_vshpOK P' hW') cArm false [argShp, intM5FpSt, qFullShp] P
    (.cons x (.cons s (.cons qv .nil))) hPF hCaps'
    (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1.1
  have ht : isTightByteCap B_byte0 = true := by decide
  rw [ht] at hSites
  exact ⟨hSites, hQAll⟩

set_option linter.style.haveILetI false in
theorem m5IntHandle_arms_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    (s : intShadowStHTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hR : IntM5Reach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let F := AuthKindFuels.ofBudget S b
    let qv := (authCodec S).qenc t
    let R_e : ∀ {Γ : List (Ty pqAtomicSig)} {ty : Ty pqAtomicSig},
        Expr pqAtomicOps Γ ty → Env Γ → Prop :=
      fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤
        opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e'
    let Q_q := QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000)
        (2 * (q_cap / 9) + 1950000)
    (∀ u, qv = .inl u →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm1 S F)) (.cons u (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm1 S F)) (.cons u (.cons s (.cons qv .nil)))) ∧
    (∀ u, qv = .inr (.inl u) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm2 S F)) (.cons u (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm2 S F)) (.cons u (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inl x)) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm3 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm3 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inl x))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm4 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm4 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm5 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm5 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm6 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm6 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm7 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm7 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm8 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm8 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm9 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm9 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm10 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm10 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm11 S)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm11 S)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (m5IntArm12 S)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (m5IntArm12 S)) (.cons x (.cons s (.cons qv .nil)))) := by
  intro hw0 F qv R_e Q_q
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  let P := m5IntQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5IntQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5IntQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cp12⟩ := m5IntCanon_capsOK hSide
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := m5IntArms_worst_ok S F
  have hQA := qenc_arm_vshpOK hQ
  have hPW0 : P.W0 = q_cap / 9 := hW0
  have hPeval :
      P.W0 = q_cap / 9 ∧ B_byte0.eval P = 2 * (q_cap / 9) + 1950000 ∧
      B_dom0.eval P + 30000 = q_cap / 9 + 30000 ∧ B_mk0.eval P = 14563 ∧
      B_dom0.eval P = q_cap / 9 ∧ B_ad_worst.eval P = q_cap / 9 + 965000 := by
    dsimp only [B_byte0, B_dom0, B_mk0, B_ad_worst, Lin10.wireW, Lin10.const, Lin10.eval]
    refine ⟨hPW0, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hConv : ∀ {argT : Ty pqAtomicSig}
      (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStHTy))
      (x : argT.denote),
      (SitesOK hmWorstAns (fun e' ρ' =>
        exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
        cArm (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll hmWorstAns (QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
         (B_ad_worst.eval P) (B_byte0.eval P)) cArm (.cons x (.cons s (.cons qv .nil)))) →
      SitesOK hmWorstAns R_e cArm (.cons x (.cons s (.cons qv .nil))) ∧
        compQFitAll hmWorstAns Q_q cArm (.cons x (.cons s (.cons qv .nil))) := by
    intro argT cArm x h
    dsimp only [R_e, Q_q]
    rwa [hPeval.1, hPeval.2.1, hPeval.2.2.1, hPeval.2.2.2.1, hPeval.2.2.2.2.1, hPeval.2.2.2.2.2] at h
  exact ⟨
    fun u hu => hConv _ u (arm_sites_qfit hSide hq_cap hc _ cp1 w1 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ),
    fun u hu => hConv _ u (arm_sites_qfit hSide hq_cap hc _ cp2 w2 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp3 w3 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp4 w4 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp5 w5 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp6 w6 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp7 w7 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp8 w8 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp9 w9 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp10 w10 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp11 w11 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp12 w12 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ)⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynGlue
