/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynGlue -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WHonestBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Audit-M5 `Auth.int` Honest-Run State & Response-Length Certificate (`AuthM5WIntHonest`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Defines `AuHmM5HonestReachG` / `AuHmM5HonestReach` on `canonAuIntM5R S b w hw0` and constructs
`auHmM5HonestReachG` and `auHmM5HonestReach` using `AuthM5WHonestBase`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntHonest

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup kyberCtLen prfHmacSpec primSpec)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT idealShadowTy recvQTy sendQTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac embedCtx embedTy embedVar mapComp
  mapExpr tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5StateTy liftM5Comp1 liftM5PrimChal1 m5CorruptB m5GenOpkB m5GenSpkB
  m5InitPrin1KeyB m5RegisterB roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA
  prepareAuthM5RecvHC prepareAuthM5SendHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (RSIntArm
  addNonB2IfSBAtomicE intArmStateTy intShadowStTy m5IntBaseArmC prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (intShadowStHTy
  m5IntRecvArmHC m5IntRecvHC m5IntSendArmHC m5IntSendHC prfHmacM5HandleHC prfHmacM5InitHC
  prfHmacM5_1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats (intM5H_inRange)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh
  avoidsDhSecrets_of_not_contains compNoDhB compNoDhB_sound containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (gsupp_shadowInitC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (canonAuIntM5R)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps (compNoDhB_dispatchAuthQ
  compNoDhB_liftM5Comp1_tlPrfHmac compNoDhB_liftM5PrimChal1_tlPrfHmac compNoDhB_shadowArmC
  compNoDhB_shadowBindC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynGlue (AuHmM5DynReach AuHmM5DynReachG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WHonestBase (HVal InGsuppAP InGsuppHm InGsuppW
  KVal LegHmLeOk LegLeOk RoBothExInv SatHEnv SatHV SatKEnv SatKV authRdec_ok encode_authRdec_le_n
  env_get_succ_loc env_get_zero_loc evalHonC evalHonC_sound evalKC evalKC_soundW evalLegC
  evalLegC_sound evalLegHmC evalLegHmC_sound freeze_supportWhere gsuppW_dispatchAuthQ
  gsuppW_shadowArmC gsuppW_shadowBindC gsupp_canonPrfHmacC_hmHonAns gsupp_handle_barrier_hm
  gsupp_init_barrier_hm hbM5Base_leg0_ok hbM5Base_leg11_ok hbM5Base_leg1_ok hbM5Base_leg2_ok
  hbM5Base_leg3_ok hbM5St hbM5St_withRo hbM5St_withRoot hbRecvQ hbRespTarget hbSendQ hbShadow
  hmHonAns hmHonAnsAi kvBadRecvQ leHV leHV_sound m5HonBaseWrap mem_gsuppHm_bind_liftPrimComp
  mem_gsuppHm_caseOpt mem_gsuppHm_ite mem_gsuppHm_letV mem_gsuppHm_ret mem_gsuppW_bind
  mem_gsuppW_liftM5Comp1 mem_gsuppW_liftM5PrimChal1_hm mem_gsuppW_ret mkPair mkPair_eq
  mk_hbRecvQ_sat mk_hbSendQ_sat prepareAuthM5SendHC_none_of_len_ne recvNoOPK_qenc_inv
  recvOPK_qenc_inv recv_query_aeadCt_le roBothExInv_empty roM5ShadowArmC_false_exInv
  roRootM5ShadowArmC_false_exInv ro_32_of_hbM5St root_32_of_hbM5St satHEnv_cons satHEnv_nil
  satHV_respDrKey satHV_respNone satHV_respRootKdf satHV_top sendNoOPK_qenc_inv sendOPK_qenc_inv
  send_query_m0_m1_le sndHV sndHV_sound syncM5ShadowRespC_exInv wireSec_honest_imp_hm)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuIntSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (IntAnsHonest UnboundedAuthSide)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)

/-! ## §1. Honest Reachability Contract (`AuHmM5HonestReachG` & `AuHmM5HonestReach`) -/

/-- `AuIntSide`-parametric honest-run state & response-length certificate on `canonAuIntM5R`. -/
structure AuHmM5HonestReachG (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (D : AuHmM5DynReachG S b Q_bare Q_short q_cap hSide) where
  HonestSt : (canonAuIntM5R S b w (by have := hSide.1.1; omega)).σ.denote → Prop
  honInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    ∀ v ∈ supportWhere (fun q y => ∃ a, IntAnsHonest ((auHmWS w hw0).wireIso.toQ q) a ∧
        (auHmWS w hw0).wireIso.ansBack q a = y)
      (wireEval (canonAuIntM5R S b w hw0).init (.cons () .nil)),
      HonestSt v.2
  honStep :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      D.Reach2 c0 c1 s → HonestSt s →
      ∀ v ∈ supportWhere (fun q y => ∃ a, IntAnsHonest ((auHmWS w hw0).wireIso.toQ q) a ∧
          (auHmWS w hw0).wireIso.ansBack q a = y)
        (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HonestSt v.2

abbrev AuHmM5HonestReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmM5DynReach S b hs) :=
  AuHmM5HonestReachG S b (AuIntSide.of_unboundedAuthSide hs) D

/-! ## §2. State Shape & `rfl` Arm Certificates -/

private def hbIntM5St : HVal :=
  mkPair (mkPair (mkPair hbM5St .top) .top) hbShadow

private def IntM5HonestSt (n : ℕ) (s : intShadowStHTy.denote) : Prop :=
  SatHV (n / 18) ((n - 14000) / 9) intShadowStHTy hbIntM5St s ∧ RoBothExInv s.1.1.2

private theorem hb_m5IntInit_ok (S : Setup) (b : QueryBudget) :
    leHV (sndHV (evalHonC (prfHmacM5_1KeyKindProgH S b).init [.top])) hbIntM5St = true := rfl

private theorem hb_m5IntSend_true_ok (S : Setup) (F : AuthKindFuels) :
    LegHmLeOk (m5IntSendHC S F true)
      [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow]
      (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow) := ⟨rfl⟩

private theorem hb_m5IntSend_false_ok (S : Setup) (F : AuthKindFuels) :
    LegHmLeOk (m5IntSendHC S F false)
      [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow]
      (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow) := ⟨rfl⟩

private theorem hb_m5IntRecv_true_ok (S : Setup) (F : AuthKindFuels) :
    LegHmLeOk (m5IntRecvHC S F true)
      [mkPair (mkPair (mkPair hbM5St .top) hbRecvQ) hbShadow]
      (mkPair (mkPair hbRespTarget hbM5St) .top) := ⟨rfl⟩

private theorem hb_m5IntRecv_false_ok (S : Setup) (F : AuthKindFuels) :
    LegHmLeOk (m5IntRecvHC S F false)
      [mkPair (mkPair (mkPair hbM5St .top) hbRecvQ) hbShadow]
      (mkPair (mkPair hbRespTarget hbM5St) .top) := ⟨rfl⟩

/-! ## §3. Early-Reject Certificates for `m5IntSendHC` & `m5IntRecvHC` -/

private abbrev IntRecvCtx0 : List (Ty pqSig) :=
  [.prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]
private abbrev IntRecvCtx1 : List (Ty pqSig) := authM5StateTy :: IntRecvCtx0
private abbrev IntRecvCtx2 : List (Ty pqSig) := intArmStateTy :: IntRecvCtx1
private abbrev IntRecvCtx3 : List (Ty pqSig) := recvQTy :: IntRecvCtx2
private abbrev IntRecvCtx4 : List (Ty pqSig) := idealShadowTy :: IntRecvCtx3

private theorem kv_m5IntRecvPrep_true (S : Setup) (K_on : ℕ) :
    evalKC (prepareAuthM5RecvHC (Γ₁ := IntRecvCtx1) (Γ₂ := IntRecvCtx3) (Γ₃ := IntRecvCtx4)
      (Δ := IntRecvCtx4) false S K_on true .zero .zero .zero)
      [.any, kvBadRecvQ, .any, .any, .any] = .optNone := rfl

private theorem kv_m5IntRecvPrep_false (S : Setup) (K_on : ℕ) :
    evalKC (prepareAuthM5RecvHC (Γ₁ := IntRecvCtx1) (Γ₂ := IntRecvCtx3) (Γ₃ := IntRecvCtx4)
      (Δ := IntRecvCtx4) false S K_on false .zero .zero .zero)
      [.any, kvBadRecvQ, .any, .any, .any] = .optNone := rfl

private theorem m5IntSendHC_of_len_ne (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (mst : authM5AtomicTy.denote) (arm : (embedTy intArmStateTy).denote)
    (xv : authSendQAtomicTy.denote) (sh : shA.denote)
    (hne : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {out : (embedTy (.prod RSIntArm idealShadowTy)).denote}
    (hout : InGsuppHm (m5IntSendHC S F opk) (.cons (((mst, arm), xv), sh) .nil) out) :
    out.1.1.1 = _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach.respNoneVal ∧
    out.1.1.2 = mst ∧ out.2 = sh := by
  dsimp only [m5IntSendHC] at hout
  obtain ⟨mst0, hmst, hout⟩ := mem_gsuppHm_letV hout
  obtain ⟨arm0, harm, hout⟩ := mem_gsuppHm_letV hout
  obtain ⟨x0, hx0, hout⟩ := mem_gsuppHm_letV hout
  obtain ⟨sh0, hsh, hout⟩ := mem_gsuppHm_letV hout
  obtain ⟨bu0, _, hout⟩ := mem_gsuppHm_letV hout
  have hmst' : mst0 = mst := hmst
  have hx0' : x0 = xv := hx0
  have hsh' : sh0 = sh := hsh
  rcases mem_gsuppHm_ite hout with ⟨_, ht⟩ | ⟨_, hf⟩
  · have hret := mem_gsuppHm_ret ht
    have h1 : out.1.1.1 = _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach.respNoneVal := by
      rw [hret]; rfl
    have h2 : out.1.1.2 = mst := by rw [hret]; exact hmst'
    have h3 : out.2 = sh := by rw [hret]; exact hsh'
    exact ⟨h1, h2, h3⟩
  · obtain ⟨p?, hp?, hout⟩ := mem_gsuppHm_bind_liftPrimComp hf
    have hp_none : p? = none :=
      prepareAuthM5SendHC_none_of_len_ne S F.K_on F.K_ro opk _ _ _ _
        (by simpa [Env.get, embedVar, Ext.wk, hx0'] using hne) hp?
    rcases mem_gsuppHm_caseOpt hout with ⟨_, hn⟩ | ⟨_, hs, _⟩
    · have hret := mem_gsuppHm_ret hn
      have h1 : out.1.1.1 = _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach.respNoneVal := by
        rw [hret]; rfl
      have h2 : out.1.1.2 = mst := by rw [hret]; exact hmst'
      have h3 : out.2 = sh := by rw [hret]; exact hsh'
      exact ⟨h1, h2, h3⟩
    · have : p? = some _ := hs
      rw [hp_none] at this; exact nomatch this

private theorem m5IntRecvHC_of_kemCt_ne (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (mst : authM5AtomicTy.denote) (arm : (embedTy intArmStateTy).denote)
    (xv : authRecvQAtomicTy.denote) (sh : shA.denote)
    (hne : xv.2.2.2.1.2.2.2.2.2.length ≠ kyberCtLen)
    {out : (embedTy RSIntArm).denote}
    (hout : InGsuppHm (m5IntRecvHC S F opk) (.cons (((mst, arm), xv), sh) .nil) out) :
    out.1.1 = _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach.respNoneVal ∧
    out.1.2 = mst := by
  dsimp only [m5IntRecvHC] at hout
  obtain ⟨mst0, hmst, hout⟩ := mem_gsuppHm_letV hout
  obtain ⟨arm0, _, hout⟩ := mem_gsuppHm_letV hout
  obtain ⟨x0, hx0, hout⟩ := mem_gsuppHm_letV hout
  obtain ⟨sh0, _, hout⟩ := mem_gsuppHm_letV hout
  have hmst' : mst0 = mst := hmst
  have hx0' : x0 = xv := hx0
  obtain ⟨p?, hp?, hout⟩ := mem_gsuppHm_bind_liftPrimComp hout
  have hxKV : SatKV kvBadRecvQ recvQTy x0 := by
    rw [hx0']; exact ⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial, trivial, hne⟩, trivial⟩
  have hEnv : SatKEnv (Γ := IntRecvCtx4) [.any, kvBadRecvQ, .any, .any, .any]
      (.cons sh0 (.cons x0 (.cons arm0 (.cons mst0 (.cons (((mst, arm), xv), sh) .nil))))) :=
    ⟨trivial, hxKV, trivial, trivial, trivial, trivial⟩
  have hSat := evalKC_soundW _ _ _ hEnv p? hp?
  have hp_none : p? = none := by
    cases opk
    · rw [kv_m5IntRecvPrep_false] at hSat; exact hSat
    · rw [kv_m5IntRecvPrep_true] at hSat; exact hSat
  rcases mem_gsuppHm_caseOpt hout with ⟨_, hn⟩ | ⟨_, hs, _⟩
  · have hret := mem_gsuppHm_ret hn
    exact ⟨by rw [hret]; rfl, by rw [hret]; exact hmst'⟩
  · have : p? = some _ := hs
    rw [hp_none] at this; exact nomatch this

/-! ## §4. Per-Arm Honest Preservation & `NoDhSecretsAuth` -/

private theorem m5IntBaseArm_honest (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (hOk : LegLeOk (m5HonBaseWrap step) [mkPair hbM5St .top] (mkPair hbRespTarget hbM5St))
    {n : ℕ} (xv : (embedTy arg).denote) (s : intShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : IntM5HonestSt n s)
    {v : (Ty.prod (authCodec S).R intShadowStHTy).denote}
    (hv : InGsuppW hmHonAnsAi (shadowArmC (sh := shA) (m5IntBaseArmC S step))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ IntM5HonestSt n v.2 := by
  refine gsuppW_shadowArmC hmHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      IntM5HonestSt n (st, sh))
    (m5IntBaseArmC S step) xv s qt (fun out hout => ?_) v hv
  dsimp only [m5IntBaseArmC] at hout
  obtain ⟨rsm, hrsm, hret⟩ := mem_gsuppW_bind hout
  have hout_eq := mem_gsuppW_ret hret
  have hrsmAP : InGsuppAP (m5HonBaseWrap step)
      (Env.cons (t := embedTy (.prod authM5StateTy arg)) (s.1.1.1, xv) .nil) rsm :=
    mem_gsuppW_liftM5PrimChal1_hm (m5HonBaseWrap step) _ _ rfl hrsm
  have hEnv : SatHEnv (n / 18) ((n - 14000) / 9) [mkPair hbM5St .top]
      (Env.cons (t := embedTy (.prod authM5StateTy arg)) (s.1.1.1, xv) .nil) :=
    satHEnv_cons (by rw [mkPair_eq]; exact ⟨hHon.1.1.1.1, satHV_top _ _ _ _⟩) satHEnv_nil
  have hRsm : SatHV (n / 18) ((n - 14000) / 9) (embedTy RSM5) (mkPair hbRespTarget hbM5St) rsm :=
    leHV_sound (embedTy RSM5) hOk.ok (evalLegC_sound (m5HonBaseWrap step) _ _ hEnv rsm hrsmAP.mem)
  rw [mkPair_eq] at hRsm
  have ho : out = (rsm.1, ((rsm.2, s.1.1.2), s.1.2)) := by
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2] at hout_eq
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at hout_eq
    exact hout_eq
  rw [ho]
  exact ⟨hRsm.1, ⟨⟨⟨hRsm.2, trivial⟩, trivial⟩, hHon.1.2⟩, hHon.2⟩

private theorem m5IntSendArm_honest (S : Setup) (F : AuthKindFuels) (opk : Bool) {n : ℕ}
    (xv : authSendQAtomicTy.denote) (s : intShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : IntM5HonestSt n s)
    (hLen : xv.2.2.2.1.length = xv.2.2.2.2.length → xv.2.2.2.1.length ≤ n / 18)
    {v : (Ty.prod (authCodec S).R intShadowStHTy).denote}
    (hv : InGsuppW hmHonAnsAi (m5IntSendArmHC S F opk) (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ IntM5HonestSt n v.2 := by
  refine gsuppW_shadowBindC hmHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      IntM5HonestSt n (st, sh))
    _ _ xv s qt (fun out hout res hres => ?_) v hv
  have houtHm : InGsuppHm (m5IntSendHC S F opk)
      (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy))
        (((s.1.1.1, s.1.2), xv), s.2) .nil) out := by
    have h1 := mem_gsuppW_liftM5Comp1 hmHonAnsAi tlPrfHmac (m5IntSendHC S F opk) _ _ rfl hout
    exact ⟨h1.mem⟩
  obtain ⟨syncOut, hsync, hret⟩ := mem_gsuppW_bind hres
  have hres_eq := mem_gsuppW_ret hret
  have hres_eq' : res = (syncOut.1, (syncOut.2, out.1.2)) := by
    dsimp only [Expr.eval, Expr.v0, Expr.v1] at hres_eq
    rw [env_get_zero_loc, env_get_succ_loc, env_get_zero_loc] at hres_eq
    exact hres_eq
  have hOutBounds : SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget out.1.1.1 ∧
      SatHV (n / 18) ((n - 14000) / 9) authM5AtomicTy hbM5St out.1.1.2 ∧
      SatHV (n / 18) ((n - 14000) / 9) shA hbShadow out.2 := by
    by_cases hmEq : xv.2.2.2.1.length = xv.2.2.2.2.length
    · have hEnv : SatHEnv (n / 18) ((n - 14000) / 9)
          [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow]
          (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy))
            (((s.1.1.1, s.1.2), xv), s.2) .nil) :=
        satHEnv_cons (by
          rw [mkPair_eq, mkPair_eq, mkPair_eq]
          exact ⟨⟨⟨hHon.1.1.1.1, trivial⟩, mk_hbSendQ_sat xv hmEq (hLen hmEq)⟩, hHon.1.2⟩) satHEnv_nil
      have hOk : leHV (evalLegHmC (m5IntSendHC S F opk)
          [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow])
          (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow) = true := by
        cases opk
        · exact (hb_m5IntSend_false_ok S F).ok
        · exact (hb_m5IntSend_true_ok S F).ok
      have hSat := leHV_sound _ hOk (evalLegHmC_sound (m5IntSendHC S F opk) _ _ hEnv out houtHm.mem)
      rw [mkPair_eq, mkPair_eq, mkPair_eq] at hSat
      exact ⟨hSat.1.1.1, hSat.1.1.2, hSat.2⟩
    · obtain ⟨hr, hm, hsh⟩ := m5IntSendHC_of_len_ne S F opk s.1.1.1 s.1.2 xv s.2 hmEq houtHm
      exact ⟨hr ▸ satHV_respNone, hm ▸ hHon.1.1.1.1, hsh ▸ hHon.1.2⟩
  obtain ⟨hS1, hS2, hAvl'⟩ := syncM5ShadowRespC_exInv hmHonAnsAi F.K_cap (.fst .v0) (.snd (.fst .v2))
    (.cons out.1 (.cons xv (.cons s.1 (.cons qt .nil))))
    hHon.2 (ro_32_of_hbM5St hOutBounds.2.1) (root_32_of_hbM5St hOutBounds.2.1) hsync
  have hS1' : syncOut.1 = out.1.1.1 := by
    dsimp only [Expr.eval, Expr.v0] at hS1; rw [env_get_zero_loc] at hS1; exact hS1
  have hS2' : syncOut.2.1 = out.1.1.2 := by
    dsimp only [Expr.eval, Expr.v0] at hS2; rw [env_get_zero_loc] at hS2; exact hS2
  rw [hres_eq', hS1']
  exact ⟨hOutBounds.1, ⟨⟨⟨hS2'.symm ▸ hOutBounds.2.1, trivial⟩, trivial⟩, hOutBounds.2.2⟩, hAvl'⟩

private theorem m5IntRecvArm_honest (S : Setup) (F : AuthKindFuels) (opk : Bool) {n : ℕ}
    (xv : authRecvQAtomicTy.denote) (s : intShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : IntM5HonestSt n s)
    (hLen : xv.2.2.2.1.2.2.2.2.2.length = kyberCtLen → xv.2.2.2.2.2.2.length ≤ (n - 14000) / 9)
    {v : (Ty.prod (authCodec S).R intShadowStHTy).denote}
    (hv : InGsuppW hmHonAnsAi (m5IntRecvArmHC S F opk) (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ IntM5HonestSt n v.2 := by
  refine gsuppW_shadowBindC hmHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      IntM5HonestSt n (st, sh))
    _ _ xv s qt (fun out hout res hres => ?_) v hv
  obtain ⟨r0, hr0, hret0⟩ := mem_gsuppW_bind hout
  have hout_eq := mem_gsuppW_ret hret0
  have hout_eq' : out = (r0, s.2) := by
    dsimp only [Expr.eval, Expr.v0, Expr.v3] at hout_eq
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at hout_eq
    exact hout_eq
  have hr0Hm : InGsuppHm (m5IntRecvHC S F opk)
      (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy))
        (((s.1.1.1, s.1.2), xv), s.2) .nil) r0 := by
    have h1 := mem_gsuppW_liftM5Comp1 hmHonAnsAi tlPrfHmac (m5IntRecvHC S F opk) _ _ rfl hr0
    generalize m5IntRecvHC S F opk = c at h1 ⊢
    exact ⟨h1.mem⟩
  obtain ⟨syncOut, hsync, hret⟩ := mem_gsuppW_bind hres
  have hres_eq := mem_gsuppW_ret hret
  have hres_eq' : res = (syncOut.1, (syncOut.2, out.1.2)) := by
    dsimp only [Expr.eval, Expr.v0, Expr.v1] at hres_eq
    rw [env_get_zero_loc, env_get_succ_loc, env_get_zero_loc] at hres_eq
    exact hres_eq
  have hR0Bounds : SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r0.1.1 ∧
      SatHV (n / 18) ((n - 14000) / 9) authM5AtomicTy hbM5St r0.1.2 := by
    by_cases hkem : xv.2.2.2.1.2.2.2.2.2.length = kyberCtLen
    · have hEnv : SatHEnv (n / 18) ((n - 14000) / 9)
          [mkPair (mkPair (mkPair hbM5St .top) hbRecvQ) hbShadow]
          (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy))
            (((s.1.1.1, s.1.2), xv), s.2) .nil) :=
        satHEnv_cons (by
          rw [mkPair_eq, mkPair_eq, mkPair_eq]
          exact ⟨⟨⟨hHon.1.1.1.1, trivial⟩, mk_hbRecvQ_sat xv (hLen hkem)⟩, hHon.1.2⟩) satHEnv_nil
      have hOk : leHV (evalLegHmC (m5IntRecvHC S F opk)
          [mkPair (mkPair (mkPair hbM5St .top) hbRecvQ) hbShadow])
          (mkPair (mkPair hbRespTarget hbM5St) .top) = true := by
        cases opk
        · exact (hb_m5IntRecv_false_ok S F).ok
        · exact (hb_m5IntRecv_true_ok S F).ok
      have hSat : SatHV (n / 18) ((n - 14000) / 9) (embedTy RSIntArm)
          (mkPair (mkPair hbRespTarget hbM5St) .top) r0 := by
        generalize m5IntRecvHC S F opk = c at hOk hr0Hm
        exact leHV_sound _ hOk (evalLegHmC_sound c _ _ hEnv r0 hr0Hm.mem)
      rw [mkPair_eq, mkPair_eq] at hSat
      exact ⟨hSat.1.1, hSat.1.2⟩
    · obtain ⟨hr, hm⟩ := m5IntRecvHC_of_kemCt_ne S F opk s.1.1.1 s.1.2 xv s.2 hkem hr0Hm
      exact ⟨hr ▸ satHV_respNone, hm ▸ hHon.1.1.1.1⟩
  rw [hout_eq'] at hsync hres_eq' ⊢
  obtain ⟨hS1, hS2, hAvl'⟩ := syncM5ShadowRespC_exInv hmHonAnsAi F.K_cap (.fst .v0) (.snd (.fst .v2))
    (.cons r0 (.cons xv (.cons s.1 (.cons qt .nil))))
    hHon.2 (ro_32_of_hbM5St hR0Bounds.2) (root_32_of_hbM5St hR0Bounds.2) hsync
  have hS1' : syncOut.1 = r0.1.1 := by
    dsimp only [Expr.eval, Expr.v0] at hS1; rw [env_get_zero_loc] at hS1; exact hS1
  have hS2' : syncOut.2.1 = r0.1.2 := by
    dsimp only [Expr.eval, Expr.v0] at hS2; rw [env_get_zero_loc] at hS2; exact hS2
  rw [hres_eq', hS1']
  exact ⟨hR0Bounds.1, ⟨⟨⟨hS2'.symm ▸ hR0Bounds.2, trivial⟩, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem m5IntRoArm_honest (S : Setup) (F : AuthKindFuels) {n : ℕ}
    (xv : (PB 192).denote) (s : intShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : IntM5HonestSt n s)
    {v : (Ty.prod (authCodec S).R intShadowStHTy).denote}
    (hv : InGsuppW hmHonAnsAi
      (shadowArmC (sh := shA)
        (.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ IntM5HonestSt n v.2 := by
  refine gsuppW_shadowArmC hmHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      IntM5HonestSt n (st, sh))
    _ xv s qt (fun out hout => ?_) v hv
  obtain ⟨roOut, hroOut, hret⟩ := mem_gsuppW_bind hout
  have hout_eq : out = (roOut.1, (roOut.2, s.1.2)) := by
    have h := mem_gsuppW_ret hret
    dsimp only [Expr.eval, Expr.v0, Expr.v2] at h
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at h
    exact h
  obtain ⟨dk, roList', roAvl', hSome, hdk, hAvl', hList⟩ :=
    roM5ShadowArmC_false_exInv aiPrfHmac hmHonAnsAi F.K_cap (.fst .v1) .v0
      (.cons xv (.cons s.1 (.cons qt .nil))) hHon.2 hroOut
  rw [hout_eq, hSome]
  exact ⟨satHV_respDrKey hdk, ⟨⟨⟨hbM5St_withRo hHon.1.1.1.1 hList, trivial⟩, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem m5IntRoRootArm_honest (S : Setup) (F : AuthKindFuels) {n : ℕ}
    (xv : (Ty.prod (PB 32) (PB 32)).denote) (s : intShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : IntM5HonestSt n s)
    {v : (Ty.prod (authCodec S).R intShadowStHTy).denote}
    (hv : InGsuppW hmHonAnsAi
      (shadowArmC (sh := shA)
        (.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)))))))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ IntM5HonestSt n v.2 := by
  refine gsuppW_shadowArmC hmHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      IntM5HonestSt n (st, sh))
    _ xv s qt (fun out hout => ?_) v hv
  obtain ⟨roOut, hroOut, hret⟩ := mem_gsuppW_bind hout
  have hout_eq : out.1 = roOut.1 ∧ out.2.1 = roOut.2 := by
    have h := mem_gsuppW_ret hret
    dsimp only [Expr.eval, Expr.v0] at h
    rw [env_get_zero_loc] at h
    exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
  obtain ⟨kp, rootList', rootAvl', hSome, hkp, hAvl', hList⟩ :=
    roRootM5ShadowArmC_false_exInv aiPrfHmac hmHonAnsAi F.K_cap (.fst .v1) .v0
      (.cons xv (.cons s.1 (.cons qt .nil))) hHon.2 hroOut
  have hout_eq' : out = (roOut.1, (roOut.2, out.2.2)) :=
    Prod.ext hout_eq.1 (Prod.ext hout_eq.2 rfl)
  rw [hout_eq', hSome]
  exact ⟨satHV_respRootKdf hkp, ⟨⟨⟨hbM5St_withRoot hHon.1.1.1.1 hList, trivial⟩, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem m5IntNoneArm_honest (S : Setup) {n : ℕ}
    (xv : (Ty.unit : Ty pqAtomicSig).denote) (s : intShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : IntM5HonestSt n s)
    {v : (Ty.prod (authCodec S).R intShadowStHTy).denote}
    (hv : InGsuppW hmHonAnsAi (.ret (.pair aNoneAtomicE .v1))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ IntM5HonestSt n v.2 := by
  have ho := mem_gsuppW_ret hv
  dsimp only [aNoneAtomicE, Expr.eval, Expr.v1] at ho
  rw [env_get_succ_loc, env_get_zero_loc] at ho
  rw [ho]
  exact ⟨satHV_respNone, hHon⟩

private theorem prfHmac_cod_noDh (g : pqPrfHmacIface.Tag) :
    containsDhSecretsB (pqPrfHmacIface.cod g) = false := by
  rcases g with (t | t) | _
  · cases t <;> rfl
  · cases t <;> rfl
  · rfl

private theorem m5IntH_noDh_handle_loc (S : Setup) (b : QueryBudget) :
    compNoDhB (prfHmacM5_1KeyKindProgH S b).handle = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩
  · refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
    exact compNoDhB_liftM5Comp1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl)
  · refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
    exact compNoDhB_liftM5Comp1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl)
  · refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
    dsimp only [compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5Comp1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl), rfl⟩
  · refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
    dsimp only [compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5Comp1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl), rfl⟩
  · exact compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl)
  · rfl
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩

private theorem m5IntHandle_noDhSecrets_hon (S : Setup) (b : QueryBudget)
    (s : intShadowStHTy.denote) (q : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × intShadowStHTy.denote)
    (hv : v ∈ gsupp pqPrfHmacIface hmHonAns
      (wireEval (prfHmacM5_1KeyKindProgH S b).handle (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ rfl s,
     avoidsDhSecrets_of_not_contains _ rfl q, trivial⟩
  have hAv := compNoDhB_sound (I := pqPrfHmacIface)
    (fun s0 => by cases s0 with | bool => rfl | index _ => rfl | base bs => cases bs <;> rfl)
    prfHmac_cod_noDh hmHonAns (prfHmacM5_1KeyKindProgH S b).handle
    (.cons s (.cons q .nil)) hEnv (m5IntH_noDh_handle_loc S b) v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

/-! ## §5. Exported `auHmM5HonestReachG` and `auHmM5HonestReach` -/

private theorem m5IntInit_honest (S : Setup) (b : QueryBudget) {n : ℕ} :
    ∀ v ∈ gsupp pqPrfHmacIface hmHonAns
      (wireEval (prfHmacM5_1KeyKindProgH S b).init (.cons () .nil)),
      IntM5HonestSt n v.2 := by
  intro v hv'
  have hSat : SatHV (n / 18) ((n - 14000) / 9) intShadowStHTy hbIntM5St v.2 :=
    leHV_sound intShadowStHTy (hb_m5IntInit_ok S b)
      (sndHV_sound (evalHonC_sound (prfHmacM5_1KeyKindProgH S b).init [.top] (.cons () .nil)
        (satHEnv_cons trivial satHEnv_nil) v hv'))
  have hAvl : RoBothExInv v.2.1.1.2 := by
    refine gsupp_shadowInitC
      (P := fun _ (st : intShadowStTy.denote) _ => RoBothExInv st.1.2)
      hmHonAns (fun p hp => ?_) v hv'
    dsimp only [prfHmacM5InitC] at hp
    obtain ⟨init0, _, hret⟩ := mem_gsupp_bind hp
    have hp_eq := mem_gsupp_pure hret
    dsimp only [Expr.eval] at hp_eq
    rw [hp_eq]
    exact roBothExInv_empty _
  exact ⟨hSat, hAvl⟩

private theorem m5IntHandle_honest (S : Setup) (b : QueryBudget) {n : ℕ} (hn : authWireMin ≤ n)
    (s : intShadowStHTy.denote) (t : AuthQuery S)
    (v : (authCodec S).R.denote × intShadowStHTy.denote)
    (hqn : ((authGame S).encQ t).length ≤ n)
    (hHon : IntM5HonestSt n s)
    (hv' : v ∈ gsupp pqPrfHmacIface hmHonAns
      (wireEval (prfHmacM5_1KeyKindProgH S b).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ IntM5HonestSt n v.2 := by
  have hNoDh := m5IntHandle_noDhSecrets_hon S b s ((authCodec S).qenc t) v hv'
  let F := AuthKindFuels.ofBudget S b; let qt := (authCodec S).qenc t
  suffices hOut : SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ IntM5HonestSt n v.2 from
    ⟨encode_authRdec_le_n hn hNoDh hOut.1, hOut.2⟩
  exact gsuppW_dispatchAuthQ hmHonAnsAi s qt _ _ _ _ _ _ _ _ _ _ _ _
    (fun u _ _ hy => m5IntBaseArm_honest S _ (hbM5Base_leg0_ok F.K_on) u s qt hHon hy)
    (fun u _ _ hy => m5IntBaseArm_honest S _ (hbM5Base_leg1_ok F.K_on) u s qt hHon hy)
    (fun x _ _ hy => m5IntBaseArm_honest S _ (hbM5Base_leg2_ok F.K_on) x s qt hHon hy)
    (fun x _ _ hy => m5IntBaseArm_honest S _ (hbM5Base_leg3_ok F.K_on) x s qt hHon hy)
    (fun x hx _ hy => m5IntSendArm_honest S F true x s qt hHon
      (fun hm => by obtain ⟨_, _, _, _, _, ht, rfl⟩ := sendOPK_qenc_inv hx; exact (send_query_m0_m1_le hqn).1 _ _ _ _ _ ht hm) hy)
    (fun x hx _ hy => m5IntSendArm_honest S F false x s qt hHon
      (fun hm => by obtain ⟨_, _, _, _, _, ht, rfl⟩ := sendNoOPK_qenc_inv hx; exact (send_query_m0_m1_le hqn).2 _ _ _ _ _ ht hm) hy)
    (fun x hx _ hy => m5IntRecvArm_honest S F true x s qt hHon
      (fun hk => by obtain ⟨_, _, _, _, ht, rfl⟩ := recvOPK_qenc_inv hx; exact (recv_query_aeadCt_le hqn).1 _ _ _ _ ht hk) hy)
    (fun x hx _ hy => m5IntRecvArm_honest S F false x s qt hHon
      (fun hk => by obtain ⟨_, _, _, _, ht, rfl⟩ := recvNoOPK_qenc_inv hx; exact (recv_query_aeadCt_le hqn).2 _ _ _ _ ht hk) hy)
    (fun x _ _ hy => m5IntRoArm_honest S F x s qt hHon hy)
    (fun x _ _ hy => m5IntRoRootArm_honest S F x s qt hHon hy)
    (fun x _ _ hy => m5IntNoneArm_honest S x s qt hHon hy)
    (fun x _ _ hy => m5IntBaseArm_honest S _ hbM5Base_leg11_ok x s qt hHon hy)
    v ⟨hv'⟩

set_option linter.style.haveILetI false in
/-- `AuIntSide`-parametric honest-run state & response-length certificate on `canonAuIntM5R`. -/
noncomputable def auHmM5HonestReachG (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ n)
    (D : AuHmM5DynReachG S b Q_bare Q_short q_cap hSide) :
    AuHmM5HonestReachG S b hSide D where
  HonestSt s := ∀ s0 : intShadowStHTy.denote, HEq s s0 → IntM5HonestSt n s0
  honInit := by
    intro hw0 v hv s0 hs0
    obtain ⟨oa', hoa, hv0⟩ := freeze_supportWhere hv
    have hv1 := supportWhere_subset_gsupp
      (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) hmHonAns _
      (wireSec_honest_imp_hm hw0) oa' hv0
    obtain ⟨s1, hs1, hv'⟩ := gsupp_init_barrier_hm hw0 rfl
      (canonAuIntM5R S b w hw0) (prfHmacM5_1KeyKindProgH S b) HEq.rfl (.cons () .nil) hoa hv1
      HEq.rfl (gsupp_canonPrfHmacC_hmHonAns (prfHmacM5_1KeyKindProgH S b).init
        (intM5H_inRange S b).init (.cons () .nil))
    have heq : s1 = s0 := eq_of_heq (hs1.symm.trans hs0)
    exact heq ▸ m5IntInit_honest S b (v.1, s1) hv'
  honStep := by
    intro hw0 c0 c1 s t _ _ _ _ _ hlen _ hHon v hv
    obtain ⟨oa', hoa, hv0⟩ := freeze_supportWhere hv
    have hv1 := supportWhere_subset_gsupp
      (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) hmHonAns _
      (wireSec_honest_imp_hm hw0) oa' hv0
    obtain ⟨s0, s1, hs0, hs1, hv'⟩ := gsupp_handle_barrier_hm hw0 rfl
      (canonAuIntM5R S b w hw0) (prfHmacM5_1KeyKindProgH S b) HEq.rfl s ((authCodec S).qenc t) hoa hv1
      HEq.rfl (fun s0 => gsupp_canonPrfHmacC_hmHonAns (prfHmacM5_1KeyKindProgH S b).handle
        (intM5H_inRange S b).handle (.cons s0 (.cons ((authCodec S).qenc t) .nil)))
    have hRes := m5IntHandle_honest S b hSide.2.1 s0 t (v.1, s1) (hlen.trans hq_cap) (hHon s0 hs0) hv'
    exact ⟨hRes.1, fun s2 hs2 => eq_of_heq (hs1.symm.trans hs2) ▸ hRes.2⟩

/-- Headline `UnboundedAuthSide` specialization of `auHmM5HonestReachG`. -/
noncomputable def auHmM5HonestReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmM5DynReach S b hs) :
    AuHmM5HonestReach S b hs D :=
  auHmM5HonestReachG S b (AuIntSide.of_unboundedAuthSide hs) le_rfl D

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntHonest
