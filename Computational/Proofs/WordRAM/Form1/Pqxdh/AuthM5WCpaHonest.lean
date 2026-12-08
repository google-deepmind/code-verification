/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WHonestBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Audit-M5 `Auth.cpa` Honest-Run State, Pause, & Choose-Plaintext Certificates (`AuthM5WCpaHonest`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Defines the 2-stage honest-run state/pause predicates (`CpaM5HonestSt`, `CpaM5HonestPause`) on
`canonAuCpaM5R2 S b w hw0`, proves honest preservation across all 5 active phases (`init`, `chDone`,
`handlePre`, `resume`, `handlePost`), and exports `auCpaM5_hChooseLen` closing the stage-1 plaintext
length obligation of `AuthM5WBase.authM5_cpa_adv_eq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaHonest

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes Primitives QueryBudget Setup
  authMaxWireLen authSpec kyberCtLen primBaseImpl primSpec)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT idealShadowTy recvQTy sendQTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim embedTy tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5StateTy liftM5Comp1 m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB
  m5RegisterB roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA
  prepareAuthM5RecvHC prepareAuthM5SendHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  aeadCpaM5_1KeyKindProg cpaM5BaseArmC cpaM5KindChDoneC cpaM5KindInitC cpaM5RoArmC
  cpaM5RoRootArmC m5CpaChDoneLegC m5CpaChOutAtomTy m5CpaInitLegC m5CpaMetaTy
  m5CpaPayloadAtomTy m5CpaResLegTy m5CpaShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindHandlePostHC cpaM5KindHandlePreHC
  cpaM5KindInitHC cpaM5KindResumeHC cpaM5RecvArmHC cpaM5SendPostArmHC cpaM5SendPreArmHC
  cpaM5WrapInlH m5CpaPreAtomHTy m5CpaPreLegHTy m5CpaRecvClosedHC m5CpaRecvHC m5CpaResLegHTy
  m5CpaResumeLegHC m5CpaSendPostClosedHC m5CpaSendPostHC m5CpaSendPreClosedHC m5CpaSendPreHC
  m5CpaShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine (
  AllGameQueriesM5 aeadCpaM5_1KeyKindProg_choose_msgs_pred)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats (cpaM5H_inRange)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh
  avoidsDhSecrets_of_not_contains compNoDhB compNoDhB_sound containsDhSecretsB exprNoDhB
  isDhSecretsTy isPB32ListTy)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (gsupp_shadowInitC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (canonAuCpaM5R2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps (compNoDhB_dispatchAuthQ
  compNoDhB_liftM5Comp1_tlAuthPrim compNoDhB_shadowArmC compNoDhB_shadowBindC legacyCompNoDhB
  m5CapBaseWrap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WHonestBase (HVal InGsuppAP InGsuppW KVal
  LegLeOk RoBothExInv SatHEnv SatHV SatKEnv SatKV encode_authRdec_le_n env_get_succ_loc
  env_get_zero_loc evalHonPrimC evalHonPrimC_sound evalKC evalKC_soundW evalLegC evalLegC_sound
  freeze_supportWhere gsuppW_dispatchAuthQ gsuppW_shadowArmC gsuppW_shadowBindC
  gsupp_comp_barrier_prim hbDrKey32 hbM5Base_leg0_ok hbM5Base_leg11_ok hbM5Base_leg1_ok
  hbM5Base_leg2_ok hbM5Base_leg3_ok hbM5St hbM5St_withRo hbM5St_withRoot hbPair32 hbRecvQ
  hbRespTarget hbSendQ hbShadow kvBadRecvQ leHV leHV_sound m5HonBaseWrap mem_gsuppAP_bind
  mem_gsuppAP_caseOpt mem_gsuppAP_ite mem_gsuppAP_letV mem_gsuppAP_ret mem_gsuppW_bind
  mem_gsuppW_liftM5Comp1 mem_gsuppW_ret mkPair mkPair_eq mkTup p1568 p32 p8192
  prepareAuthM5SendHC_none_of_len_ne primHonAns primHonAnsAi recvNoOPK_qenc_inv recvOPK_qenc_inv
  recv_query_aeadCt_le roBothExInv_empty roM5ShadowArmC_false_exInv roRootM5ShadowArmC_false_exInv
  ro_32_of_hbM5St root_32_of_hbM5St satHEnv_cons satHEnv_nil satHV_respDrKey satHV_respNone
  satHV_respRootKdf satHV_top sendNoOPK_qenc_inv sendOPK_qenc_inv send_query_m0_m1_le sndHV
  sndHV_sound syncM5ShadowRespC_exInv wireSec_honest_imp_prim mk_hbRecvQ_sat mk_hbSendQ_sat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach (respNoneVal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaV2 (auCpaJ auCpaWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CpaIn₂Honest PrimAnsHonest
  authNIO cpaChOK)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth
  noDhSecretsAuth_of_avoidsDh)

/-! ## §1. State & Pause Shapes and `rfl`/`kernel_rfl` Arm Certificates -/

private def hbM5CpaSt : HVal :=
  mkPair (mkPair (mkPair hbM5St .top) .top) hbShadow

private def hbPreparedM5Send : HVal :=
  mkTup [.top, mkTup [p32, p32, p32, p32, .top], .top, .top, .top, mkPair (.bnd .pt 0) (.bnd .pt 0),
    mkTup [.top, p32, .top, p1568, .top, p32, .top], hbDrKey32, mkPair p32 p32,
    .bnd .pt 0, mkPair (mkPair .top hbDrKey32) (mkPair .top hbPair32)]

private def hbCpaPay : HVal :=
  mkTup [hbPreparedM5Send, p32, p32, .top, p8192, .top]

private def hbCpaCh : HVal :=
  mkTup [.top, .bnd .pt 0, .bnd .pt 0]

/-- Honest-run state invariant for `aeadCpaM5_1KeyKindProgH` at wire cap `n`. -/
def CpaM5HonestSt (n : ℕ) (s : m5CpaShadowStHTy.denote) : Prop :=
  SatHV (n / 18) ((n - 14000) / 9) m5CpaShadowStHTy hbM5CpaSt s ∧ RoBothExInv s.1.1.2

/-- Honest-run paused-state invariant for `aeadCpaM5_1KeyKindProgH` at wire cap `n`. -/
def CpaM5HonestPause (n : ℕ) (ch : Bytes × Bytes × Bytes)
    (pv : m5CpaPayloadAtomTy.denote) (s : m5CpaShadowStHTy.denote) : Prop :=
  CpaM5HonestSt n s ∧
  SatHV (n / 18) ((n - 14000) / 9) m5CpaPayloadAtomTy hbCpaPay pv ∧
  SatHV (n / 18) ((n - 14000) / 9) m5CpaChOutAtomTy hbCpaCh ch

private theorem hb_m5CpaInit_ok (S : Setup) (b : QueryBudget) :
    leHV (sndHV (evalHonPrimC (aeadCpaM5_1KeyKindProgH S b).init [.top])) hbM5CpaSt = true := rfl

private theorem hb_m5CpaSendPre_true_ok (S : Setup) (K_on K_ro : ℕ) :
    LegLeOk (m5CpaSendPreClosedHC S K_on K_ro true)
      [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow]
      (mkPair (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow)
        (mkPair hbCpaCh hbCpaPay)) :=
  ⟨by as_aux_lemma => kernel_rfl⟩

private theorem hb_m5CpaSendPre_false_ok (S : Setup) (K_on K_ro : ℕ) :
    LegLeOk (m5CpaSendPreClosedHC S K_on K_ro false)
      [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow]
      (mkPair (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow)
        (mkPair hbCpaCh hbCpaPay)) :=
  ⟨by as_aux_lemma => kernel_rfl⟩

private theorem hb_m5CpaSendPost_true_ok (S : Setup) (K_on K_ro : ℕ) :
    LegLeOk (m5CpaSendPostClosedHC S K_on K_ro true)
      [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow]
      (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow) := ⟨rfl⟩

private theorem hb_m5CpaSendPost_false_ok (S : Setup) (K_on K_ro : ℕ) :
    LegLeOk (m5CpaSendPostClosedHC S K_on K_ro false)
      [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow]
      (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow) := ⟨rfl⟩

private theorem hb_m5CpaRecv_true_ok (S : Setup) (K_on K_ro : ℕ) :
    LegLeOk (m5CpaRecvClosedHC S K_on K_ro true)
      [mkPair (mkPair hbM5St hbRecvQ) hbShadow]
      (mkPair hbRespTarget hbM5St) := ⟨rfl⟩

private theorem hb_m5CpaRecv_false_ok (S : Setup) (K_on K_ro : ℕ) :
    LegLeOk (m5CpaRecvClosedHC S K_on K_ro false)
      [mkPair (mkPair hbM5St hbRecvQ) hbShadow]
      (mkPair hbRespTarget hbM5St) := ⟨rfl⟩

private theorem hb_m5CpaResume_ok :
    LegLeOk m5CpaResumeLegHC
      [mkPair (mkPair (mkPair hbM5St .top) (mkPair hbCpaPay (.bnd .pt 32))) hbShadow]
      (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow) :=
  ⟨by as_aux_lemma => kernel_rfl⟩

/-! ## §2. Early-Reject Certificates for SendPre, SendPost, & Recv -/

private abbrev CpaRecvCtx0 : List (Ty pqSig) :=
  [.prod (.prod authM5StateTy recvQTy) idealShadowTy]
private abbrev CpaRecvCtx1 : List (Ty pqSig) := authM5StateTy :: CpaRecvCtx0
private abbrev CpaRecvCtx2 : List (Ty pqSig) := recvQTy :: CpaRecvCtx1
private abbrev CpaRecvCtx3 : List (Ty pqSig) := idealShadowTy :: CpaRecvCtx2

private theorem kv_m5CpaRecvPrep_true (S : Setup) (K_on : ℕ) :
    evalKC (prepareAuthM5RecvHC (Γ₁ := CpaRecvCtx1) (Γ₂ := CpaRecvCtx2) (Γ₃ := CpaRecvCtx3)
      (Δ := CpaRecvCtx3) false S K_on true .zero .zero .zero)
      [.any, kvBadRecvQ, .any, .any] = .optNone := rfl

private theorem kv_m5CpaRecvPrep_false (S : Setup) (K_on : ℕ) :
    evalKC (prepareAuthM5RecvHC (Γ₁ := CpaRecvCtx1) (Γ₂ := CpaRecvCtx2) (Γ₃ := CpaRecvCtx3)
      (Δ := CpaRecvCtx3) false S K_on false .zero .zero .zero)
      [.any, kvBadRecvQ, .any, .any] = .optNone := rfl

private theorem m5CpaSendPreClosedHC_of_len_ne (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5AtomicTy.denote) (metaV : (embedTy m5CpaMetaTy).denote)
    (xv : authSendQAtomicTy.denote) (sh : shA.denote)
    (hne : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {out : (embedTy m5CpaPreLegHTy).denote}
    (hout : InGsuppAP (m5CpaSendPreClosedHC S K_on K_ro opk)
      (.cons (((mst, metaV), xv), sh) .nil) out) :
    ∃ rsh, out = .inl rsh ∧ rsh.1.1.1 = respNoneVal ∧ rsh.1.1.2 = mst ∧ rsh.2 = sh := by
  dsimp only [m5CpaSendPreClosedHC, m5CpaSendPreHC] at hout
  obtain ⟨mst0, hmst, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨meta0, _, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨x0, hx0, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨sh0, hsh, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨bu0, _, hout⟩ := mem_gsuppAP_letV hout
  have hmst' : mst0 = mst := hmst
  have hx0' : x0 = xv := hx0
  have hsh' : sh0 = sh := hsh
  rcases mem_gsuppAP_ite hout with ⟨_, ht⟩ | ⟨_, hf⟩
  · have hret := mem_gsuppAP_ret ht
    exact ⟨_, hret, rfl, hmst', hsh'⟩
  · obtain ⟨p?, hp?, hout⟩ := mem_gsuppAP_bind hf
    have hp_none : p? = none :=
      prepareAuthM5SendHC_none_of_len_ne S K_on K_ro opk _ _ _ _
        (by simpa [Env.get, Computational.Proofs.SignalPqxdh.AtomicLift.embedVar, Ext.wk, hx0'] using hne) hp?
    rcases mem_gsuppAP_caseOpt hout with ⟨_, hn⟩ | ⟨_, hs, _⟩
    · have hret := mem_gsuppAP_ret hn
      exact ⟨_, hret, rfl, hmst', hsh'⟩
    · have : p? = some _ := hs
      rw [hp_none] at this; exact nomatch this

private theorem m5CpaSendPostClosedHC_of_len_ne (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5AtomicTy.denote) (metaV : (embedTy m5CpaMetaTy).denote)
    (xv : authSendQAtomicTy.denote) (sh : shA.denote)
    (hne : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {out : (embedTy m5CpaResLegHTy).denote}
    (hout : InGsuppAP (m5CpaSendPostClosedHC S K_on K_ro opk)
      (.cons (((mst, metaV), xv), sh) .nil) out) :
    out.1.1.1 = respNoneVal ∧ out.1.1.2 = mst ∧ out.2 = sh := by
  dsimp only [m5CpaSendPostClosedHC, m5CpaSendPostHC] at hout
  obtain ⟨mst0, hmst, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨meta0, _, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨x0, hx0, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨sh0, hsh, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨bu0, _, hout⟩ := mem_gsuppAP_letV hout
  have hmst' : mst0 = mst := hmst
  have hx0' : x0 = xv := hx0
  have hsh' : sh0 = sh := hsh
  rcases mem_gsuppAP_ite hout with ⟨_, ht⟩ | ⟨_, hf⟩
  · have hret := mem_gsuppAP_ret ht
    exact ⟨by rw [hret]; rfl, by rw [hret]; exact hmst', by rw [hret]; exact hsh'⟩
  · obtain ⟨p?, hp?, hout⟩ := mem_gsuppAP_bind hf
    have hp_none : p? = none :=
      prepareAuthM5SendHC_none_of_len_ne S K_on K_ro opk _ _ _ _
        (by simpa [Env.get, Computational.Proofs.SignalPqxdh.AtomicLift.embedVar, Ext.wk, hx0'] using hne) hp?
    rcases mem_gsuppAP_caseOpt hout with ⟨_, hn⟩ | ⟨_, hs, _⟩
    · have hret := mem_gsuppAP_ret hn
      exact ⟨by rw [hret]; rfl, by rw [hret]; exact hmst', by rw [hret]; exact hsh'⟩
    · have : p? = some _ := hs
      rw [hp_none] at this; exact nomatch this

private theorem m5CpaRecvClosedHC_of_kemCt_ne (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5AtomicTy.denote) (xv : authRecvQAtomicTy.denote) (sh : shA.denote)
    (hne : xv.2.2.2.1.2.2.2.2.2.length ≠ kyberCtLen)
    {out : (embedTy RSM5).denote}
    (hout : InGsuppAP (m5CpaRecvClosedHC S K_on K_ro opk) (.cons ((mst, xv), sh) .nil) out) :
    out.1 = respNoneVal ∧ out.2 = mst := by
  dsimp only [m5CpaRecvClosedHC, m5CpaRecvHC] at hout
  obtain ⟨mst0, hmst, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨x0, hx0, hout⟩ := mem_gsuppAP_letV hout
  obtain ⟨sh0, _, hout⟩ := mem_gsuppAP_letV hout
  have hmst' : mst0 = mst := hmst
  have hx0' : x0 = xv := hx0
  obtain ⟨p?, hp?, hout⟩ := mem_gsuppAP_bind hout
  have hxKV : SatKV kvBadRecvQ recvQTy x0 := by
    rw [hx0']; exact ⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial, trivial, hne⟩, trivial⟩
  have hEnv : SatKEnv (Γ := CpaRecvCtx3) [.any, kvBadRecvQ, .any, .any]
      (.cons sh0 (.cons x0 (.cons mst0 (.cons ((mst, xv), sh) .nil)))) :=
    ⟨trivial, hxKV, trivial, trivial, trivial⟩
  have hSat := evalKC_soundW _ _ _ hEnv p? hp?
  have hp_none : p? = none := by
    cases opk
    · rw [kv_m5CpaRecvPrep_false] at hSat; exact hSat
    · rw [kv_m5CpaRecvPrep_true] at hSat; exact hSat
  rcases mem_gsuppAP_caseOpt hout with ⟨_, hn⟩ | ⟨_, hs, _⟩
  · have hret := mem_gsuppAP_ret hn
    exact ⟨by rw [hret]; rfl, by rw [hret]; exact hmst'⟩
  · have : p? = some _ := hs
    rw [hp_none] at this; exact nomatch this

/-! ## §3. `NoDhSecretsAuth` under `primHonAns` -/

private theorem compNoDhB_cpaM5WrapInlH_loc {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy)}
    (hm : compNoDhB m = true) :
    compNoDhB (cpaM5WrapInlH m) = true := by
  simp [cpaM5WrapInlH, compNoDhB, exprNoDhB, Expr.v0, hm]

private theorem isDhSecretsTy_prod_of_left_not_pb32_loc {a b : Ty pqAtomicSig}
    (ha : isPB32ListTy a = false) :
    isDhSecretsTy (.prod a b) = false := by
  cases b with
  | prod b1 b2 =>
    cases b2 with
    | prod c1 c2 => simp [isDhSecretsTy, ha]
    | _ => rfl
  | _ => rfl

private theorem isPB32ListTy_embed_authM5_loc :
    isPB32ListTy (embedTy authM5StateTy) = false := rfl

private theorem compNoDhB_cpaM5Arm_base_loc {S : Setup} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (hstep : legacyCompNoDhB (m5CapBaseWrap step) = true) :
    compNoDhB (shadowArmC (sh := shA) (Γ := [(authCodec S).Q]) (cpaM5BaseArmC step)) = true := by
  refine compNoDhB_shadowArmC _ rfl rfl ?_
  dsimp only [cpaM5BaseArmC, compNoDhB]
  exact (Bool.and_eq_true _ _).mpr
    ⟨compNoDhB_liftM5Comp1_tlAuthPrim _ _
      (by simp [exprNoDhB, isDhSecretsTy_prod_of_left_not_pb32_loc isPB32ListTy_embed_authM5_loc,
        Expr.v0, Expr.v1]) hstep,
      by as_aux_lemma => kernel_rfl⟩

private theorem compNoDhB_cpaM5RecvArmHC_loc (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compNoDhB (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
  dsimp only [compNoDhB]
  exact (Bool.and_eq_true _ _).mpr
    ⟨compNoDhB_liftM5Comp1_tlAuthPrim _ _
      (by simp [exprNoDhB, isDhSecretsTy, isPB32ListTy, embedTy, Expr.v0, Expr.v1, Expr.v2])
      (by cases opk <;> (as_aux_lemma => kernel_rfl)),
      by simp [exprNoDhB, isDhSecretsTy, Expr.v0, Expr.v3]⟩

private theorem compNoDhB_cpaM5SendPreArmHC_loc (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compNoDhB (cpaM5SendPreArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  dsimp only [cpaM5SendPreArmHC, compNoDhB]
  exact (Bool.and_eq_true _ _).mpr
    ⟨compNoDhB_liftM5Comp1_tlAuthPrim _ _
      (by simp [exprNoDhB, isDhSecretsTy, isPB32ListTy, embedTy, Expr.v0, Expr.v1])
      (by cases opk <;> (as_aux_lemma => kernel_rfl)),
     by as_aux_lemma => kernel_rfl⟩

private theorem compNoDhB_cpaM5SendPostArmHC_loc (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compNoDhB (cpaM5SendPostArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
  exact compNoDhB_liftM5Comp1_tlAuthPrim _ _
    (by simp [exprNoDhB, isDhSecretsTy, isPB32ListTy, embedTy, Expr.v0, Expr.v1, Expr.v2])
    (by cases opk <;> (as_aux_lemma => kernel_rfl))

private theorem authPrim_cod_noDh_loc (g : pqAuthPrimIface.Tag) :
    containsDhSecretsB (pqAuthPrimIface.cod g) = false := by
  rcases g with t | t <;> cases t <;> rfl

private theorem containsDhSecretsB_cpaSt_loc : containsDhSecretsB m5CpaShadowStHTy = false := by
  as_aux_lemma => kernel_rfl

private theorem containsDhSecretsB_cpaPay_loc : containsDhSecretsB m5CpaPayloadAtomTy = false := by
  as_aux_lemma => kernel_rfl

private theorem containsDhSecretsB_authQ_loc (S : Setup) :
    containsDhSecretsB (authCodec S).Q = false := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaH_noDh_handlePre_loc (S : Setup) (b : QueryBudget) :
    compNoDhB (aeadCpaM5_1KeyKindProgH S b).handlePre = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
  refine compNoDhB_dispatchAuthQ rfl
    (compNoDhB_cpaM5WrapInlH_loc (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5WrapInlH_loc (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5WrapInlH_loc (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5WrapInlH_loc (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5SendPreArmHC_loc S _ true)
    (compNoDhB_cpaM5SendPreArmHC_loc S _ false)
    (compNoDhB_cpaM5WrapInlH_loc (compNoDhB_cpaM5RecvArmHC_loc S _ true))
    (compNoDhB_cpaM5WrapInlH_loc (compNoDhB_cpaM5RecvArmHC_loc S _ false))
    (compNoDhB_cpaM5WrapInlH_loc (compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5WrapInlH_loc (compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl)))
    rfl
    (compNoDhB_cpaM5WrapInlH_loc (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl)))

private theorem m5CpaH_noDh_resume_loc (S : Setup) :
    compNoDhB (cpaM5KindResumeHC S) = true := by
  dsimp only [cpaM5KindResumeHC, compNoDhB]
  exact (Bool.and_eq_true _ _).mpr
    ⟨compNoDhB_liftM5Comp1_tlAuthPrim _ _
      (by simp [exprNoDhB, isDhSecretsTy, isPB32ListTy, embedTy, Expr.v0, Expr.v1, Expr.v2])
      (by as_aux_lemma => kernel_rfl),
     by as_aux_lemma => kernel_rfl⟩

private theorem cpaM5KindResumeHC_def (S : Setup) :
    cpaM5KindResumeHC S =
      .bind (liftM5Comp1 tlAuthPrim m5CpaResumeLegHC
          (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0)))
        (.ret (.pair (.fst (.fst (.fst .v0)))
          (.pair (.pair (.pair (.snd (.fst (.fst .v0))) (.snd (.fst (.fst .v1)))) (.snd (.fst .v0)))
            (.snd .v0)))) := rfl

attribute [local irreducible] cpaM5KindResumeHC m5CpaResumeLegHC

private theorem m5CpaH_noDh_handlePost_loc (S : Setup) (b : QueryBudget) :
    compNoDhB (aeadCpaM5_1KeyKindProgH S b).handlePost = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
  refine compNoDhB_dispatchAuthQ rfl
    (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl))
    (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl))
    (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl))
    (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl))
    (compNoDhB_cpaM5SendPostArmHC_loc S _ true)
    (compNoDhB_cpaM5SendPostArmHC_loc S _ false)
    (compNoDhB_cpaM5RecvArmHC_loc S _ true)
    (compNoDhB_cpaM5RecvArmHC_loc S _ false)
    (compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl))
    (compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl))
    rfl
    (compNoDhB_cpaM5Arm_base_loc _ (by as_aux_lemma => kernel_rfl))

private theorem m5CpaHandlePre_noDhSecrets_hon (S : Setup) (b : QueryBudget)
    (s : m5CpaShadowStHTy.denote) (q : (authCodec S).Q.denote)
    (r : (authCodec S).R.denote) (s' : m5CpaShadowStHTy.denote)
    (hv : (.inl (r, s') : m5CpaPreAtomHTy.denote) ∈ gsupp pqAuthPrimIface primHonAns
      (wireEval (aeadCpaM5_1KeyKindProgH S b).handlePre (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth r := by
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDhSecretsB_cpaSt_loc s,
     avoidsDhSecrets_of_not_contains _ (containsDhSecretsB_authQ_loc S) q, trivial⟩
  have hAv := compNoDhB_sound (I := pqAuthPrimIface)
    (fun s0 => by cases s0 with | bool => rfl | index _ => rfl | base bs => cases bs <;> rfl)
    authPrim_cod_noDh_loc primHonAns (aeadCpaM5_1KeyKindProgH S b).handlePre
    (.cons s (.cons q .nil)) hEnv (m5CpaH_noDh_handlePre_loc S b) (.inl (r, s')) hv
  exact noDhSecretsAuth_of_avoidsDh r hAv.2.1

private theorem m5CpaResume_noDhSecrets_hon (S : Setup)
    (s : m5CpaShadowStHTy.denote) (pv : m5CpaPayloadAtomTy.denote)
    (y : (Ty.opt (PB authMaxWireLen)).denote)
    (v : (authCodec S).R.denote × m5CpaShadowStHTy.denote)
    (hv : v ∈ gsupp pqAuthPrimIface primHonAns
      (wireEval (cpaM5KindResumeHC S) (.cons s (.cons pv (.cons y .nil))))) :
    NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh
      (Γ := [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)])
      (.cons s (.cons pv (.cons y .nil))) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDhSecretsB_cpaSt_loc s,
     avoidsDhSecrets_of_not_contains _ containsDhSecretsB_cpaPay_loc pv,
     avoidsDhSecrets_of_not_contains _ rfl y, trivial⟩
  have hAv := compNoDhB_sound (I := pqAuthPrimIface)
    (fun s0 => by cases s0 with | bool => rfl | index _ => rfl | base bs => cases bs <;> rfl)
    authPrim_cod_noDh_loc primHonAns (cpaM5KindResumeHC S)
    (.cons s (.cons pv (.cons y .nil)))
    hEnv (m5CpaH_noDh_resume_loc S) v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

private theorem m5CpaHandlePost_noDhSecrets_hon (S : Setup) (b : QueryBudget)
    (s : m5CpaShadowStHTy.denote) (q : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × m5CpaShadowStHTy.denote)
    (hv : v ∈ gsupp pqAuthPrimIface primHonAns
      (wireEval (aeadCpaM5_1KeyKindProgH S b).handlePost (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDhSecretsB_cpaSt_loc s,
     avoidsDhSecrets_of_not_contains _ (containsDhSecretsB_authQ_loc S) q, trivial⟩
  have hAv := compNoDhB_sound (I := pqAuthPrimIface)
    (fun s0 => by cases s0 with | bool => rfl | index _ => rfl | base bs => cases bs <;> rfl)
    authPrim_cod_noDh_loc primHonAns (aeadCpaM5_1KeyKindProgH S b).handlePost
    (.cons s (.cons q .nil)) hEnv (m5CpaH_noDh_handlePost_loc S b) v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

/-! ## §4. Per-Arm Honest Preservation -/

private theorem gsuppW_cpaM5WrapInlH {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy))
    (ρ : Env (a :: m5CpaShadowStHTy :: Γ)) (v : m5CpaPreAtomHTy.denote)
    (hv : InGsuppW primHonAnsAi (cpaM5WrapInlH m) ρ v) :
    ∃ r s', v = .inl (r, s') ∧ InGsuppW primHonAnsAi m ρ (r, s') := by
  dsimp only [cpaM5WrapInlH] at hv
  obtain ⟨rs, hrs, hret⟩ := mem_gsuppW_bind hv
  have h := mem_gsuppW_ret hret
  dsimp only [Expr.eval, Expr.v0] at h
  rw [env_get_zero_loc] at h
  exact ⟨rs.1, rs.2, h, hrs⟩

private theorem m5CpaBaseArm_honest (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (hOk : LegLeOk (m5HonBaseWrap step) [mkPair hbM5St .top] (mkPair hbRespTarget hbM5St))
    {n : ℕ} (xv : (embedTy arg).denote) (s : m5CpaShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : CpaM5HonestSt n s)
    {v : (Ty.prod (authCodec S).R m5CpaShadowStHTy).denote}
    (hv : InGsuppW primHonAnsAi (shadowArmC (sh := shA) (cpaM5BaseArmC step))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ CpaM5HonestSt n v.2 := by
  refine gsuppW_shadowArmC primHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      CpaM5HonestSt n (st, sh))
    (cpaM5BaseArmC step) xv s qt (fun out hout => ?_) v hv
  dsimp only [cpaM5BaseArmC] at hout
  obtain ⟨rsm, hrsm, hret⟩ := mem_gsuppW_bind hout
  have hout_eq := mem_gsuppW_ret hret
  have hrsmAP : InGsuppAP (m5HonBaseWrap step)
      (Env.cons (t := embedTy (.prod authM5StateTy arg)) (s.1.1.1, xv) .nil) rsm :=
    ⟨(mem_gsuppW_liftM5Comp1 primHonAnsAi tlAuthPrim (m5HonBaseWrap step) _ _ rfl hrsm).mem⟩
  have hEnv : SatHEnv (n / 18) ((n - 14000) / 9) [mkPair hbM5St .top]
      (Env.cons (t := embedTy (.prod authM5StateTy arg)) (s.1.1.1, xv) .nil) :=
    satHEnv_cons (by rw [mkPair_eq]; exact ⟨hHon.1.1.1.1, satHV_top _ _ _ _⟩) satHEnv_nil
  have hRsm : SatHV (n / 18) ((n - 14000) / 9) (embedTy RSM5) (mkPair hbRespTarget hbM5St) rsm :=
    leHV_sound (embedTy RSM5) hOk.ok (evalLegC_sound (m5HonBaseWrap step) _ _ hEnv rsm hrsmAP.mem)
  rw [mkPair_eq] at hRsm
  have ho : out = (rsm.1, ((rsm.2, s.1.1.2), s.1.2)) := by
    dsimp only [Expr.eval, Expr.v0, Expr.v2] at hout_eq
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at hout_eq
    exact hout_eq
  rw [ho]
  exact ⟨hRsm.1, ⟨⟨⟨hRsm.2, trivial⟩, trivial⟩, hHon.1.2⟩, hHon.2⟩

private theorem gsuppW_sumCase {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b r : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum a b))
    (cL : Comp pqAtomicOps I (a :: Γ) r) (cR : Comp pqAtomicOps I (b :: Γ) r)
    (ρ : Env Γ) {v : r.denote}
    (hv : InGsuppW A (.caseSum e cL cR) ρ v) :
    Sum.elim (fun x => InGsuppW A cL (.cons x ρ) v) (fun y => InGsuppW A cR (.cons y ρ) v)
      (e.eval ρ) := by
  have h := hv.mem
  dsimp only [wireEval] at h
  cases he : e.eval ρ with
  | inl x => rw [he] at h; exact ⟨h⟩
  | inr y => rw [he] at h; exact ⟨h⟩

private theorem m5CpaSendPreArm_honest (S : Setup) (F : AuthKindFuels) (opk : Bool) {n : ℕ}
    (xv : authSendQAtomicTy.denote) (s : m5CpaShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : CpaM5HonestSt n s)
    (hLen : xv.2.2.2.1.length = xv.2.2.2.2.length → xv.2.2.2.1.length ≤ n / 18)
    {v : m5CpaPreAtomHTy.denote}
    (hv : InGsuppW primHonAnsAi (cpaM5SendPreArmHC S F opk)
      (.cons xv (.cons s (.cons qt .nil))) v) :
    Sum.elim
      (fun rs => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget rs.1 ∧
        CpaM5HonestSt n rs.2)
      (fun p => cpaChOK n p.1 ∧ CpaM5HonestPause n p.1 p.2.1 p.2.2) v := by
  dsimp only [cpaM5SendPreArmHC] at hv
  obtain ⟨out, hout, hcs⟩ := mem_gsuppW_bind hv
  have houtAP : InGsuppAP (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
      (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy))
        (((s.1.1.1, s.1.2), xv), s.2) .nil) out :=
    ⟨(mem_gsuppW_liftM5Comp1 primHonAnsAi tlAuthPrim (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
      _ _ rfl hout).mem⟩
  have hOutSat : SatHV (n / 18) ((n - 14000) / 9) (embedTy m5CpaPreLegHTy)
      (mkPair (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow)
        (mkPair hbCpaCh hbCpaPay)) out := by
    by_cases hmEq : xv.2.2.2.1.length = xv.2.2.2.2.length
    · have hEnv : SatHEnv (n / 18) ((n - 14000) / 9)
          [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow]
          (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy))
            (((s.1.1.1, s.1.2), xv), s.2) .nil) :=
        satHEnv_cons (by
          rw [mkPair_eq, mkPair_eq, mkPair_eq]
          exact ⟨⟨⟨hHon.1.1.1.1, trivial⟩, mk_hbSendQ_sat xv hmEq (hLen hmEq)⟩, hHon.1.2⟩) satHEnv_nil
      have hOk : leHV (evalLegC (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
          [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow])
          (mkPair (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow)
            (mkPair hbCpaCh hbCpaPay)) = true := by
        cases opk
        · exact (hb_m5CpaSendPre_false_ok S F.K_on F.K_ro).ok
        · exact (hb_m5CpaSendPre_true_ok S F.K_on F.K_ro).ok
      generalize m5CpaSendPreClosedHC S F.K_on F.K_ro opk = c at hOk houtAP
      exact leHV_sound _ hOk (evalLegC_sound c _ _ hEnv out houtAP.mem)
    · obtain ⟨rsh, rfl, hr, hm, hsh⟩ :=
        m5CpaSendPreClosedHC_of_len_ne S F.K_on F.K_ro opk s.1.1.1 s.1.2 xv s.2 hmEq houtAP
      rw [mkPair_eq, mkPair_eq, mkPair_eq, mkPair_eq]
      exact ⟨⟨⟨hr ▸ satHV_respNone, hm ▸ hHon.1.1.1.1⟩, trivial⟩, hsh ▸ hHon.1.2⟩
  have hcsW := gsuppW_sumCase .v0 _ _ (.cons out (.cons xv (.cons s (.cons qt .nil)))) hcs
  dsimp only [Expr.eval, Expr.v0] at hcsW
  rw [env_get_zero_loc] at hcsW
  rcases out with rsh | chpay
  · rw [mkPair_eq, mkPair_eq, mkPair_eq, mkPair_eq] at hOutSat
    obtain ⟨syncOut, hsync, hret⟩ := mem_gsuppW_bind hcsW
    have hret_eq := mem_gsuppW_ret hret
    have hv_eq : v = .inl (syncOut.1, ((syncOut.2, rsh.1.2), rsh.2)) := by
      dsimp only [Expr.eval, Expr.v0, Expr.v1] at hret_eq
      rw [env_get_zero_loc, env_get_succ_loc, env_get_zero_loc] at hret_eq
      exact hret_eq
    let ρS : Env [embedTy m5CpaResLegHTy, embedTy m5CpaPreLegHTy, authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q] :=
      .cons rsh (.cons (.inl rsh) (.cons xv (.cons s (.cons qt .nil))))
    obtain ⟨hS1, hS2, hAvl'⟩ := syncM5ShadowRespC_exInv primHonAnsAi F.K_cap
      (.fst (.fst .v0)) (.snd (.fst (.fst .v3))) ρS
      hHon.2 (ro_32_of_hbM5St hOutSat.1.1.2) (root_32_of_hbM5St hOutSat.1.1.2) hsync
    have hS1' : syncOut.1 = rsh.1.1.1 := by
      dsimp only [Expr.eval, Expr.v0] at hS1; rw [env_get_zero_loc] at hS1; exact hS1
    have hS2' : syncOut.2.1 = rsh.1.1.2 := by
      dsimp only [Expr.eval, Expr.v0] at hS2; rw [env_get_zero_loc] at hS2; exact hS2
    rw [hv_eq, hS1']
    exact ⟨hOutSat.1.1.1, ⟨⟨⟨hS2'.symm ▸ hOutSat.1.1.2, trivial⟩, trivial⟩, hOutSat.2⟩, hAvl'⟩
  · rw [mkPair_eq, mkPair_eq] at hOutSat
    have hret_eq := mem_gsuppW_ret hcsW
    have hv_eq : v = .inr (chpay.1, (chpay.2, s)) := by
      dsimp only [Expr.eval, Expr.v0, Expr.v3] at hret_eq
      rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at hret_eq
      exact hret_eq
    rw [hv_eq]
    dsimp only [Sum.elim, cpaChOK]
    have hCh1 : chpay.1.2.1.length ≤ n / 18 + 0 := hOutSat.1.2.1
    have hCh2 : chpay.1.2.2.length ≤ n / 18 + 0 := hOutSat.1.2.2
    exact ⟨⟨by omega, by omega⟩, hHon, hOutSat.2, hOutSat.1⟩

private theorem m5CpaSendPostArm_honest (S : Setup) (F : AuthKindFuels) (opk : Bool) {n : ℕ}
    (xv : authSendQAtomicTy.denote) (s : m5CpaShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : CpaM5HonestSt n s)
    (hLen : xv.2.2.2.1.length = xv.2.2.2.2.length → xv.2.2.2.1.length ≤ n / 18)
    {v : (Ty.prod (authCodec S).R m5CpaShadowStHTy).denote}
    (hv : InGsuppW primHonAnsAi (cpaM5SendPostArmHC S F opk)
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ CpaM5HonestSt n v.2 := by
  refine gsuppW_shadowBindC primHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      CpaM5HonestSt n (st, sh))
    _ _ xv s qt (fun out hout res hres => ?_) v hv
  have houtAP : InGsuppAP (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
      (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy))
        (((s.1.1.1, s.1.2), xv), s.2) .nil) out :=
    ⟨(mem_gsuppW_liftM5Comp1 primHonAnsAi tlAuthPrim (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
      _ _ rfl hout).mem⟩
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
          (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy))
            (((s.1.1.1, s.1.2), xv), s.2) .nil) :=
        satHEnv_cons (by
          rw [mkPair_eq, mkPair_eq, mkPair_eq]
          exact ⟨⟨⟨hHon.1.1.1.1, trivial⟩, mk_hbSendQ_sat xv hmEq (hLen hmEq)⟩, hHon.1.2⟩) satHEnv_nil
      have hOk : leHV (evalLegC (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
          [mkPair (mkPair (mkPair hbM5St .top) hbSendQ) hbShadow])
          (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow) = true := by
        cases opk
        · exact (hb_m5CpaSendPost_false_ok S F.K_on F.K_ro).ok
        · exact (hb_m5CpaSendPost_true_ok S F.K_on F.K_ro).ok
      have hSat : SatHV (n / 18) ((n - 14000) / 9) (embedTy m5CpaResLegHTy)
          (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow) out := by
        generalize m5CpaSendPostClosedHC S F.K_on F.K_ro opk = c at hOk houtAP
        exact leHV_sound _ hOk (evalLegC_sound c _ _ hEnv out houtAP.mem)
      rw [mkPair_eq, mkPair_eq, mkPair_eq] at hSat
      exact ⟨hSat.1.1.1, hSat.1.1.2, hSat.2⟩
    · obtain ⟨hr, hm, hsh⟩ :=
        m5CpaSendPostClosedHC_of_len_ne S F.K_on F.K_ro opk s.1.1.1 s.1.2 xv s.2 hmEq houtAP
      exact ⟨hr ▸ satHV_respNone, hm ▸ hHon.1.1.1.1, hsh ▸ hHon.1.2⟩
  obtain ⟨hS1, hS2, hAvl'⟩ := syncM5ShadowRespC_exInv primHonAnsAi F.K_cap (.fst .v0) (.snd (.fst .v2))
    (.cons out.1 (.cons xv (.cons s.1 (.cons qt .nil))))
    hHon.2 (ro_32_of_hbM5St hOutBounds.2.1) (root_32_of_hbM5St hOutBounds.2.1) hsync
  have hS1' : syncOut.1 = out.1.1.1 := by
    dsimp only [Expr.eval, Expr.v0] at hS1; rw [env_get_zero_loc] at hS1; exact hS1
  have hS2' : syncOut.2.1 = out.1.1.2 := by
    dsimp only [Expr.eval, Expr.v0] at hS2; rw [env_get_zero_loc] at hS2; exact hS2
  rw [hres_eq', hS1']
  exact ⟨hOutBounds.1, ⟨⟨⟨hS2'.symm ▸ hOutBounds.2.1, trivial⟩, trivial⟩, hOutBounds.2.2⟩, hAvl'⟩

private theorem m5CpaRecvArm_honest (S : Setup) (F : AuthKindFuels) (opk : Bool) {n : ℕ}
    (xv : authRecvQAtomicTy.denote) (s : m5CpaShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : CpaM5HonestSt n s)
    (hLen : xv.2.2.2.1.2.2.2.2.2.length = kyberCtLen → xv.2.2.2.2.2.2.length ≤ (n - 14000) / 9)
    {v : (Ty.prod (authCodec S).R m5CpaShadowStHTy).denote}
    (hv : InGsuppW primHonAnsAi (cpaM5RecvArmHC S F opk)
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ CpaM5HonestSt n v.2 := by
  refine gsuppW_shadowBindC primHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      CpaM5HonestSt n (st, sh))
    _ _ xv s qt (fun out hout res hres => ?_) v hv
  obtain ⟨r0, hr0, hret0⟩ := mem_gsuppW_bind hout
  have hout_eq := mem_gsuppW_ret hret0
  have hout_eq' : out = (r0, s.2) := by
    dsimp only [Expr.eval, Expr.v0, Expr.v3] at hout_eq
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at hout_eq
    exact hout_eq
  have hr0AP : InGsuppAP (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
      (Env.cons (t := embedTy (.prod (.prod authM5StateTy recvQTy) idealShadowTy))
        ((s.1.1.1, xv), s.2) .nil) r0 := by
    have h1 := mem_gsuppW_liftM5Comp1 primHonAnsAi tlAuthPrim (m5CpaRecvClosedHC S F.K_on F.K_ro opk) _ _ rfl hr0
    generalize m5CpaRecvClosedHC S F.K_on F.K_ro opk = c at h1 ⊢
    exact ⟨h1.mem⟩
  obtain ⟨syncOut, hsync, hret⟩ := mem_gsuppW_bind hres
  have hres_eq := mem_gsuppW_ret hret
  have hres_eq' : res = (syncOut.1, (syncOut.2, s.1.2)) := by
    dsimp only [Expr.eval, Expr.v0, Expr.v3] at hres_eq
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at hres_eq
    exact hres_eq
  have hR0Bounds : SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r0.1 ∧
      SatHV (n / 18) ((n - 14000) / 9) authM5AtomicTy hbM5St r0.2 := by
    by_cases hkem : xv.2.2.2.1.2.2.2.2.2.length = kyberCtLen
    · have hEnv : SatHEnv (n / 18) ((n - 14000) / 9)
          [mkPair (mkPair hbM5St hbRecvQ) hbShadow]
          (Env.cons (t := embedTy (.prod (.prod authM5StateTy recvQTy) idealShadowTy))
            ((s.1.1.1, xv), s.2) .nil) :=
        satHEnv_cons (by
          rw [mkPair_eq, mkPair_eq]
          exact ⟨⟨hHon.1.1.1.1, mk_hbRecvQ_sat xv (hLen hkem)⟩, hHon.1.2⟩) satHEnv_nil
      have hOk : leHV (evalLegC (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
          [mkPair (mkPair hbM5St hbRecvQ) hbShadow])
          (mkPair hbRespTarget hbM5St) = true := by
        cases opk
        · exact (hb_m5CpaRecv_false_ok S F.K_on F.K_ro).ok
        · exact (hb_m5CpaRecv_true_ok S F.K_on F.K_ro).ok
      have hSat : SatHV (n / 18) ((n - 14000) / 9) (embedTy RSM5)
          (mkPair hbRespTarget hbM5St) r0 := by
        generalize m5CpaRecvClosedHC S F.K_on F.K_ro opk = c at hOk hr0AP
        exact leHV_sound _ hOk (evalLegC_sound c _ _ hEnv r0 hr0AP.mem)
      rw [mkPair_eq] at hSat
      exact ⟨hSat.1, hSat.2⟩
    · obtain ⟨hr, hm⟩ := m5CpaRecvClosedHC_of_kemCt_ne S F.K_on F.K_ro opk s.1.1.1 xv s.2 hkem hr0AP
      exact ⟨hr ▸ satHV_respNone, hm ▸ hHon.1.1.1.1⟩
  rw [hout_eq'] at hsync ⊢
  obtain ⟨hS1, hS2, hAvl'⟩ := syncM5ShadowRespC_exInv primHonAnsAi F.K_cap .v0 (.snd (.fst .v2))
    (.cons r0 (.cons xv (.cons s.1 (.cons qt .nil))))
    hHon.2 (ro_32_of_hbM5St hR0Bounds.2) (root_32_of_hbM5St hR0Bounds.2) hsync
  have hS1' : syncOut.1 = r0.1 := by
    dsimp only [Expr.eval, Expr.v0] at hS1; rw [env_get_zero_loc] at hS1; exact hS1
  have hS2' : syncOut.2.1 = r0.2 := by
    dsimp only [Expr.eval, Expr.v0] at hS2; rw [env_get_zero_loc] at hS2; exact hS2
  rw [hres_eq', hS1']
  exact ⟨hR0Bounds.1, ⟨⟨⟨hS2'.symm ▸ hR0Bounds.2, trivial⟩, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem m5CpaRoArm_honest (S : Setup) (F : AuthKindFuels) {n : ℕ}
    (xv : (PB 192).denote) (s : m5CpaShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : CpaM5HonestSt n s)
    {v : (Ty.prod (authCodec S).R m5CpaShadowStHTy).denote}
    (hv : InGsuppW primHonAnsAi (shadowArmC (sh := shA) (cpaM5RoArmC F.K_cap))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ CpaM5HonestSt n v.2 := by
  refine gsuppW_shadowArmC primHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      CpaM5HonestSt n (st, sh))
    _ xv s qt (fun out hout => ?_) v hv
  dsimp only [cpaM5RoArmC] at hout
  obtain ⟨roOut, hroOut, hret⟩ := mem_gsuppW_bind hout
  have hout_eq : out = (roOut.1, (roOut.2, s.1.2)) := by
    have h := mem_gsuppW_ret hret
    dsimp only [Expr.eval, Expr.v0, Expr.v2] at h
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at h
    exact h
  obtain ⟨dk, roList', roAvl', hSome, hdk, hAvl', hList⟩ :=
    roM5ShadowArmC_false_exInv aiAuthPrim primHonAnsAi F.K_cap (.fst .v1) .v0
      (.cons xv (.cons s.1 (.cons qt .nil))) hHon.2 hroOut
  rw [hout_eq, hSome]
  exact ⟨satHV_respDrKey hdk, ⟨⟨⟨hbM5St_withRo hHon.1.1.1.1 hList, trivial⟩, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem m5CpaRoRootArm_honest (S : Setup) (F : AuthKindFuels) {n : ℕ}
    (xv : (Ty.prod (PB 32) (PB 32)).denote) (s : m5CpaShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : CpaM5HonestSt n s)
    {v : (Ty.prod (authCodec S).R m5CpaShadowStHTy).denote}
    (hv : InGsuppW primHonAnsAi (shadowArmC (sh := shA) (cpaM5RoRootArmC F.K_cap))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ CpaM5HonestSt n v.2 := by
  refine gsuppW_shadowArmC primHonAnsAi
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      CpaM5HonestSt n (st, sh))
    _ xv s qt (fun out hout => ?_) v hv
  dsimp only [cpaM5RoRootArmC] at hout
  obtain ⟨roOut, hroOut, hret⟩ := mem_gsuppW_bind hout
  have hout_eq : out = (roOut.1, (roOut.2, s.1.2)) := by
    have h := mem_gsuppW_ret hret
    dsimp only [Expr.eval, Expr.v0, Expr.v2] at h
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at h
    exact h
  obtain ⟨kp, rootList', rootAvl', hSome, hkp, hAvl', hList⟩ :=
    roRootM5ShadowArmC_false_exInv aiAuthPrim primHonAnsAi F.K_cap (.fst .v1) .v0
      (.cons xv (.cons s.1 (.cons qt .nil))) hHon.2 hroOut
  rw [hout_eq, hSome]
  exact ⟨satHV_respRootKdf hkp, ⟨⟨⟨hbM5St_withRoot hHon.1.1.1.1 hList, trivial⟩, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem m5CpaNoneArm_honest (S : Setup) {n : ℕ}
    (xv : (Ty.unit : Ty pqAtomicSig).denote) (s : m5CpaShadowStHTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : CpaM5HonestSt n s)
    {v : (Ty.prod (authCodec S).R m5CpaShadowStHTy).denote}
    (hv : InGsuppW primHonAnsAi (.ret (.pair aNoneAtomicE .v1))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ CpaM5HonestSt n v.2 := by
  have ho := mem_gsuppW_ret hv
  dsimp only [aNoneAtomicE, Expr.eval, Expr.v1] at ho
  rw [env_get_succ_loc, env_get_zero_loc] at ho
  rw [ho]
  exact ⟨satHV_respNone, hHon⟩

/-! ## §5. Five-Phase Raw & Canonical Honest Preservation -/

private theorem m5CpaInit_honest_raw (S : Setup) (b : QueryBudget) {n : ℕ} :
    ∀ v ∈ gsupp pqAuthPrimIface primHonAns
      (wireEval (aeadCpaM5_1KeyKindProgH S b).init (.cons () .nil)),
      CpaM5HonestSt n v.2 := by
  intro v hv'
  have hSat : SatHV (n / 18) ((n - 14000) / 9) m5CpaShadowStHTy hbM5CpaSt v.2 :=
    leHV_sound m5CpaShadowStHTy (hb_m5CpaInit_ok S b)
      (sndHV_sound (evalHonPrimC_sound (aeadCpaM5_1KeyKindProgH S b).init [.top] (.cons () .nil)
        (satHEnv_cons trivial satHEnv_nil) v hv'))
  have hAvl : RoBothExInv v.2.1.1.2 := by
    refine gsupp_shadowInitC
      (P := fun _ (st : m5CpaShadowStTy.denote) _ => RoBothExInv st.1.2)
      primHonAns (fun p hp => ?_) v hv'
    dsimp only [cpaM5KindInitC] at hp
    obtain ⟨init0, _, hret⟩ := mem_gsupp_bind hp
    have hp_eq := mem_gsupp_pure hret
    dsimp only [Expr.eval] at hp_eq
    rw [hp_eq]
    exact roBothExInv_empty _
  exact ⟨hSat, hAvl⟩

private theorem m5CpaChDone_honest_raw (S : Setup) (b : QueryBudget) {n : ℕ}
    (s : m5CpaShadowStHTy.denote) (c : Bool) (ch : Bytes × Bytes × Bytes)
    (hv' : ch ∈ gsupp pqAuthPrimIface primHonAns
      (wireEval (aeadCpaM5_1KeyKindProgH S b).chDone (.cons s (.cons c .nil)))) :
    cpaChOK n ch := by
  dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC, shadowFstC, cpaM5KindChDoneC] at hv'
  obtain ⟨_, _, h2⟩ := mem_gsupp_bind hv'
  have h1 := mem_gsuppW_liftM5Comp1 primHonAnsAi tlAuthPrim m5CpaChDoneLegC _ _ rfl ⟨h2⟩
  dsimp only [m5CpaChDoneLegC, SignalPqxdh.AtomicLift.mapComp] at h1
  have hret := mem_gsuppW_ret h1
  rw [hret]
  exact ⟨Nat.zero_le n, Nat.zero_le n⟩

private theorem m5CpaHandlePre_honest_raw (S : Setup) (b : QueryBudget) {n : ℕ}
    (hn : authWireMin ≤ n) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (v : m5CpaPreAtomHTy.denote)
    (hqn : ((authGame S).encQ t).length ≤ n) (hHon : CpaM5HonestSt n s)
    (hv' : v ∈ gsupp pqAuthPrimIface primHonAns
      (wireEval (aeadCpaM5_1KeyKindProgH S b).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    Sum.elim
      (fun rs => (BitCodec.encode ((authCodec S).rdec t rs.1)).length ≤ n ∧ CpaM5HonestSt n rs.2)
      (fun p => cpaChOK n p.1 ∧ CpaM5HonestPause n p.1 p.2.1 p.2.2) v := by
  let F := AuthKindFuels.ofBudget S b; let qt := (authCodec S).qenc t
  suffices hOut : Sum.elim
      (fun rs => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget rs.1 ∧
        CpaM5HonestSt n rs.2)
      (fun p => cpaChOK n p.1 ∧ CpaM5HonestPause n p.1 p.2.1 p.2.2) v by
    rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
    · exact ⟨encode_authRdec_le_n hn (m5CpaHandlePre_noDhSecrets_hon S b s qt r s' hv') hOut.1, hOut.2⟩
    · exact hOut
  have hWrap : ∀ {a : Ty pqAtomicSig}
      (m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: [(authCodec S).Q])
        (.prod authRespAtomicTy m5CpaShadowStHTy)) (x : a.denote) (y : m5CpaPreAtomHTy.denote),
      (∀ rs, InGsuppW primHonAnsAi m (.cons x (.cons s (.cons qt .nil))) rs →
        SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget rs.1 ∧ CpaM5HonestSt n rs.2) →
      InGsuppW primHonAnsAi (cpaM5WrapInlH m) (.cons x (.cons s (.cons qt .nil))) y →
      Sum.elim
        (fun rs => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget rs.1 ∧
          CpaM5HonestSt n rs.2)
        (fun p => cpaChOK n p.1 ∧ CpaM5HonestPause n p.1 p.2.1 p.2.2) y := by
    intro a m x y hm hy
    obtain ⟨r, s', rfl, hrs⟩ := gsuppW_cpaM5WrapInlH m _ y hy
    exact hm (r, s') hrs
  exact gsuppW_dispatchAuthQ primHonAnsAi s qt _ _ _ _ _ _ _ _ _ _ _ _
    (fun u _ y hy => hWrap _ u y (fun _ hrs => m5CpaBaseArm_honest S _ (hbM5Base_leg0_ok F.K_on) u s qt hHon hrs) hy)
    (fun u _ y hy => hWrap _ u y (fun _ hrs => m5CpaBaseArm_honest S _ (hbM5Base_leg1_ok F.K_on) u s qt hHon hrs) hy)
    (fun x _ y hy => hWrap _ x y (fun _ hrs => m5CpaBaseArm_honest S _ (hbM5Base_leg2_ok F.K_on) x s qt hHon hrs) hy)
    (fun x _ y hy => hWrap _ x y (fun _ hrs => m5CpaBaseArm_honest S _ (hbM5Base_leg3_ok F.K_on) x s qt hHon hrs) hy)
    (fun x hx _ hy => m5CpaSendPreArm_honest S F true x s qt hHon
      (fun hm => by obtain ⟨_, _, _, _, _, ht, rfl⟩ := sendOPK_qenc_inv hx; exact (send_query_m0_m1_le hqn).1 _ _ _ _ _ ht hm) hy)
    (fun x hx _ hy => m5CpaSendPreArm_honest S F false x s qt hHon
      (fun hm => by obtain ⟨_, _, _, _, _, ht, rfl⟩ := sendNoOPK_qenc_inv hx; exact (send_query_m0_m1_le hqn).2 _ _ _ _ _ ht hm) hy)
    (fun x hx y hy => hWrap _ x y (fun _ hrs => m5CpaRecvArm_honest S F true x s qt hHon
      (fun hk => by obtain ⟨_, _, _, _, ht, rfl⟩ := recvOPK_qenc_inv hx; exact (recv_query_aeadCt_le hqn).1 _ _ _ _ ht hk) hrs) hy)
    (fun x hx y hy => hWrap _ x y (fun _ hrs => m5CpaRecvArm_honest S F false x s qt hHon
      (fun hk => by obtain ⟨_, _, _, _, ht, rfl⟩ := recvNoOPK_qenc_inv hx; exact (recv_query_aeadCt_le hqn).2 _ _ _ _ ht hk) hrs) hy)
    (fun x _ y hy => hWrap _ x y (fun _ hrs => m5CpaRoArm_honest S F x s qt hHon hrs) hy)
    (fun x _ y hy => hWrap _ x y (fun _ hrs => m5CpaRoRootArm_honest S F x s qt hHon hrs) hy)
    (fun x _ y hy => by
      have ho := mem_gsuppW_ret hy
      dsimp only [aNoneAtomicE, Expr.eval, Expr.v1] at ho
      rw [env_get_succ_loc, env_get_zero_loc] at ho
      rw [ho]; exact ⟨satHV_respNone, hHon⟩)
    (fun x _ y hy => hWrap _ x y (fun _ hrs => m5CpaBaseArm_honest S _ hbM5Base_leg11_ok x s qt hHon hrs) hy)
    v ⟨hv'⟩

private theorem m5CpaResume_honest_raw (S : Setup) {n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) (ch : Bytes × Bytes × Bytes)
    (pv : m5CpaPayloadAtomTy.denote) (s : m5CpaShadowStHTy.denote)
    (hPause : CpaM5HonestPause n ch pv s) (x₂ : (Ty.opt (PB authMaxWireLen)).denote)
    (hx₂ : CpaIn₂Honest ch x₂)
    (v : (authCodec S).R.denote × m5CpaShadowStHTy.denote)
    (hv' : v ∈ gsupp pqAuthPrimIface primHonAns
      (wireEval (cpaM5KindResumeHC S) (.cons s (.cons pv (.cons x₂ .nil))))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ CpaM5HonestSt n v.2 := by
  have hNoDh := m5CpaResume_noDhSecrets_hon S s pv x₂ v hv'
  rw [cpaM5KindResumeHC_def] at hv'
  obtain ⟨out, hout, hret⟩ := mem_gsuppW_bind ⟨hv'⟩
  have hv_eq := mem_gsuppW_ret hret
  have hv_eq' : v = (out.1.1.1, (((out.1.1.2, s.1.1.2), out.1.2), out.2)) := by
    dsimp only [Expr.eval, Expr.v0, Expr.v1] at hv_eq
    rw [env_get_zero_loc, env_get_succ_loc, env_get_zero_loc] at hv_eq
    exact hv_eq
  have harg_eq : (Expr.pair (Expr.pair (Expr.pair (Expr.fst (Expr.fst (Expr.fst .v0))) (Expr.snd (Expr.fst .v0)))
      (Expr.pair .v1 .v2)) (Expr.snd .v0) :
      Expr pqAtomicOps [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)]
        (embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy)
          (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.m5CpaPayloadTy
            (.opt (_root_.SignalPqxdh.LegacyCosted.B authMaxWireLen)))) idealShadowTy))).eval
      (.cons s (.cons pv (.cons x₂ .nil))) = (((s.1.1.1, s.1.2), (pv, x₂)), s.2) := by
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2]
    rw [env_get_zero_loc, env_get_succ_loc, env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc]
  have houtAP : InGsuppAP m5CpaResumeLegHC
      (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy)
        (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.m5CpaPayloadTy
          (.opt (_root_.SignalPqxdh.LegacyCosted.B authMaxWireLen)))) idealShadowTy))
        (((s.1.1.1, s.1.2), (pv, x₂)), s.2) .nil) out :=
    ⟨(mem_gsuppW_liftM5Comp1 primHonAnsAi tlAuthPrim m5CpaResumeLegHC _ _ harg_eq hout).mem⟩
  have hx₂Sat : SatHV (n / 18) ((n - 14000) / 9) (.opt (PB authMaxWireLen)) (.bnd .pt 32) x₂ := by
    cases x₂ with
    | none => trivial
    | some ct =>
      have hct := hx₂ ct rfl
      have h1 : ch.2.1.length ≤ n / 18 + 0 := hPause.2.2.2.1
      have h2 : ch.2.2.length ≤ n / 18 + 0 := hPause.2.2.2.2
      change ct.length ≤ n / 18 + 32
      omega
  have hEnv : SatHEnv (n / 18) ((n - 14000) / 9)
      [mkPair (mkPair (mkPair hbM5St .top) (mkPair hbCpaPay (.bnd .pt 32))) hbShadow]
      (Env.cons (t := embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy)
        (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.m5CpaPayloadTy
          (.opt (_root_.SignalPqxdh.LegacyCosted.B authMaxWireLen)))) idealShadowTy))
        (((s.1.1.1, s.1.2), (pv, x₂)), s.2) .nil) :=
    satHEnv_cons (by
      rw [mkPair_eq, mkPair_eq, mkPair_eq, mkPair_eq]
      exact ⟨⟨⟨hPause.1.1.1.1.1, trivial⟩, ⟨hPause.2.1, hx₂Sat⟩⟩, hPause.1.1.2⟩) satHEnv_nil
  have hSat : SatHV (n / 18) ((n - 14000) / 9) (embedTy m5CpaResLegHTy)
      (mkPair (mkPair (mkPair hbRespTarget hbM5St) .top) hbShadow) out := by
    have hOk := hb_m5CpaResume_ok.ok
    generalize m5CpaResumeLegHC = c at hOk houtAP
    exact leHV_sound _ hOk (evalLegC_sound c _ _ hEnv out houtAP.mem)
  rw [mkPair_eq, mkPair_eq, mkPair_eq] at hSat
  have hv1 : v.1 = out.1.1.1 := congrArg Prod.fst hv_eq'
  have hv2 : v.2 = (((out.1.1.2, s.1.1.2), out.1.2), out.2) := congrArg Prod.snd hv_eq'
  rw [hv1, hv2]
  refine ⟨encode_authRdec_le_n hn (hv1 ▸ hNoDh) hSat.1.1.1, ?_⟩
  exact ⟨⟨⟨⟨hSat.1.1.2, trivial⟩, trivial⟩, hSat.2⟩, hPause.1.2⟩

private theorem m5CpaHandlePost_honest_raw (S : Setup) (b : QueryBudget) {n : ℕ}
    (hn : authWireMin ≤ n) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (v : (authCodec S).R.denote × m5CpaShadowStHTy.denote)
    (hqn : ((authGame S).encQ t).length ≤ n) (hHon : CpaM5HonestSt n s)
    (hv' : v ∈ gsupp pqAuthPrimIface primHonAns
      (wireEval (aeadCpaM5_1KeyKindProgH S b).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ CpaM5HonestSt n v.2 := by
  have hNoDh := m5CpaHandlePost_noDhSecrets_hon S b s ((authCodec S).qenc t) v hv'
  let F := AuthKindFuels.ofBudget S b; let qt := (authCodec S).qenc t
  suffices hOut : SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ CpaM5HonestSt n v.2 from
    ⟨encode_authRdec_le_n hn hNoDh hOut.1, hOut.2⟩
  exact gsuppW_dispatchAuthQ primHonAnsAi s qt _ _ _ _ _ _ _ _ _ _ _ _
    (fun u _ _ hy => m5CpaBaseArm_honest S _ (hbM5Base_leg0_ok F.K_on) u s qt hHon hy)
    (fun u _ _ hy => m5CpaBaseArm_honest S _ (hbM5Base_leg1_ok F.K_on) u s qt hHon hy)
    (fun x _ _ hy => m5CpaBaseArm_honest S _ (hbM5Base_leg2_ok F.K_on) x s qt hHon hy)
    (fun x _ _ hy => m5CpaBaseArm_honest S _ (hbM5Base_leg3_ok F.K_on) x s qt hHon hy)
    (fun x hx _ hy => m5CpaSendPostArm_honest S F true x s qt hHon
      (fun hm => by obtain ⟨_, _, _, _, _, ht, rfl⟩ := sendOPK_qenc_inv hx; exact (send_query_m0_m1_le hqn).1 _ _ _ _ _ ht hm) hy)
    (fun x hx _ hy => m5CpaSendPostArm_honest S F false x s qt hHon
      (fun hm => by obtain ⟨_, _, _, _, _, ht, rfl⟩ := sendNoOPK_qenc_inv hx; exact (send_query_m0_m1_le hqn).2 _ _ _ _ _ ht hm) hy)
    (fun x hx _ hy => m5CpaRecvArm_honest S F true x s qt hHon
      (fun hk => by obtain ⟨_, _, _, _, ht, rfl⟩ := recvOPK_qenc_inv hx; exact (recv_query_aeadCt_le hqn).1 _ _ _ _ ht hk) hy)
    (fun x hx _ hy => m5CpaRecvArm_honest S F false x s qt hHon
      (fun hk => by obtain ⟨_, _, _, _, ht, rfl⟩ := recvNoOPK_qenc_inv hx; exact (recv_query_aeadCt_le hqn).2 _ _ _ _ ht hk) hy)
    (fun x _ _ hy => m5CpaRoArm_honest S F x s qt hHon hy)
    (fun x _ _ hy => m5CpaRoRootArm_honest S F x s qt hHon hy)
    (fun x _ _ hy => m5CpaNoneArm_honest S x s qt hHon hy)
    (fun x _ _ hy => m5CpaBaseArm_honest S _ hbM5Base_leg11_ok x s qt hHon hy)
    v ⟨hv'⟩

/-! ## §6. Exported Canonical `canonAuCpaM5R2` Honest Lemmas & `auCpaM5_hChooseLen` -/

private theorem canonAuCpaM5R2_init_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuCpaM5R2 S b w hw0).init =
      _root_.Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
        (_root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC
          _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.tightWidths
          (cpaM5KindInitHC S b)) := rfl

private theorem canonAuCpaM5R2_chDone_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuCpaM5R2 S b w hw0).chDone =
      _root_.Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
        (_root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC
          _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.tightWidths
          cpaM5KindChDoneHC) := rfl

private theorem canonAuCpaM5R2_handlePre_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuCpaM5R2 S b w hw0).handlePre =
      _root_.Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
        (_root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC
          _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.tightWidths
          (cpaM5KindHandlePreHC S (AuthKindFuels.ofBudget S b))) := rfl

private theorem canonAuCpaM5R2_resume_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuCpaM5R2 S b w hw0).resume =
      _root_.Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
        (_root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC
          _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.tightWidths
          (cpaM5KindResumeHC S)) := rfl

private theorem canonAuCpaM5R2_handlePost_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuCpaM5R2 S b w hw0).handlePost =
      _root_.Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
        (_root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC
          _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.tightWidths
          (cpaM5KindHandlePostHC S (AuthKindFuels.ofBudget S b))) := rfl

section ExportedHonest

attribute [local irreducible] cpaM5KindInitHC cpaM5KindChDoneHC cpaM5KindHandlePreHC
  cpaM5KindHandlePostHC

set_option linter.style.haveILetI false in
theorem cpaM5Honest_init {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (x : Unit) (v : Unit × m5CpaShadowStHTy.denote)
    (hv :
      letI := (auCpaWS w hw0).domCodec
      letI := (auCpaWS w hw0).pairCodec
      v ∈ supportWhere (fun q y => ∃ a, PrimAnsHonest ((auCpaWS w hw0).wireIso.toQ q) a ∧
        (auCpaWS w hw0).wireIso.ansBack q a = y)
        (wireEval (canonAuCpaM5R2 S b w hw0).init (.cons x .nil))) :
    CpaM5HonestSt n v.2 := by
  letI := (auCpaWS w hw0).domCodec
  letI := (auCpaWS w hw0).pairCodec
  cases x
  have hv1 := supportWhere_subset_gsupp
    (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) primHonAns _
    (wireSec_honest_imp_prim hw0) _ hv
  rw [canonAuCpaM5R2_init_eq] at hv1
  exact m5CpaInit_honest_raw S b v
    (gsupp_comp_barrier_prim hw0 (cpaM5KindInitHC S b) (cpaM5H_inRange S b).init
      (.cons () .nil) hv1)

set_option linter.style.haveILetI false in
theorem cpaM5Honest_chDone {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (s : m5CpaShadowStHTy.denote) (c : Bool) (ch : Bytes × Bytes × Bytes)
    (hv :
      letI := (auCpaWS w hw0).domCodec
      letI := (auCpaWS w hw0).pairCodec
      ch ∈ supportWhere (fun q y => ∃ a, PrimAnsHonest ((auCpaWS w hw0).wireIso.toQ q) a ∧
        (auCpaWS w hw0).wireIso.ansBack q a = y)
        (wireEval (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons c .nil)))) :
    cpaChOK n ch := by
  letI := (auCpaWS w hw0).domCodec
  letI := (auCpaWS w hw0).pairCodec
  have hv1 := supportWhere_subset_gsupp
    (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) primHonAns _
    (wireSec_honest_imp_prim hw0) _ hv
  rw [canonAuCpaM5R2_chDone_eq] at hv1
  exact m5CpaChDone_honest_raw S b s c ch
    (gsupp_comp_barrier_prim hw0 cpaM5KindChDoneHC (cpaM5H_inRange S b).chDone
      (.cons s (.cons c .nil)) hv1)

set_option linter.style.haveILetI false in
theorem cpaM5Honest_pre {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (hn : authWireMin ≤ n) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hqn : ((authGame S).encQ t).length ≤ n) (hHon : CpaM5HonestSt n s)
    (v : m5CpaPreAtomHTy.denote)
    (hv :
      letI := (auCpaWS w hw0).domCodec
      letI := (auCpaWS w hw0).pairCodec
      v ∈ supportWhere (fun q y => ∃ a, PrimAnsHonest ((auCpaWS w hw0).wireIso.toQ q) a ∧
        (auCpaWS w hw0).wireIso.ansBack q a = y)
        (wireEval (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    Sum.elim
      (fun rs => (BitCodec.encode ((authCodec S).rdec t rs.1)).length ≤ n ∧ CpaM5HonestSt n rs.2)
      (fun p => cpaChOK n p.1 ∧ CpaM5HonestPause n p.1 p.2.1 p.2.2) v := by
  letI := (auCpaWS w hw0).domCodec
  letI := (auCpaWS w hw0).pairCodec
  have hv1 := supportWhere_subset_gsupp
    (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) primHonAns _
    (wireSec_honest_imp_prim hw0) _ hv
  rw [canonAuCpaM5R2_handlePre_eq] at hv1
  exact m5CpaHandlePre_honest_raw S b hn s t v hqn hHon
    (gsupp_comp_barrier_prim hw0 (cpaM5KindHandlePreHC S (AuthKindFuels.ofBudget S b)) (cpaM5H_inRange S b).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) hv1)

set_option linter.style.haveILetI false in
theorem cpaM5Honest_res {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (hn : authWireMin ≤ n) (t : AuthQuery S) (ch : Bytes × Bytes × Bytes)
    (pv : m5CpaPayloadAtomTy.denote) (s : m5CpaShadowStHTy.denote)
    (hPause : CpaM5HonestPause n ch pv s) (x₂ : Option Bytes) (hx₂ : CpaIn₂Honest ch x₂)
    (v : (authCodec S).R.denote × m5CpaShadowStHTy.denote)
    (hv :
      letI := (auCpaWS w hw0).domCodec
      letI := (auCpaWS w hw0).pairCodec
      v ∈ supportWhere (fun q y => ∃ a, PrimAnsHonest ((auCpaWS w hw0).wireIso.toQ q) a ∧
        (auCpaWS w hw0).wireIso.ansBack q a = y)
        (wireEval (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ CpaM5HonestSt n v.2 := by
  letI := (auCpaWS w hw0).domCodec
  letI := (auCpaWS w hw0).pairCodec
  have hv1 := supportWhere_subset_gsupp
    (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) primHonAns _
    (wireSec_honest_imp_prim hw0) _ hv
  rw [canonAuCpaM5R2_resume_eq] at hv1
  exact m5CpaResume_honest_raw S hn t ch pv s hPause x₂ hx₂ v
    (gsupp_comp_barrier_prim hw0 (cpaM5KindResumeHC S) (cpaM5H_inRange S b).resume
      (.cons s (.cons pv (.cons x₂ .nil))) hv1)

set_option linter.style.haveILetI false in
theorem cpaM5Honest_post {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (hn : authWireMin ≤ n) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hqn : ((authGame S).encQ t).length ≤ n) (hHon : CpaM5HonestSt n s)
    (v : (authCodec S).R.denote × m5CpaShadowStHTy.denote)
    (hv :
      letI := (auCpaWS w hw0).domCodec
      letI := (auCpaWS w hw0).pairCodec
      v ∈ supportWhere (fun q y => ∃ a, PrimAnsHonest ((auCpaWS w hw0).wireIso.toQ q) a ∧
        (auCpaWS w hw0).wireIso.ansBack q a = y)
        (wireEval (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ CpaM5HonestSt n v.2 := by
  letI := (auCpaWS w hw0).domCodec
  letI := (auCpaWS w hw0).pairCodec
  have hv1 := supportWhere_subset_gsupp
    (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) primHonAns _
    (wireSec_honest_imp_prim hw0) _ hv
  rw [canonAuCpaM5R2_handlePost_eq] at hv1
  exact m5CpaHandlePost_honest_raw S b hn s t v hqn hHon
    (gsupp_comp_barrier_prim hw0 (cpaM5KindHandlePostHC S (AuthKindFuels.ofBudget S b)) (cpaM5H_inRange S b).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) hv1)

end ExportedHonest

/-! ### Stage-1 Choose-Plaintext Length Bound (`auCpaM5_hChooseLen`) -/

private theorem mem_support_of_mem_support_simulateQ {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type}
    (oa : OracleComp spec₁ α) {x : α} (hx : x ∈ support (simulateQ impl oa)) :
    x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hx
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_query, mem_support_bind_iff] at hx
    obtain ⟨u, _, hxu⟩ := hx
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query q u, ih u hxu⟩

private theorem allGameQueriesM5_of_fit {S : Setup} {n : ℕ}
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hFit : AllGameQueriesFit n oa) :
    AllGameQueriesM5 (fun t : AuthQuery S => match t with
      | .sendOPK _ _ _ m0 m1 | .sendNoOPK _ _ _ m0 m1 =>
          9 * m0.length + 256 ≤ authNIO n ∧ 9 * m1.length + 256 ≤ authNIO n
      | _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
    rcases q with uq | t
    · simp only [AllGameQueriesM5, construct_query_bind]
      simp only [AllGameQueriesFit, construct_query_bind] at hFit
      exact fun u => ih u (hFit u)
    · simp only [AllGameQueriesM5, construct_query_bind]
      simp only [AllGameQueriesFit, construct_query_bind] at hFit
      refine ⟨?_, fun u => ih u (hFit.2 u)⟩
      have hlen : (BitCodec.encode t).length ≤ n := hFit.1
      have hnio : n + 256 ≤ authNIO n := by dsimp only [authNIO]; omega
      cases t with
      | sendOPK u i bu m0 m1 =>
        change (enc (4 : Nat) ++ enc u ++ enc i ++ enc bu ++ enc m0 ++ enc m1).length ≤ n at hlen
        simp only [List.length_append, enc, encode_bytes_len] at hlen
        omega
      | sendNoOPK u i bu m0 m1 =>
        change (enc (5 : Nat) ++ enc u ++ enc i ++ enc bu ++ enc m0 ++ enc m1).length ≤ n at hlen
        simp only [List.length_append, enc, encode_bytes_len] at hlen
        omega
      | _ => trivial

/-- Stage-1 plaintext-length bound for `AuthM5WBase.authM5_cpa_adv_eq`: every `(ad, (m0, m1))`
emitted by `(aeadCpaM5_1KeyKindProg S b).eval1` satisfies `9 * |m0| + 256 ≤ authNIO n` and
`9 * |m1| + 256 ≤ authNIO n` whenever `AllGameQueriesFit n A.1.run`. -/
theorem auCpaM5_hChooseLen {S : Setup} {b : QueryBudget} {n : ℕ}
    {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run) (P : Primitives) :
    ∀ cm ∈ support (simulateQ (primBaseImpl P)
      ((aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false)),
      9 * cm.1.2.1.length + 256 ≤ authNIO n ∧ 9 * cm.1.2.2.length + 256 ≤ authNIO n := by
  intro cm hcm
  have hmem := mem_support_of_mem_support_simulateQ (primBaseImpl P) _ hcm
  exact aeadCpaM5_1KeyKindProg_choose_msgs_pred S b
    (fun bs => 9 * bs.length + 256 ≤ authNIO n)
    (by simp only [List.length_nil, authNIO]; omega)
    b.q_total A.1.run (allGameQueriesM5_of_fit A.1.run hFit) cm hmem

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaHonest
