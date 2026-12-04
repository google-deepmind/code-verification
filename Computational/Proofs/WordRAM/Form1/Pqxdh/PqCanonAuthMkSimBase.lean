/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkRecvBound -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvT
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvF
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase

/-!
# `AuMkReach` → `MkDynStInv`, Fixed/Offline/Online `exactX` & `costAtS` (`PqCanonAuthMkSimBase`, `#18`)

Untrusted proof-side module (`Computational/Proofs/`, `std3` axioms only).
Discharges the internal `MkRecvArmBound` bridge via H5's split `recvT`/`recvF` certificates and
proves all `exactX` and `costAtS` bounds (`init`, `finish`, offline `handle`, online `handle`)
for `canonAuMkR`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSimBase

open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface PTag Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery PreKeyBundleInput PreKeyMsg QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec msgKeyPrfOracle pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfMk tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy authSendQAtomicTy roFixedShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (authMkRecvPreKB authMkSendPreKB liftPrfMk1 mkRebuildE prfMkKindHandleC prfMsgKeys1KeyKindProgH
    shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPreRen
  shadowArmC shadowBindC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_eq_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPTagQuery canonPrfMkC
  canonPrfMkQuery canonSaltE fit32VarE mapQueryComp tightWidths zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (pureEval?_canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX (canonPrfMkQueryX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (auPTagHmExactB costAtS_reSampC
  cost_widenPBE_le_succ mapQueryComp_costAtS_le_mul)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (prfMsgKeys1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkRecvBound (MkRecvArmBound RecvPolySmall
  canonAuMk_handle_exactX_le_kindOn_of_mkRecv mkRecvArmBound_of_certs sendPoly_recvPolySmall)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (MkStTy auMkAns
  canonAuMkR_exactX_le_dynXT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp BShpOK EnvBShp FuelPoly
  auMkRawAns baseOK compLoopCaps dynX_reSampC_eq evalCompDXG natOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkOpH_ok auMkRawCH
  auMkRawCH_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps (compLoopCaps_canonPrfMkC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (MkDynStInv
  canonAuMk_handle_exactX_le_kindRo dynX_le_of_certPoly mkRoArmPoly mkRoRootArmPoly mkStBShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn (IsSendRecvAuthQ armRecv armSend)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs (armRecv_caps basePoly
  cert_of_polyB sendPoly)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvT (armRecv_cert_true
  recvPolyT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvF (armRecv_cert_false
  recvPolyF recvPolyF_small)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinClose (MkFinShort
  canonAuMk_finish_exactX_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval1 (BLen TyCk ValCkShift)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a (AuMkReach mkStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (compRename_costAtS
  costAtS_bind_ge_left roFixedShadowArmC_costAtS_ge shadowArmC_costAtS_ge zeroVal)

theorem pos64 {w : ℕ} (h : 64 ≤ w) : 0 < w := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) h
theorem ge6_of_ge64 {w : ℕ} (h : 64 ≤ w) : 6 ≤ w := Nat.le_trans (by decide) h

/-! ## §1. Online `55×` `costAtS` Bound for `canonAuMkR` -/

private def mkExactTagB : pqPrfMkIface.Tag → Bool
  | .inl t => auPTagHmExactB t
  | .inr s => decide (s.val = 32)

private abbrev MkExactTag (g : pqPrfMkIface.Tag) : Prop := mkExactTagB g = true

section MkExact
open _root_.SignalPqxdh.LegacyCosted (B pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext authHybridStateTy authMkSaltCacheTy
  bindV drKeyTy finishAuthRecvMkC finishRecvUnmatchedMkPreC idealShadowTy msgKeysTy preKeyMsgTy
  prepareAuthHybridRecvHC preparedAuthRecvTy prfMkCoreTy recvFinishResTy recvFinishTagRunC
  recvFinishTagTy recvQTy v)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH (mkOnlineArm)

private def legToAuthPTag : _root_.SignalPqxdh.LegacyCosted.PTag → AuthPTag
  | .x25519 => .inl .x25519 | .x25519Base => .inl .x25519Base
  | .isCanonical => .inl .isCanonical | .pow8 => .inl .pow8
  | .sigPkGen => .inl .sigPkGen | .sigSign m => .inl (.sigSign m)
  | .sigVerify m => .inl (.sigVerify m) | .kemKeyGen => .inl .kemKeyGen
  | .kemEncaps => .inl .kemEncaps | .kemDecaps => .inl .kemDecaps
  | .hkdfDerive96 w => .inl (.hkdfDerive96 w)
  | .rootCreateChain => .inr .rootCreateChain | .chainKdfSeed => .inr .chainKdfSeed
  | .chainKdfNext => .inr .chainKdfNext | .spqrInitSend p c => .inr (.spqrInitSend p c)
  | .spqrInitRecv p c => .inr (.spqrInitRecv p c) | .deriveMsgKeys s => .inr (.deriveMsgKeys s)
  | .aeadEnc a m c => .inr (.aeadEnc a m c) | .aeadDec a c m => .inr (.aeadDec a c m)

private abbrev PMkx : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag → Prop := fun g =>
  ∀ (Γ' : List (Ty pqAtomicSig)) e,
    QueriesIn MkExactTag
      (tlPrfMk.mapQuery (Γ := Γ') (Sum.inl g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) e)

private theorem pMkx_of {g : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag}
    (h : auPTagHmExactB (legToAuthPTag g) = true) : PMkx g := fun _ _ => by cases g <;> exact h

local syntax "qin_mkx" ("[" ident,* "]")? : tactic
local macro_rules
  | `(tactic| qin_mkx) => `(tactic| (
      qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
        Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
        Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
        Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
        Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
      all_goals first | exact pMkx_of (by decide) | decide))
  | `(tactic| qin_mkx [$ls,*]) => `(tactic| (
      qin_tac [$ls,*, Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
        Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
        Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
        Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
        Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
      all_goals first | exact pMkx_of (by decide) | decide))

private theorem mkx_prep (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (opk : Bool)
    (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn PMkx (prepareAuthHybridRecvHC (Δ := Δ) S K opk hst x sh) := by qin_mkx

private theorem mkx_rft (S : Setup) (K : ℕ) {Γ₁ Δ : List (Ty pqSig)} (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    QueriesIn PMkx (recvFinishTagRunC S K tag res?) := by qin_mkx

private theorem mkx_finMk (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy) (drKey : Expr pqxdhOps Δ drKeyTy)
    (rk1 ck1_1 : Expr pqxdhOps Δ (B 32)) (rc' : Expr pqxdhOps Δ .nat)
    (cache' : Expr pqxdhOps Δ authMkSaltCacheTy) (mks : Expr pqxdhOps Δ msgKeysTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    QueriesIn PMkx (finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks) := by
  qin_mkx [mkx_rft]

private theorem mkx_finUnm (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (core : Var Γ₁ prfMkCoreTy) (msg : Var Γ₂ preKeyMsgTy) (prep : Var Γ₃ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rSlot rc' : Expr pqxdhOps Δ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn PMkx (finishRecvUnmatchedMkPreC S K core msg prep drKey rk1 spqrSalt? rSlot rc') := by
  qin_mkx [mkx_rft]

private theorem mkx_sendT (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag
      (mkOnlineArm S F (fun core x sh => authMkSendPreKB S F.K_on F.K_ro true core x sh)) := by
  qin_mkx

private theorem mkx_sendF (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag
      (mkOnlineArm S F (fun core x sh => authMkSendPreKB S F.K_on F.K_ro false core x sh)) := by
  qin_mkx

private theorem mkx_recvT (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag
      (mkOnlineArm S F (fun core x sh =>
        bindV (authMkRecvPreKB S F.K_on F.K_ro true core x sh) fun r => .ret (.pair (v r) (v sh)))) := by
  qin_mkx [mkx_prep, mkx_rft, mkx_finUnm, mkx_finMk]

private theorem mkx_recvF (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag
      (mkOnlineArm S F (fun core x sh =>
        bindV (authMkRecvPreKB S F.K_on F.K_ro false core x sh) fun r => .ret (.pair (v r) (v sh)))) := by
  qin_mkx [mkx_prep, mkx_rft, mkx_finUnm, mkx_finMk]

private theorem mkx_handle (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag (prfMkKindHandleC S F) := by
  unfold prfMkKindHandleC
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (mkx_sendT S F) (mkx_sendF S F)
    (mkx_recvT S F) (mkx_recvF S F) ?_ ?_ ?_ ?_ <;> qin_mkx
end MkExact

private theorem cost_canonPrfMkQuery_hm55 {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (hg : MkExactTag g) (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) :
    (canonPrfMkQuery tightWidths g e).cost ≤ 55 * (Comp.query g e).cost := by
  rcases g with t0 | s
  · refine (AutoPqCanonMiscRen.cost_canonAuthPTagQuery_overhead tightWidths
      (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ => rfl) t0 e).trans ?_
    have hTW :
        tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
        tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
        tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
        tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
        tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
        tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
    rcases t0 with t | t <;> cases t <;>
      simp only [MkExactTag, mkExactTagB, auPTagHmExactB, decide_eq_true_eq, CanonComp.canonAuthPTag,
        AutoPqCanonMiscRen.canonAuthPTagOverhead, AutoPqCanonMiscRen.widenPBEOverhead,
        Comp.cost, AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost] at hg ⊢ <;>
      (try split_ifs) <;> omega
  · let s' : ℕ+ := s
    have hs : s'.val = 32 := of_decide_eq_true hg
    have hs32 : (s' + (32 : ℕ+)).val = s'.val + 32 := rfl
    dsimp only [canonPrfMkQuery, Comp.cost, msgKeyPrfOracle] at e ⊢
    have h32 : (32 : ℕ+).val = 32 := rfl
    have hMk : tightWidths.prfMk.val = 32 := rfl
    have h1 := cost_widenPBE_le_succ (show (32 : ℕ+).val ≤ tightWidths.prfMk.val by omega)
      (zero32E (Γ := Γ))
    have h2 := cost_widenPBE_le_succ (show (32 : ℕ+).val ≤ tightWidths.prfMk.val by omega)
      (fit32VarE s' (Γ := Γ))
    have hz0 : (zero32E (Γ := Γ)).cost ≤ 70 := by
      simp only [zero32E, Expr.cost, AtomicPureOp.cost, List.length_replicate, h32]; omega
    have hf0 : (fit32VarE s' (Γ := Γ)).cost ≤ 2 * s'.val + 170 := by
      simp only [fit32VarE, zero32E, Expr.cost, AtomicPureOp.cost,
        List.length_replicate, h32, hs32]; omega
    dsimp only [s'] at hs h2 hf0; clear hs32 s'
    unfold canonSaltE; simp only [Expr.cost]; omega

theorem canonAuMkR_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuMkR S b w hw0).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonAuMkR S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (canonAuthSplitNums S b).msgk.cOn := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfMsgKeys1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert : costAtS (prfMkKindHandleC S F) ρ ≤ (canonAuthSplitNums S b).msgk.cOn :=
    (prfMsgKeys1KeyKindProgH_splitCert S b).on_le st t h0
  have hRe : costAtS (canonAuMkR S b w hw0).handle ρ =
      costAtS (canonPrfMkC tightWidths (prfMkKindHandleC S F)) ρ :=
    costAtS_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw0) _ ρ
  have h55 : costAtS (canonPrfMkC tightWidths (prfMkKindHandleC S F)) ρ ≤
      55 * costAtS (prfMkKindHandleC S F) ρ := by
    simpa [canonPrfMkC] using mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonPrfMkQuery tightWidths g e)
      (fun g e ρ' => by
        rcases g with t0 | _
        · exact pureEval?_canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ _ => rfl) t0 e ρ'
        · rfl)
      (fun g hg e => cost_canonPrfMkQuery_hm55 g hg e)
      (prfMkKindHandleC S F) (mkx_handle S F) ρ
  have h1 := le_trans (le_of_eq hRe) (le_trans h55 (Nat.mul_le_mul_left 55 hCert))
  exact le_trans (Nat.mul_le_mul_left 35 h1) (by omega)

/-! ## §2. `AuMkReach` → `MkDynStInv`, Init, Finish, & Offline `exactX`/`costAtS` -/

private def blenToBLin (L1 L2 L3 L4 : ℕ) (b : BLen) : BLin :=
  ⟨b.c + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4, b.kq⟩

private def mkToBShp (L1 L2 L3 L4 : ℕ) : (t : Ty pqAtomicSig) → TyCk t → BShp t
  | .base (.pbytes _), b | .base (.bytes _), b => blenToBLin L1 L2 L3 L4 b
  | .base _, _ => ⟨0, 0⟩
  | .unit, _ | .bool, _ => ()
  | .nat, _ => none
  | .opt t, sh | .tbl t, sh => mkToBShp L1 L2 L3 L4 t sh
  | .prod t u, sh | .sum t u, sh => (mkToBShp L1 L2 L3 L4 t sh.1, mkToBShp L1 L2 L3 L4 u sh.2)
  | .list t, sh => mkToBShp L1 L2 L3 L4 t sh.2

private theorem valCkShift_toBShp (L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ) :
    ∀ (t : Ty pqAtomicSig) (sh : TyCk t) (v : t.denote),
      ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t sh v → BShpOK Lq t (mkToBShp L1 L2 L3 L4 t sh) v
  | .base s, sh, v, h => by
      cases s <;> first
        | (simp only [mkToBShp, blenToBLin, BShpOK, baseOK, BLin.eval, ValCkShift, BLen.eval] at h ⊢
           exact h)
        | (simp only [BShpOK, baseOK])
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, _, _ => by simp only [mkToBShp, BShpOK, natOK]
  | .opt t, sh, _, h => fun x hx => by subst hx; exact valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh x h
  | .tbl t, sh, f, h => fun i => valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh (f i) (h i)
  | .prod t u, sh, v, h =>
      ⟨valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh.1 v.1 h.1,
        valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 u sh.2 v.2 h.2⟩
  | .sum t u, sh, _, h =>
      ⟨fun a ha => by subst ha; exact valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh.1 a h,
        fun b hb => by subst hb; exact valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 u sh.2 b h⟩
  | .list t, sh, _, h => fun x hx =>
      valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh.2 x (h.2 x hx)

theorem auMkReach_mkDynStInv {S : Setup} {b : QueryBudget} {q_cap k : ℕ} {s : MkStTy.denote}
    (h : AuMkReach S b q_cap k s) : MkDynStInv (q_cap / 9) s :=
  AuthMkSimDynXSound.BShp.le_ok (q_cap / 9) MkStTy _ _ s (by kernel_rfl)
    (valCkShift_toBShp 0 0 0 0 _ _ _ (q_cap / 9) 0 _ _ _ h.2)

theorem auMk_encQ_div_le {S : Setup} {q_cap : ℕ} (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) : ((authGame S).encQ t).length / 9 ≤ q_cap / 9 :=
  Nat.div_le_div_right ht

theorem auMk_lq_le (q_cap : ℕ) (hq : q_cap ≤ 2 ^ 20) : q_cap / 9 ≤ 116508 :=
  (Nat.div_le_div_right hq).trans (by decide)

private theorem len_le_30000 {α : Type} {xs : List α} {c L : ℕ} (h : xs.length ≤ c + 0 * L)
    (hc : c ≤ 30000) : xs.length ≤ 30000 := by omega

private theorem mkDynStInv_mkFinShort {Lq : ℕ} {s : MkStTy.denote} (hs : MkDynStInv Lq s) :
    MkFinShort s.1.1.2.2.2.2.1 where
  prin p hp := len_le_30000 (c := 14564) (L := Lq) (hs.1.1.2.2.2.2.1.1.2.2.1 p hp).2.2.1 (by decide)
  spk e he := len_le_30000 (c := 30000) (L := Lq) (hs.1.1.2.2.2.2.1.1.2.2.2.1 e he).2.2.1 (by decide)
  pqspk e he := len_le_30000 (c := 30000) (L := Lq)
    (hs.1.1.2.2.2.2.1.1.2.2.2.1 e he).2.2.2.2.2.1 (by decide)
  opk o ho := len_le_30000 (c := 14564) (L := Lq)
    (hs.1.1.2.2.2.2.1.1.2.2.2.2.1 o ho).2.2.1 (by decide)
  sess x hx := len_le_30000 (c := 32) (L := Lq)
    (hs.1.1.2.2.2.2.1.1.2.2.2.2.2.1 x hx).2.2.2.2.2.2.2.2.1 (by decide)
  initK r hr :=
    ⟨len_le_30000 (c := 30000) (L := Lq) (hs.1.1.2.2.2.2.1.2.1 r hr).2.2.1 (by decide),
     len_le_30000 (c := 30000) (L := Lq) (hs.1.1.2.2.2.2.1.2.1 r hr).2.2.2 (by decide)⟩
  recvK r hr := len_le_30000 (c := 30000) (L := Lq) (hs.1.1.2.2.2.2.1.2.2.1 r hr).2.2.1 (by decide)

private def mkInitEnvShp : EnvBShp [.unit] := .cons () .nil

private def mkInitPoly : FuelPoly :=
  ((evalCompDXG auMkOpH auMkRawCH [] mkInitEnvShp
    (mapQueryComp (fun g e => canonPrfMkQueryX tightWidths g e)
      (prfMsgKeys1KeyKindProgH ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩).init)).map (·.1)).getD FuelPoly.zero

theorem canonAuMk_init_exactX_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (b : QueryBudget) (u : Unit) :
    exactX (auMkAns w (pos64 hw64)) (pqAuthEMF w) (pqECNatPrfMkG w (ge6_of_ge64 hw64) authAnsCap)
        (canonAuMkR S b w (pos64 hw64)).init (.cons u .nil) ≤ 1000000000 := by
  have h0 := (canonAuMkR_exactX_le_dynXT S b (ge6_of_ge64 hw64)).1 (.cons u .nil)
  have h1 := h0.trans (dynX_reSampC_eq (pos64 hw64)
    (canonPrfMkC tightWidths (prfMsgKeys1KeyKindProgH S b).init) (.cons u .nil)).le
  have hCaps : compLoopCaps (canonPrfMkC tightWidths (prfMsgKeys1KeyKindProgH S b).init) = [] := by
    rw [compLoopCaps_canonPrfMkC]; kernel_rfl
  have h2 := dynX_le_of_certPoly (A := auMkRawAns) (AuthKindFuels.ofBudget S b) 0 0
    (auMkOpH_ok _ _ _ hw64) (auMkRawCH_ok _ _ _ (ge6_of_ge64 hw64) hw192)
    (canonPrfMkC tightWidths (prfMsgKeys1KeyKindProgH S b).init) [] mkInitEnvShp mkInitPoly
    (cert_of_polyB _ _ _ _ (by kernel_rfl))
    (by rw [hCaps]; trivial) (.cons u .nil) ⟨trivial, trivial⟩
  have hSm : mkInitPoly.c ≤ 1000000000 ∧ mkInitPoly.kOn = 0 ∧ mkInitPoly.kOn2 = 0 ∧
      mkInitPoly.kDh = 0 ∧ mkInitPoly.kDh2 = 0 ∧ mkInitPoly.kRo = 0 ∧ mkInitPoly.kH = 0 ∧
      mkInitPoly.kL = 0 ∧ mkInitPoly.kHL = 0 ∧ mkInitPoly.kOnL = 0 ∧ mkInitPoly.kDhL = 0 := by
    decide
  obtain ⟨hc, h2', h3', h4', h5', h6', h7', h8', h9', h10', h11'⟩ := hSm
  refine h1.trans (h2.trans ?_)
  simp only [FuelPoly.eval, h2', h3', h4', h5', h6', h7', h8', h9', h10', h11',
    Nat.zero_mul, Nat.add_zero]
  exact hc

theorem canonAuMk_finish_exactX_le_mkXF {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (b : QueryBudget) (n : ℕ) {Lq : ℕ} (s : MkStTy.denote)
    (bo : (Ty.bool : Ty pqAtomicSig).denote) (hs : MkDynStInv Lq s) :
    exactX (auMkAns w (pos64 hw64)) (pqAuthEMF w) (pqECNatPrfMkG w (ge6_of_ge64 hw64) authAnsCap)
        (canonAuMkR S b w (pos64 hw64)).finish (.cons s (.cons bo .nil)) ≤
      (canonAuthHeadlineFuels S b n).mkXF := by
  have h := @canonAuMk_finish_exactX_le 0 w hw64 hw192 S b s bo (mkDynStInv_mkFinShort hs)
  have hK : (AuthKindFuels.ofBudget S b).K_on = authKindCounts b 0 := by
    rw [AuthKindFuels.K_on_eq_M_on]; rfl
  rw [hK] at h; exact h

private def mkSt0Val : MkStTy.denote := zeroVal MkStTy rfl

private theorem compRename_3_costAtS {a1 a2 a3 t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (r : {u : Ty pqAtomicSig} → Var [a1, a2, a3] u → Var Γ u)
    (c : Comp pqAtomicOps pqPrfMkIface [a1, a2, a3] t)
    (x1 : a1.denote) (x2 : a2.denote) (x3 : a3.denote) (ρ' : Env Γ)
    (h0 : ρ'.get (r .zero) = x1) (h1 : ρ'.get (r (.succ .zero)) = x2)
    (h2 : ρ'.get (r (.succ (.succ .zero))) = x3) :
    costAtS c (.cons x1 (.cons x2 (.cons x3 .nil))) =
      costAtS (Computational.Proofs.SignalPqxdh.AtomicLift.compRename r c) ρ' :=
  (compRename_costAtS r c (.cons x1 (.cons x2 (.cons x3 .nil))) ρ' fun v => by
    cases v with
    | zero => exact h0
    | succ v => cases v with
      | zero => exact h1
      | succ v => cases v with | zero => exact h2 | succ v => nomatch v).symm

private theorem bits_K_cap_le_mk_cOff (S : Setup) (b : QueryBudget) :
    4420 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).msgk.cOff := by
  let F := AuthKindFuels.ofBudget S b
  have hWon0 : ∀ {Γ : List (Ty pqAtomicSig)} {t0 : Ty pqAtomicSig} (x : t0.denote) (ρ : Env Γ),
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedHasWonE
        (.fst (.fst .v0))).eval (.cons ((mkSt0Val.1.1.2.2.2.2, mkSt0Val.1.2), x) ρ) = false :=
    fun _ _ => rfl
  generalize mkSt0Val = st₀ at hWon0
  let ρ₀ : Env [(prfMsgKeys1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st₀ (.cons ((authCodec S).qenc (.roQuery [])) .nil)
  refine le_trans ?_ ((prfMsgKeys1KeyKindProgH_splitCert S b).off_le st₀ (.roQuery []) rfl)
  have hD1 : DispatchesToS (prfMsgKeys1KeyKindProgH S b).handle ρ₀ _ _ _ :=
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD1]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (le_of_eq (compRename_3_costAtS _
    (shadowArmC (sh := shA)
      (.bind (roFixedShadowArmC aiPrfMk F.K_cap
          (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0))))))
    ([] : (_root_.ReductionDsl.PB 192).denote) st₀ ((authCodec S).qenc (.roQuery [])) _ rfl rfl rfl))
  refine le_trans ?_ (shadowArmC_costAtS_ge _ _ st₀ (.cons ((authCodec S).qenc (.roQuery [])) .nil))
  exact le_trans (roFixedShadowArmC_costAtS_ge aiPrfMk F.K_cap _ _ _ (hWon0 _ _))
    (costAtS_bind_ge_left _ _ _)

theorem canonAuMk_handle_exactX_off_le_cOff (S : Setup) (b : QueryBudget) (n : ℕ) {w : ℕ}
    (hw : 64 ≤ w) (hw2 : w ≤ 192) {Lq : ℕ} {s : MkStTy.denote} (t : AuthQuery S)
    (hk : (authGame S).kind t ≠ 0) (hs : MkDynStInv Lq s)
    (hq : ((authGame S).encQ t).length / 9 ≤ Lq) (hL : Lq ≤ 116508) :
    exactX (auMkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatPrfMkG w (ge6_of_ge64 hw) authAnsCap)
        (canonAuMkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10800 * (canonAuthSplitNums S b).msgk.cOff + 30 * (n + 1) + 400000000) := by
  have h := canonAuMk_handle_exactX_le_kindRo S b hw hw2 t hk hs hq
  simp only [FuelPoly.eval, mkRoArmPoly, mkRoRootArmPoly, Nat.zero_mul, Nat.add_zero] at h
  have hHL := Nat.mul_le_mul_left (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) hL
  have hH : avlHeightCap (AuthKindFuels.ofBudget S b).K_cap =
      2 * bits (AuthKindFuels.ofBudget S b).K_cap := rfl
  generalize avlHeightCap (AuthKindFuels.ofBudget S b).K_cap * Lq = p at h hHL
  rw [hH] at h hHL
  have hKcap : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    dsimp only [AuthKindFuels.ofBudget]
    have h1 := Nat.min_le_right b.q_on b.q_total
    have h2 := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
    omega
  have hbits : bits (AuthKindFuels.ofBudget S b).K_cap ≤ (AuthKindFuels.ofBudget S b).K_cap + 1 :=
    Nat.succ_le_succ (Nat.log_le_self 2 _)
  have hc := bits_K_cap_le_mk_cOff S b
  generalize exactX _ _ _ _ _ = X at h ⊢
  generalize bits (AuthKindFuels.ofBudget S b).K_cap = bk at h hHL hbits hc
  generalize (AuthKindFuels.ofBudget S b).K_cap = kc at hKcap hbits
  generalize (canonAuthSplitNums S b).msgk.cOff = cOff at hc ⊢
  refine le_min ?_ ?_ <;> omega

theorem canonAuMkR_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuMkR S b w hw0).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonAuMkR S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (canonAuthSplitNums S b).msgk.cOff := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfMsgKeys1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert : costAtS (prfMkKindHandleC S F) ρ ≤ (canonAuthSplitNums S b).msgk.cOff :=
    (prfMsgKeys1KeyKindProgH_splitCert S b).off_le st t h1
  have hRe : costAtS (canonAuMkR S b w hw0).handle ρ =
      costAtS (canonPrfMkC tightWidths (prfMkKindHandleC S F)) ρ :=
    costAtS_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw0) _ ρ
  refine Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans ?_)) hCert)
  cases t with
  | roQuery _ =>
      have hDc : DispatchesToS (canonPrfMkC tightWidths (prfMkKindHandleC S F)) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS (prfMkKindHandleC S F) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]; congr 1
  | roRootQuery _ _ =>
      have hDc : DispatchesToS (canonPrfMkC tightWidths (prfMkKindHandleC S F)) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS (prfMkKindHandleC S F) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]; congr 1
  | _ => cases h1

/-! ## §3. Online `msgk.cOn` Lower Bound & Unconditional `exactX` Closer -/

private def exprFindBCaps : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → List ℕ
  | _, _, .findB K _ p => if 190 ≤ p.cost + 1 then [K] else []
  | _, _, _ => []

private def compElseFindBCaps : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqPrfMkIface Γ t → List ℕ
  | _, _, .bind c k => compElseFindBCaps c ++ compElseFindBCaps k
  | _, _, .ite _ _ d => compElseFindBCaps d
  | _, _, .caseOpt e _ s => exprFindBCaps e ++ compElseFindBCaps s
  | _, _, .caseSum _ _ r => compElseFindBCaps r
  | _, _, _ => []

private theorem exprFindBCaps_sound : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) {K : ℕ}, K ∈ exprFindBCaps e → 190 * K ≤ e.cost
  | _, _, .findB K' l p, K, h => by
      dsimp only [exprFindBCaps] at h
      split_ifs at h with hp
      · simp only [List.mem_singleton] at h; subst h
        have := Nat.mul_le_mul_left K hp; dsimp only [Expr.cost]; omega
      · nomatch h
  | _, _, .var _, _, h | _, _, .unit, _, h | _, _, .bool _, _, h | _, _, .nat _, _, h
  | _, _, .none, _, h | _, _, .some _, _, h | _, _, .nil, _, h | _, _, .cons _ _, _, h
  | _, _, .pair _ _, _, h | _, _, .fst _, _, h | _, _, .snd _, _, h | _, _, .inl _, _, h
  | _, _, .inr _, _, h | _, _, .add _ _, _, h | _, _, .sub _ _, _, h | _, _, .mulK _ _, _, h
  | _, _, .divK _ _, _, h | _, _, .modK _ _, _, h | _, _, .lt _ _, _, h | _, _, .eqN _ _, _, h
  | _, _, .not _, _, h | _, _, .and _ _, _, h | _, _, .ite _ _ _, _, h | _, _, .caseOpt _ _ _, _, h
  | _, _, .caseSum _ _ _, _, h | _, _, .len _, _, h | _, _, .take _ _, _, h | _, _, .op _ _, _, h
  | _, _, .anyB _ _ _, _, h | _, _, .mapB _ _ _, _, h | _, _, .foldrB _ _ _ _, _, h
  | _, _, .tconst _, _, h | _, _, .tget _ _, _, h | _, _, .tset _ _ _, _, h => nomatch h

private theorem compElseFindBCaps_sound : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) {K : ℕ}, K ∈ compElseFindBCaps c → 190 * K ≤ c.cost
  | _, _, .bind c k, K, h => by
      rcases List.mem_append.mp h with hc | hk
      · have := compElseFindBCaps_sound c hc; dsimp only [Comp.cost]; omega
      · have := compElseFindBCaps_sound k hk; dsimp only [Comp.cost]; omega
  | _, _, .ite _ _ d, K, h => by have := compElseFindBCaps_sound d h; dsimp only [Comp.cost]; omega
  | _, _, .caseOpt e _ s, K, h => by
      rcases List.mem_append.mp h with he | hs
      · have := exprFindBCaps_sound e he; dsimp only [Comp.cost]; omega
      · have := compElseFindBCaps_sound s hs; dsimp only [Comp.cost]; omega
  | _, _, .caseSum _ _ r, K, h => by have := compElseFindBCaps_sound r h; dsimp only [Comp.cost]; omega
  | _, _, .ret _, _, h | _, _, .sample _ _, _, h | _, _, .query _ _, _, h
  | _, _, .iter _ _ _, _, h | _, _, .findM _ _ _, _, h | _, _, .anyM _ _ _, _, h
  | _, _, .mapM _ _ _, _, h | _, _, .consumeFirstM _ _ _ _, _, h
  | _, _, .foldM _ _ _ _, _, h => nomatch h

private def mkStPrin0Val : MkStTy.denote :=
  let s := mkSt0Val
  let pe0 := zeroVal (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.principalEntryTy) rfl
  let a0 := s.1.1.2.2.2.2.1.1
  let a' := (a0.1, (a0.2.1, ((0, pe0) :: a0.2.2.1, a0.2.2.2)))
  let fh0 := s.1.1.2.2.2.2
  let p0 := s.1.1
  (((p0.1, (p0.2.1, (p0.2.2.1, (p0.2.2.2.1, ((a', fh0.1.2), fh0.2))))), s.1.2), s.2)

private def dummyBu (opk : Bool) : PreKeyBundleInput :=
  { ikB := [], spkId := 0, spkB := [], spkSig := [],
    opkB? := if opk then some (0, []) else none,
    pqspkId := 0, pqspkB := [], pqspkSig := [] }

private def dummyMsg (opk : Bool) : PreKeyMsg :=
  { hdr := { ikAPk := List.replicate 32 0, ekAPk := List.replicate 32 0,
             spkId := 0, opkId? := if opk then some 0 else none,
             pqspkId := 0, kemCt := List.replicate 1568 0 },
    ephAPk := List.replicate 32 0, pqRatchetMsg := [], aeadCt := [] }

private theorem shadowBindC_costAtS_ge {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfMkIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfMkIface (t :: a :: σR :: Γ) (.prod r σR))
    (x : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    costAtS pre (.cons x (.cons st.1 (.cons st.2 ρ))) ≤
      costAtS (shadowBindC pre post) (.cons x (.cons st ρ)) := by
  have hD : DispatchesToS (shadowBindC pre post) (.cons x (.cons st ρ)) _ _ _ :=
    DispatchesToS.bind_pure rfl <| DispatchesToS.bind_pure rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  refine le_of_eq (compRename_costAtS shPreRen pre
    (.cons x (.cons st.1 (.cons st.2 ρ))) _ ?_).symm
  intro u v; cases v with
  | zero => rfl
  | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ _ => rfl

private theorem costAtS_let_ge {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O₀ Γ a) (k : Comp O₀ I (a :: Γ) b) (ρ : Env Γ) :
    costAtS k (.cons (e.eval ρ) ρ) ≤ costAtS (.bind (.ret e) k) ρ := by
  have hc : (Comp.ret (O := O₀) (I := I) e).pureEval? ρ = some (e.eval ρ) := rfl
  dsimp only [costAtS]; rw [hc]; dsimp only; omega

private theorem costAtS_let_val_ge {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O₀ Γ a) (k : Comp O₀ I (a :: Γ) b) (ρ : Env Γ) (v : a.denote) (hv : e.eval ρ = v) :
    costAtS k (.cons v ρ) ≤ costAtS (.bind (.ret e) k) ρ := by
  subst hv; exact costAtS_let_ge e k ρ

private theorem costAtS_ite_false_ge {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (b : Expr O₀ Γ .bool) (c d : Comp O₀ I Γ t) (ρ : Env Γ) (hb : b.eval ρ = false) :
    costAtS d ρ ≤ costAtS (.ite b c d) ρ := by
  dsimp only [costAtS]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem costAtS_caseOpt_some_ge {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O₀ Γ (.opt a)) (n : Comp O₀ I Γ b) (s : Comp O₀ I (a :: Γ) b) (ρ : Env Γ)
    {x : a.denote} (he : e.eval ρ = some x) :
    costAtS s (.cons x ρ) ≤ costAtS (.caseOpt e n s) ρ := by
  dsimp only [costAtS]; rw [he]; dsimp only; omega

private theorem costAtS_bind_none_ge {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O₀ I Γ a) (k : Comp O₀ I (a :: Γ) b) (ρ : Env Γ) (hc : c.pureEval? ρ = none) :
    k.cost ≤ costAtS (.bind c k) ρ := by
  dsimp only [costAtS]; rw [hc]; dsimp only; omega

private theorem liftPrfMk1_costAtS_ge {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a))
    (ρ : Env Γ) :
    costAtS (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tlPrfMk c) (.cons (e.eval ρ) .nil) ≤
      costAtS (liftPrfMk1 c e) ρ := by
  have hD : DispatchesToS (liftPrfMk1 c e) ρ _ _ _ :=
    DispatchesToS.bind_pure (x := e.eval ρ) rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD]
  refine le_trans ?_ (Nat.le_add_right _ _)
  exact le_of_eq (compRename_costAtS _ _ (.cons (e.eval ρ) .nil) _
    (fun v => by cases v with | zero => rfl | succ v => nomatch v)).symm

private def alwaysNoneB : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqPrfMkIface Γ t → Bool
  | _, _, .ret _ => false
  | _, _, .bind c k => alwaysNoneB c || alwaysNoneB k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => alwaysNoneB c && alwaysNoneB d
  | _, _, _ => true

private theorem pureEval?_eq_none_of_alwaysNoneB :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t),
      alwaysNoneB c = true → ∀ ρ, c.pureEval? ρ = none
  | _, _, .ret _, h, _ => nomatch h
  | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ | _, _, .iter _ _ _, _, _
  | _, _, .findM _ _ _, _, _ | _, _, .anyM _ _ _, _, _ | _, _, .mapM _ _ _, _, _
  | _, _, .consumeFirstM _ _ _ _, _, _ | _, _, .foldM _ _ _ _, _, _ => rfl
  | _, _, .bind c k, h, ρ => by
      dsimp only [Comp.pureEval?]
      rcases Bool.or_eq_true_iff.mp h with hc | hk
      · rw [pureEval?_eq_none_of_alwaysNoneB c hc ρ]; rfl
      · rcases c.pureEval? ρ with _ | x
        · rfl
        · exact pureEval?_eq_none_of_alwaysNoneB k hk (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [Comp.pureEval?]
      split_ifs <;> [exact pureEval?_eq_none_of_alwaysNoneB c hc ρ;
                     exact pureEval?_eq_none_of_alwaysNoneB d hd ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      obtain ⟨hn, hs⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [Comp.pureEval?]
      cases e.eval ρ <;> [exact pureEval?_eq_none_of_alwaysNoneB n hn ρ;
                          exact pureEval?_eq_none_of_alwaysNoneB s hs _]
  | _, _, .caseSum e l r, h, ρ => by
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [Comp.pureEval?]
      cases e.eval ρ <;> [exact pureEval?_eq_none_of_alwaysNoneB l hl _;
                          exact pureEval?_eq_none_of_alwaysNoneB r hr _]

private theorem armSend_kro_le_opk (opk : Bool) (S : Setup) (F : AuthKindFuels) (hKon : 0 < F.K_on)
    (q0 : (authCodec S).Q.denote) :
    190 * F.K_ro ≤ costAtS (armSend S F opk)
      (.cons (0, (0, (_root_.ReductionDsl.bundleV (dummyBu opk), ([], []))))
        (.cons mkStPrin0Val (.cons q0 .nil))) := by
  rcases F with ⟨mOn, mOff, mDh, mSess, _ | k, k1, kro, kcap⟩
  · simp at hKon
  · let x0 : authSendQAtomicTy.denote :=
      (0, (0, (_root_.ReductionDsl.bundleV (dummyBu opk), ([], []))))
    let s0 := mkStPrin0Val.1.1; let sh0 := mkStPrin0Val.2; let core0 := s0.2
    refine le_trans ?_ (shadowBindC_costAtS_ge _ _ x0 mkStPrin0Val (.cons q0 .nil))
    refine le_trans ?_ (liftPrfMk1_costAtS_ge _ _
      (.cons x0 (.cons mkStPrin0Val.1 (.cons mkStPrin0Val.2 (.cons q0 .nil)))))
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ s0 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ x0 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ sh0 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ s0.1 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ core0 rfl)
    refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
    cases opk <;>
    · iterate 6 refine le_trans ?_ (costAtS_let_ge _ _ _)
      refine le_trans ?_ (costAtS_ite_false_ge _ _ _ _ rfl)
      iterate 2 refine le_trans ?_ (costAtS_let_ge _ _ _)
      refine le_trans ?_ (costAtS_ite_false_ge _ _ _ _ rfl)
      iterate 4 refine le_trans ?_ (costAtS_let_ge _ _ _)
      refine le_trans ?_ (costAtS_ite_false_ge _ _ _ _ rfl)
      refine le_trans ?_ (costAtS_ite_false_ge _ _ _ _ rfl)
      refine le_trans ?_ (costAtS_caseOpt_some_ge _ _ _ _ (x := (0, zeroVal _ rfl)) rfl)
      refine le_trans ?_ (costAtS_let_ge _ _ _)
      refine le_trans ?_ (costAtS_bind_none_ge _ _ _
        (pureEval?_eq_none_of_alwaysNoneB _ (by kernel_rfl) _))
      exact compElseFindBCaps_sound _ (List.mem_of_getElem? (i := 0) (by kernel_rfl))

private theorem pureEval?_let {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O₀ Γ a) (k : Comp O₀ I (a :: Γ) b) (ρ : Env Γ) (v : a.denote) (hv : e.eval ρ = v)
    (hk : k.pureEval? (.cons v ρ) = none) : (Comp.bind (.ret e) k).pureEval? ρ = none := by
  subst hv; exact hk

private theorem pureEval?_ite_false {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (b : Expr O₀ Γ .bool) (c d : Comp O₀ I Γ t) (ρ : Env Γ) (hb : b.eval ρ = false)
    (hd : d.pureEval? ρ = none) : (Comp.ite b c d).pureEval? ρ = none := by
  dsimp only [Comp.pureEval?]; rw [hb]; exact hd

private theorem anyB_nil_eval_false {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (K : ℕ) (l : Expr pqAtomicOps Γ (.list t)) (p : Expr pqAtomicOps (t :: Γ) .bool) (ρ : Env Γ)
    (hl : l.eval ρ = []) : (Expr.anyB K l p).eval ρ = false := by
  dsimp only [Expr.eval]; rw [hl]; simp

private theorem armRecv_kro_le_opk (opk : Bool) (S : Setup) (F : AuthKindFuels)
    (q0 : (authCodec S).Q.denote) :
    190 * F.K_ro ≤ costAtS (armRecv S F opk)
      (.cons (0, (0, (0, SignalPqxdh.Costed.preKeyMsgV (dummyMsg opk))))
        (.cons mkSt0Val (.cons q0 .nil))) := by
  let x0 : authRecvQAtomicTy.denote :=
    (0, (0, (0, SignalPqxdh.Costed.preKeyMsgV (dummyMsg opk))))
  let s0 := mkSt0Val.1.1; let sh0 := mkSt0Val.2; let core0 := s0.2; let fhst0 := core0.2.2.2
  refine le_trans ?_ (shadowBindC_costAtS_ge _ _ x0 mkSt0Val (.cons q0 .nil))
  refine le_trans ?_ (liftPrfMk1_costAtS_ge _ _
    (.cons x0 (.cons mkSt0Val.1 (.cons mkSt0Val.2 (.cons q0 .nil)))))
  refine le_trans ?_ (costAtS_let_val_ge _ _ _ s0 rfl)
  refine le_trans ?_ (costAtS_let_val_ge _ _ _ x0 rfl)
  refine le_trans ?_ (costAtS_let_val_ge _ _ _ sh0 rfl)
  refine le_trans ?_ (costAtS_let_val_ge _ _ _ s0.1 rfl)
  refine le_trans ?_ (costAtS_let_val_ge _ _ _ core0 rfl)
  refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  cases opk <;>
  · refine le_trans ?_ (costAtS_let_val_ge _ _ _ core0.1 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ core0.2.1 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ core0.2.2.1 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ fhst0 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ fhst0.2.2.2 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ fhst0.1 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ fhst0.2.1 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ fhst0.2.2.1 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ x0.2.2.2 rfl)
    refine le_trans ?_ (costAtS_let_val_ge _ _ _ 1 rfl)
    refine le_trans ?_ (costAtS_bind_none_ge _ _ _ ?_)
    · exact compElseFindBCaps_sound _ (List.mem_of_getElem? (i := 0) (by kernel_rfl))
    · refine pureEval?_let _ _ _ fhst0.1.1 rfl ?_
      refine pureEval?_ite_false _ _ _ _ rfl ?_
      refine pureEval?_let _ _ _ x0.2.2.2 rfl ?_
      refine pureEval?_let _ _ _ x0.2.2.2.1 rfl ?_
      refine pureEval?_let _ _ _ (0, (0, 0)) rfl ?_
      refine pureEval?_ite_false _ _ _ _ rfl ?_
      refine pureEval?_ite_false _ _ _ _ (anyB_nil_eval_false _ _ _ _ rfl) ?_
      exact pureEval?_eq_none_of_alwaysNoneB _ (by kernel_rfl) _

private theorem kro_le_mk_cOn (S : Setup) (b : QueryBudget) (t : AuthQuery S)
    (hsr : IsSendRecvAuthQ t) (hOnPos : 0 < authKindCounts b 0) :
    190 * (AuthKindFuels.ofBudget S b).K_ro ≤ (canonAuthSplitNums S b).msgk.cOn := by
  let F := AuthKindFuels.ofBudget S b
  have hSp : (canonAuthSplitNums S b).msgk.cOn = (prfMsgKeys1KeyKindProgH_splitCert S b).cOn := rfl
  rw [hSp]
  have hKon : 0 < F.K_on := by
    have hEq : F.K_on = authKindCounts b 0 := by rw [AuthKindFuels.K_on_eq_M_on]; rfl
    omega
  cases t with
  | sendOPK u i _ _ _ =>
      let q' : AuthQuery S := .sendOPK ⟨0, u.pos⟩ ⟨0, i.pos⟩ (dummyBu true) [] []
      refine le_trans ?_ ((prfMsgKeys1KeyKindProgH_splitCert S b).on_le mkStPrin0Val q' rfl)
      have hD : DispatchesToS (prfMsgKeys1KeyKindProgH S b).handle
          (.cons mkStPrin0Val (.cons ((authCodec S).qenc q') .nil)) _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hD]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans (armSend_kro_le_opk true S F hKon ((authCodec S).qenc q'))
        (le_of_eq (compRename_3_costAtS _ (armSend S F true) _ mkStPrin0Val _ _ rfl rfl rfl))
  | sendNoOPK u i _ _ _ =>
      let q' : AuthQuery S := .sendNoOPK ⟨0, u.pos⟩ ⟨0, i.pos⟩ (dummyBu false) [] []
      refine le_trans ?_ ((prfMsgKeys1KeyKindProgH_splitCert S b).on_le mkStPrin0Val q' rfl)
      have hD : DispatchesToS (prfMsgKeys1KeyKindProgH S b).handle
          (.cons mkStPrin0Val (.cons ((authCodec S).qenc q') .nil)) _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hD]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans (armSend_kro_le_opk false S F hKon ((authCodec S).qenc q'))
        (le_of_eq (compRename_3_costAtS _ (armSend S F false) _ mkStPrin0Val _ _ rfl rfl rfl))
  | recvOPK u j o _ =>
      let q' : AuthQuery S := .recvOPK ⟨0, u.pos⟩ ⟨0, j.pos⟩ ⟨0, o.pos⟩ (dummyMsg true)
      refine le_trans ?_ ((prfMsgKeys1KeyKindProgH_splitCert S b).on_le mkSt0Val q' rfl)
      have hD : DispatchesToS (prfMsgKeys1KeyKindProgH S b).handle
          (.cons mkSt0Val (.cons ((authCodec S).qenc q') .nil)) _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hD]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans (armRecv_kro_le_opk true S F ((authCodec S).qenc q'))
        (le_of_eq (compRename_3_costAtS _ (armRecv S F true) _ mkSt0Val _ _ rfl rfl rfl))
  | recvNoOPK u j l _ =>
      let q' : AuthQuery S := .recvNoOPK ⟨0, u.pos⟩ ⟨0, j.pos⟩ ⟨0, l.pos⟩ (dummyMsg false)
      refine le_trans ?_ ((prfMsgKeys1KeyKindProgH_splitCert S b).on_le mkSt0Val q' rfl)
      have hD : DispatchesToS (prfMsgKeys1KeyKindProgH S b).handle
          (.cons mkSt0Val (.cons ((authCodec S).qenc q') .nil)) _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hD]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans (armRecv_kro_le_opk false S F ((authCodec S).qenc q'))
        (le_of_eq (compRename_3_costAtS _ (armRecv S F false) _ mkSt0Val _ _ rfl rfl rfl))
  | _ => nomatch hsr

private theorem k1024_bits_le (x : ℕ) : 1024 * bits x ≤ x + 12288 := by
  have hPow : ∀ k : ℕ, 1024 * (k + 1) ≤ 2 ^ k + 12288 := fun k => by
    induction k with
    | zero => decide
    | succ k ih =>
        rcases Nat.lt_or_ge k 10 with hk | hk
        · interval_cases k <;> decide
        · have h10 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
          rw [Nat.pow_succ]; omega
  unfold bits
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [Nat.log_zero_right]
  · have h1 := Nat.pow_log_le_self 2 hx.ne'; have h2 := hPow (Nat.log 2 x); omega

private theorem recvPolySmall_eval_le {p : FuelPoly} (hp : RecvPolySmall p = true)
    (S : Setup) (b : QueryBudget) {Lq : ℕ} (hL : Lq ≤ 116508)
    (hKroCOn : 190 * (AuthKindFuels.ofBudget S b).K_ro ≤ (canonAuthSplitNums S b).msgk.cOn) :
    p.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq ≤
      min (4000000000 * (b.q_total + 1) + 5800000000)
        (8800 * (canonAuthSplitNums S b).msgk.cOn +
          4000000000 * (authKindCounts b 0 + 1) + 5800000000) := by
  dsimp only [RecvPolySmall] at hp; rw [decide_eq_true_eq] at hp
  obtain ⟨hcL, hOnDh, hOn2, hDh2, hRo, hH, hHL⟩ := hp
  have hK0 : authKindCounts b 0 = (AuthKindFuels.ofBudget S b).K_on := by
    rw [AuthKindFuels.K_on_eq_M_on]; rfl
  rw [hK0]
  have hMdh : (AuthKindFuels.ofBudget S b).M_dh ≤ (AuthKindFuels.ofBudget S b).K_on := by
    dsimp only [AuthKindFuels.ofBudget]; omega
  have hKon := AuthKindFuels.K_on_le_q_total S b
  have hKro := AuthKindFuels.K_ro_le_q_total S b
  have hKcap : (AuthKindFuels.ofBudget S b).K_cap ≤
      (AuthKindFuels.ofBudget S b).K_ro + 2 * (AuthKindFuels.ofBudget S b).K_on + 1 := by
    dsimp only [AuthKindFuels.ofBudget]; omega
  have h1024 := k1024_bits_le (AuthKindFuels.ofBudget S b).K_cap
  have hAvl : avlHeightCap (AuthKindFuels.ofBudget S b).K_cap =
      2 * bits (AuthKindFuels.ofBudget S b).K_cap := rfl
  simp only [FuelPoly.eval, hOn2, hDh2, hAvl, Nat.zero_mul, Nat.add_zero]
  generalize (AuthKindFuels.ofBudget S b).K_on = kon at hMdh hKon hKcap ⊢
  generalize (AuthKindFuels.ofBudget S b).M_dh = mdh at hMdh ⊢
  generalize (AuthKindFuels.ofBudget S b).K_ro = kro at hKro hKcap hKroCOn ⊢
  generalize bits (AuthKindFuels.ofBudget S b).K_cap = bk at h1024 ⊢
  generalize (AuthKindFuels.ofBudget S b).K_cap = kcap at hKcap h1024
  generalize (canonAuthSplitNums S b).msgk.cOn = cOn at hKroCOn ⊢
  have hpL : p.c + p.kL * Lq ≤ 7000000000 := by
    have := Nat.mul_le_mul_left p.kL hL; omega
  have hpOn : p.kOn * kon + p.kDh * mdh + p.kOnL * (kon * Lq) + p.kDhL * (mdh * Lq) ≤
      3950000000 * kon := by
    have h1 := Nat.mul_le_mul_left p.kDh hMdh
    have h2 : p.kOnL * (kon * Lq) ≤ (p.kOnL * 116508) * kon := by
      rw [← Nat.mul_assoc, Nat.mul_comm p.kOnL kon, Nat.mul_assoc, Nat.mul_comm kon]
      exact Nat.mul_le_mul_right kon (Nat.mul_le_mul_left p.kOnL hL)
    have h3 : p.kDhL * (mdh * Lq) ≤ (p.kDhL * 116508) * kon := by
      have hm1 := Nat.mul_le_mul_left p.kDhL (Nat.mul_le_mul hMdh hL)
      have hm2 : p.kDhL * (kon * 116508) = (p.kDhL * 116508) * kon := by ring
      omega
    have h4 := Nat.mul_le_mul_right kon (show p.kOn + p.kDh + p.kOnL * 116508 + p.kDhL * 116508 ≤
      3950000000 by omega)
    have h5 : p.kOn * kon + p.kDh * kon + (p.kOnL * 116508) * kon + (p.kDhL * 116508) * kon =
        (p.kOn + p.kDh + p.kOnL * 116508 + p.kDhL * 116508) * kon := by ring
    omega
  have hpRo := Nat.mul_le_mul_right kro hRo
  have hpH : p.kH * (2 * bk) + p.kHL * (2 * bk * Lq) ≤ 128000000 * bk := by
    have h1 := Nat.mul_le_mul_right (2 * bk) hH
    have h2 : p.kHL * (2 * bk * Lq) = (p.kHL * Lq) * (2 * bk) := by ring
    have h3 := Nat.mul_le_mul_right (2 * bk) (Nat.mul_le_mul hHL hL)
    omega
  refine le_min ?_ ?_ <;> omega

private theorem mkRecvArmBound_holds : MkRecvArmBound :=
  mkRecvArmBound_of_certs recvPolyT recvPolyF (by decide) recvPolyF_small
    armRecv_caps armRecv_cert_true armRecv_cert_false

theorem canonAuMk_handle_exactX_on_le_cOn
    (S : Setup) (b : QueryBudget) (n : ℕ) {w : ℕ} (hw : 64 ≤ w) (hw2 : w ≤ 192)
    {Lq : ℕ} {s : MkStTy.denote} (t : AuthQuery S)
    (hk : (authGame S).kind t = 0) (hOnPos : 0 < authKindCounts b 0)
    (hs : MkDynStInv Lq s) (hq : ((authGame S).encQ t).length / 9 ≤ Lq) (hL : Lq ≤ 116508) :
    exactX (auMkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatPrfMkG w (ge6_of_ge64 hw) authAnsCap)
        (canonAuMkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
        (8800 * (canonAuthSplitNums S b).msgk.cOn + 4000000000 * (authKindCounts b 0 + 1) +
          5800000000 + 150 * (n + 1)) := by
  obtain ⟨rT, rF, hST, hSF, hBnd⟩ := canonAuMk_handle_exactX_le_kindOn_of_mkRecv mkRecvArmBound_holds
  have h0 := hBnd S b hw hw2 t hk hs hq
  by_cases hsr : IsSendRecvAuthQ t
  · simp only [hsr, ↓reduceIte] at h0
    have hKro := kro_le_mk_cOn S b t hsr hOnPos
    have hm := h0.trans (max_le (recvPolySmall_eval_le sendPoly_recvPolySmall S b hL hKro)
      (max_le (recvPolySmall_eval_le hST S b hL hKro) (recvPolySmall_eval_le hSF S b hL hKro)))
    exact le_min ((hm.trans (Nat.min_le_left _ _)).trans (Nat.le_add_right _ _))
      ((hm.trans (Nat.min_le_right _ _)).trans (Nat.le_add_right _ _))
  · simp only [hsr, ↓reduceIte, FuelPoly.eval, basePoly, Nat.zero_mul, Nat.add_zero] at h0
    have hm := h0.trans (show 78515794 + 441 * Lq ≤ 5800000000 by omega)
    exact le_min (by omega) (by omega)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSimBase
