/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Size

/-!
# Cost, Query, Size, Block, and Per-Kind Bounds for `aeadCpaM5_1KeyKindProg`

Proves all syntactic two-stage `Auth1KeyCostedReductionBounds` obligations for the Audit M5
`AeadIndCpa` reduction `aeadCpaM5_1KeyKindProg`:
- `aeadCpaM5_1KeyKindProg_size_le`,
- `aeadCpaM5_1KeyKindProg_totalCost_le_stepCostBudget`,
- `aeadCpaM5_1KeyKindProg_q_prim`,
- `aeadCpaM5_1KeyKindProg_blocks` (`GRed2BlockBounded`),
- `aeadCpaM5_1KeyKindProg_costByKind` (`CostBoundedByKind`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost

open OracleSpec
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface PTag PSamp B)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetSplit primQueryBudget GRed2BlockBounded
  authQueryKind authKindCounts authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface TwoStageCostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers_sizeHonest PB bits reductionSizeBudget)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (
  twoStageCostBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy exprLitSize compLitSize pqOpLitSize tlAuthPrim aiAuthPrim
  tlAuthPrim_primW tlAuthPrim_sizeLe
  bits_le_bits_stepCostBudget
  gred2BlockBounded_atomic_of_totalCost_le
  one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost
  sampR64W r64W samplerZeroQueryWeight_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE aNoneAtomicE
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_v1_costAt_kind0_le dispatchAuthQ_v1_costAt_kind1_le
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le
  avl_split_budget_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (
  ofBudget_bits_K_cap_le ofBudget_M_dh_le_M_on)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV eLet eCaseOpt
  litB bytesBeq natEq natLt isSomeE sameSaltKeyE firstMsgADE widenB
  samplePrim queryPrim primW primWS
  sendQTy recvQTy
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
  asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
  asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
  asRoCache asRootRoCache asAdvKeys stMk stUpd
  ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsMk ahsUpd
  emptyAuthStE emptyAuthHybridStE aNone hkdfRoC rootRoC
  bits_0 authMaxMsgLen_val authMaxWireLen_val
  cost_litB cost_bytesBeq cost_samplePrim cost_queryPrim cost_letC
  firstMsgADE_cost sameSaltKeyE_cost hkdfRoC_cost rootRoC_cost queries_letC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Hyb m5Irc m5Mkc m5Base m5Upd m5SetBase
  emptyAuthM5StateE dummyMsgKeysE iasAd iasAeadCt iasMsgPlain iasMsgPlainWire
  preparedM5SendTy pmsUEntry pmsIsFresh pmsIsIdeal pmsFlags pmsBundle pmsM01 pmsKeys7
  pmsEphAPk pmsSpqrCoins pmsDrKey pmsRkCk pmsCk1_0 pmsMsgPlain
  m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  preparedM5RecvTy pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr pmrMatched? pmrSameEph pmrHstDec pmrTag
  prepareAuthM5RecvKC finishAuthM5RecvKC evalIdealRootCacheKC finishRecvG3_7TailKC
  finalizeAuthM5ClosedKC
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  liftM5Comp1_cost_two_mul_le liftM5Comp1_size_le liftM5Comp1_queries_le
  roM5ShadowArmC_queries_zero roM5ShadowArmC_cost_le roM5ShadowArmC_size_le
  roRootM5ShadowArmC_queries_zero roRootM5ShadowArmC_cost_le roRootM5ShadowArmC_size_le
  syncM5ShadowRespC_queries_zero syncM5ShadowRespC_cost_le syncM5ShadowRespC_size_le
  m5InitPrin1KeyB_cost_le m5InitPrin1KeyB_r64_eq m5InitPrin1KeyB_prim_le m5InitPrin1KeyB_size_le
  m5CorruptB_cost_le m5CorruptB_r64_eq m5CorruptB_prim_eq m5CorruptB_size_le
  m5GenSpkB_cost_le m5GenSpkB_r64_le m5GenSpkB_prim_le m5GenSpkB_size_le
  m5GenOpkB_cost_le m5GenOpkB_r64_eq m5GenOpkB_prim_le m5GenOpkB_size_le
  m5RegisterB_cost_le m5RegisterB_r64_eq m5RegisterB_prim_le m5RegisterB_size_le
  m5PersistPreparedSendE_cost m5PersistPreparedSendE_size_le
  finishAuthM5SendNoPE_cost finishAuthM5SendNoPE_size_le
  prepareAuthM5SendKC_cost_le prepareAuthM5SendKC_r64_eq prepareAuthM5SendKC_prim_le
  prepareAuthM5SendKC_size_le
  prepareAuthM5RecvKC_cost_le prepareAuthM5RecvKC_r64_eq prepareAuthM5RecvKC_prim_le
  prepareAuthM5RecvKC_size_le
  finishAuthM5RecvKC_cost_le finishAuthM5RecvKC_r64_eq finishAuthM5RecvKC_prim_le
  finishAuthM5RecvKC_size_le
  evalIdealRootCacheKC_cost_le evalIdealRootCacheKC_r64_eq evalIdealRootCacheKC_prim_eq
  evalIdealRootCacheKC_size_le
  finishRecvG3_7TailKC_cost_le finishRecvG3_7TailKC_r64_eq finishRecvG3_7TailKC_prim_le
  finishRecvG3_7TailKC_size_le
  finalizeAuthM5ClosedKC_cost_le finalizeAuthM5ClosedKC_r64_eq finalizeAuthM5ClosedKC_prim_le
  finalizeAuthM5ClosedKC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  m5CpaMetaTy m5CpaShadowStTy m5CpaPayloadTy m5CpaPayloadAtomTy m5CpaChOutAtomTy
  m5CpaResLegTy m5CpaPreLegTy m5CpaPreAtomTy
  cmIdx cmSendCount cmSecb cmIncSend m5CpaEraseEventsE m5GetDBytesE
  m5CpaSampleCkKC evalRecvScheduleForcedNoneKC m5CpaRecvKC m5CpaRecvClosedKC
  m5CpaFinishNormalSendKC m5CpaFinishPreSendKC m5CpaSendPreKC m5CpaSendPostKC
  m5CpaSendPreClosedKC m5CpaSendPostClosedKC
  m5CpaInitLegC m5CpaChDoneLegC m5CpaResumeLegC
  cpaM5WrapInl cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC cpaM5RecvArmC
  cpaM5SendPreArmC cpaM5SendPostArmC
  cpaM5KindInitC cpaM5KindHandlePreC cpaM5KindChDoneC cpaM5KindResumeC
  cpaM5KindHandlePostC cpaM5KindFinishC aeadCpaM5_1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaFix (
  aeadCpaM5_1KeyKindProg_fix)

/-! ## Section 1: Small Local Arithmetic & `pqxdhOps` Helpers -/

@[local simp] private theorem v_cost {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) {h : Ext Γ₁ Δ} :
    (@v Γ₁ Δ t h x).cost = 1 := rfl
@[local simp] private theorem v_size {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) {h : Ext Γ₁ Δ} :
    (@v Γ₁ Δ t h x).size = 1 := rfl
@[local simp] private theorem v_litSize {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) {h : Ext Γ₁ Δ} :
    exprLitSize (@v Γ₁ Δ t h x) = 0 := rfl

@[local simp] private theorem samplePrim_r64_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries (fun _ => 0) (sampR64W rfl) = r64W s := rfl
@[local simp] private theorem queryPrim_r64_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries (fun _ => 0) (sampR64W rfl) = 0 := rfl
@[local simp] private theorem samplePrim_prim_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl
@[local simp] private theorem queryPrim_prim_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries primW primWS = 1 := rfl

@[local simp] private theorem hkdfRoC_r64_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq, r64W]

@[local simp] private theorem rootRoC_r64_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq, r64W]

@[local simp] private theorem hkdfRoC_prim_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries primW primWS = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq]

@[local simp] private theorem rootRoC_prim_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries primW primWS = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq]

private theorem sampR64W_tlAuthPrim (s : PSamp) :
    sampR64W tlAuthPrim.hsmp s = r64W s := by
  cases s <;> rfl

/-! ### Structural Zero-`simp` Combinators (Preventing Kernel AST Unfolding) -/

private theorem opk_cond_cost_le (opk : Bool) {Γ : List PT} (e : Expr pqxdhOps Γ .bool) :
    (if opk then Expr.not e else e).cost ≤ e.cost + 1 := by
  cases opk <;> simp [Expr.cost]

private theorem opk_cond_size_le (opk : Bool) {Γ : List PT} (e : Expr pqxdhOps Γ .bool) :
    (if opk then Expr.not e else e).size ≤ e.size + 1 := by
  cases opk <;> simp [Expr.size]

private theorem opk_cond_litSize_eq (opk : Bool) {Γ : List PT} (e : Expr pqxdhOps Γ .bool) :
    exprLitSize (if opk then Expr.not e else e) = exprLitSize e := by
  cases opk <;> rfl

private theorem and_le_trans {a b c d b' d' : ℕ} (h : a ≤ b ∧ c ≤ d) (h1 : b ≤ b') (h2 : d ≤ d') :
    a ≤ b' ∧ c ≤ d' := ⟨h.1.trans h1, h.2.trans h2⟩

private theorem comp_letV_cost_le {Γ : List PT} {a b : PT}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {Be Bk : ℕ} (he : e.cost ≤ Be) (hk : (k .zero).cost ≤ Bk) :
    (letV e k).cost ≤ Be + Bk + 2 := by
  unfold letV _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC
  simp only [Comp.cost]; omega

private theorem comp_bind_cost_le {Γ : List PT} {a b : PT}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {Bc Bk : ℕ} (hc : c.cost ≤ Bc) (hk : (k .zero).cost ≤ Bk) :
    (bindV c k).cost ≤ Bc + Bk + 1 := by
  change c.cost + (k .zero).cost + 1 ≤ Bc + Bk + 1; omega

private theorem comp_ite_cost_le {Γ : List PT} {a : PT}
    {e : Expr pqxdhOps Γ .bool} {t f : Comp pqxdhOps pqPrimIface Γ a}
    {Be Bt Bf : ℕ} (he : e.cost ≤ Be) (ht : t.cost ≤ Bt) (hf : f.cost ≤ Bf) :
    (Comp.ite e t f).cost ≤ Be + max Bt Bf + 1 := by
  change e.cost + max t.cost f.cost + 1 ≤ Be + max Bt Bf + 1; omega

private theorem comp_caseOpt_cost_le {Γ : List PT} {a b : PT}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps pqPrimIface Γ b}
    {s : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {Be Bn Bs : ℕ} (he : e.cost ≤ Be) (hn : n.cost ≤ Bn) (hs : (s .zero).cost ≤ Bs) :
    (caseOptV e n s).cost ≤ Be + max Bn Bs + 1 := by
  change e.cost + max n.cost (s .zero).cost + 1 ≤ Be + max Bn Bs + 1; omega

private theorem comp_letV_size_le {Γ : List PT} {a b : PT}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {Be Bk Le Lk : ℕ} (he : e.size ≤ Be ∧ exprLitSize e ≤ Le)
    (hk : (k .zero).size ≤ Bk ∧ compLitSize (k .zero) ≤ Lk) :
    (letV e k).size ≤ Be + Bk + 2 ∧ compLitSize (letV e k) ≤ Le + Lk := by
  unfold letV _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC
  simp only [Comp.size, compLitSize]; omega

private theorem comp_bind_size_le {Γ : List PT} {a b : PT}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {Bc Bk Lc Lk : ℕ} (hc : c.size ≤ Bc ∧ compLitSize c ≤ Lc)
    (hk : (k .zero).size ≤ Bk ∧ compLitSize (k .zero) ≤ Lk) :
    (bindV c k).size ≤ Bc + Bk + 1 ∧ compLitSize (bindV c k) ≤ Lc + Lk := by
  change c.size + (k .zero).size + 1 ≤ Bc + Bk + 1 ∧
    compLitSize c + compLitSize (k .zero) ≤ Lc + Lk; omega

private theorem comp_ite_size_le {Γ : List PT} {a : PT}
    {e : Expr pqxdhOps Γ .bool} {t f : Comp pqxdhOps pqPrimIface Γ a}
    {Be Bt Bf Le Lt Lf : ℕ} (he : e.size ≤ Be ∧ exprLitSize e ≤ Le)
    (ht : t.size ≤ Bt ∧ compLitSize t ≤ Lt) (hf : f.size ≤ Bf ∧ compLitSize f ≤ Lf) :
    (Comp.ite e t f).size ≤ Be + Bt + Bf + 1 ∧ compLitSize (Comp.ite e t f) ≤ Le + Lt + Lf := by
  change e.size + t.size + f.size + 1 ≤ Be + Bt + Bf + 1 ∧
    exprLitSize e + compLitSize t + compLitSize f ≤ Le + Lt + Lf; omega

private theorem comp_caseOpt_size_le {Γ : List PT} {a b : PT}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps pqPrimIface Γ b}
    {s : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {Be Bn Bs Le Ln Ls : ℕ} (he : e.size ≤ Be ∧ exprLitSize e ≤ Le)
    (hn : n.size ≤ Bn ∧ compLitSize n ≤ Ln)
    (hs : (s .zero).size ≤ Bs ∧ compLitSize (s .zero) ≤ Ls) :
    (caseOptV e n s).size ≤ Be + Bn + Bs + 1 ∧ compLitSize (caseOptV e n s) ≤ Le + Ln + Ls := by
  change e.size + n.size + (s .zero).size + 1 ≤ Be + Bn + Bs + 1 ∧
    exprLitSize e + compLitSize n + compLitSize (s .zero) ≤ Le + Ln + Ls; omega

private theorem comp_letV_queries_le {Γ : List PT} {a b : PT}
    {wq : pqPrimIface.Tag → ℕ} {ws : PSamp → ℕ}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {Bk : ℕ}
    (hk : (k .zero).queries wq ws ≤ Bk) :
    (letV e k).queries wq ws ≤ Bk := by
  unfold letV _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC
  simp only [Comp.queries]; omega

private theorem comp_bind_queries_le {Γ : List PT} {a b : PT}
    {wq : pqPrimIface.Tag → ℕ} {ws : PSamp → ℕ}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {Bc Bk : ℕ} (hc : c.queries wq ws ≤ Bc) (hk : (k .zero).queries wq ws ≤ Bk) :
    (bindV c k).queries wq ws ≤ Bc + Bk := by
  change c.queries wq ws + (k .zero).queries wq ws ≤ Bc + Bk; omega

private theorem comp_ite_queries_le {Γ : List PT} {a : PT}
    {wq : pqPrimIface.Tag → ℕ} {ws : PSamp → ℕ}
    {e : Expr pqxdhOps Γ .bool} {t f : Comp pqxdhOps pqPrimIface Γ a} {Bt Bf : ℕ}
    (ht : t.queries wq ws ≤ Bt) (hf : f.queries wq ws ≤ Bf) :
    (Comp.ite e t f).queries wq ws ≤ max Bt Bf := by
  change max (t.queries wq ws) (f.queries wq ws) ≤ max Bt Bf; omega

private theorem comp_caseOpt_queries_le {Γ : List PT} {a b : PT}
    {wq : pqPrimIface.Tag → ℕ} {ws : PSamp → ℕ}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps pqPrimIface Γ b}
    {s : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {Bn Bs : ℕ}
    (hn : n.queries wq ws ≤ Bn) (hs : (s .zero).queries wq ws ≤ Bs) :
    (caseOptV e n s).queries wq ws ≤ max Bn Bs := by
  change max (n.queries wq ws) ((s .zero).queries wq ws) ≤ max Bn Bs; omega

private theorem acomp_bind_cost_le {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a}
    {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    {Bc Bk : ℕ} (hc : c.cost ≤ Bc) (hk : k.cost ≤ Bk) :
    (Comp.bind c k).cost ≤ Bc + Bk + 1 := by
  change c.cost + k.cost + 1 ≤ Bc + Bk + 1; omega

private theorem acomp_caseSum_cost_le {Γ : List (Ty pqAtomicSig)} {a b r : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)}
    {l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) r}
    {rr : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) r}
    {Be Bl Br : ℕ} (he : e.cost ≤ Be) (hl : l.cost ≤ Bl) (hr : rr.cost ≤ Br) :
    (Comp.caseSum e l rr).cost ≤ Be + max Bl Br + 1 := by
  change e.cost + max l.cost rr.cost + 1 ≤ Be + max Bl Br + 1; omega

private theorem acomp_bind_size_le {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a}
    {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    {Bc Bk : ℕ} (hc : c.size ≤ Bc) (hk : k.size ≤ Bk) :
    (Comp.bind c k).size ≤ Bc + Bk + 1 := by
  change c.size + k.size + 1 ≤ Bc + Bk + 1; omega

private theorem acomp_caseSum_size_le {Γ : List (Ty pqAtomicSig)} {a b r : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)}
    {l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) r}
    {rr : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) r}
    {Be Bl Br : ℕ} (he : e.size ≤ Be) (hl : l.size ≤ Bl) (hr : rr.size ≤ Br) :
    (Comp.caseSum e l rr).size ≤ Be + Bl + Br + 1 := by
  change e.size + l.size + rr.size + 1 ≤ Be + Bl + Br + 1; omega

private theorem acomp_bind_queries_le {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a}
    {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    {Bc Bk : ℕ}
    (hc : c.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Bc)
    (hk : k.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Bk) :
    (Comp.bind c k).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Bc + Bk := by
  change c.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight +
    k.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Bc + Bk; omega

private theorem acomp_caseSum_queries_le {Γ : List (Ty pqAtomicSig)} {a b r : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)}
    {l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) r}
    {rr : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) r}
    {Bl Br : ℕ}
    (hl : l.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Bl)
    (hr : rr.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Br) :
    (Comp.caseSum e l rr).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ max Bl Br := by
  change max (l.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
    (rr.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) ≤ max Bl Br; omega

private theorem liftM5Comp1_authPrim_cost_le {a r : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a))
    {C R E B : ℕ} (hc : c.cost ≤ C) (hr : c.queries (fun _ => 0) (sampR64W rfl) ≤ R)
    (he : e.cost ≤ E) (hB : 2 * E + 3 * C + 78 * R + 6 ≤ 2 * B) :
    (AuthM5KBase.liftM5Comp1 tlAuthPrim c e :
      Comp pqAtomicOps pqAuthPrimIface Γ (embedTy r)).cost ≤ B := by
  have hl := liftM5Comp1_cost_two_mul_le tlAuthPrim c e
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp] at hl
  omega

private theorem liftM5Comp1_authPrim_size_le {a r : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a))
    {Z L E B : ℕ} (hz : c.size ≤ Z ∧ compLitSize c ≤ L) (he : e.size ≤ E)
    (hB : E + 10 * Z + L + 20 ≤ B) :
    (AuthM5KBase.liftM5Comp1 tlAuthPrim c e :
      Comp pqAtomicOps pqAuthPrimIface Γ (embedTy r)).size ≤ B := by
  have hl := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe c e
  omega

private theorem liftM5Comp1_authPrim_queries_le {a r : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a))
    {Q : ℕ} (hq : c.queries primW primWS ≤ Q) :
    (AuthM5KBase.liftM5Comp1 tlAuthPrim c e :
      Comp pqAtomicOps pqAuthPrimIface Γ (embedTy r)).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  rw [samplerZeroQueryWeight_eq]
  exact le_trans (liftM5Comp1_queries_le tlAuthPrim primW primWS
    authPrimIfacePrimQueryWeight tlAuthPrim_primW c e) hq

private theorem syncM5ShadowRespC_authPrim_queries_le {Γ : List (Ty pqAtomicSig)} (cap : ℕ)
    (rsmE : Expr pqAtomicOps Γ (embedTy RSM5))
    (roAvlE : Expr pqAtomicOps Γ roBothAvlTy) :
    (AuthM5KBase.syncM5ShadowRespC (I := pqAuthPrimIface) cap rsmE roAvlE).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ 0 := by
  rw [samplerZeroQueryWeight_eq, syncM5ShadowRespC_queries_zero]

private theorem bits_1_eq : bits 1 = 1 := by decide

private theorem emptyRoBothAvlE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).cost ≤ 500 := by
  change (emptyRoBothAvlE (Γ := [])).cost ≤ 500; decide

private theorem emptyRoBothAvlE_size_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).size ≤ 500 := by
  change (emptyRoBothAvlE (Γ := [])).size ≤ 500; decide

private theorem pqxdhOps_opSize_inl (op : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp op) = 0 := rfl

private theorem iasMsgPlainWire_cost_eq {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :
    (iasMsgPlainWire s).cost = s.cost + 8206 := by
  have hOp : pqxdhOps.cost (Sum.inl (.widen authMaxMsgLen 4096)) = 8192 := by
    change authMaxMsgLen.val + (4096 : ℕ+).val = 8192
    rw [authMaxMsgLen_val, PNat.val_ofNat]
  have hP : (iasMsgPlain s).cost = s.cost + 14 := by
    simp only [iasMsgPlain, Expr.cost]
  calc (iasMsgPlainWire s).cost
    _ = (iasMsgPlain s).cost + pqxdhOps.cost (Sum.inl (.widen authMaxMsgLen 4096)) := rfl
    _ = (s.cost + 14) + 8192 := congrArg₂ HAdd.hAdd hP hOp
    _ = s.cost + 8206 := by omega

private theorem iasMsgPlainWire_size {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :
    (iasMsgPlainWire s).size ≤ s.size + 25 ∧
    exprLitSize (iasMsgPlainWire s) = exprLitSize s := by
  simp only [iasMsgPlainWire, iasMsgPlain, widenB, Expr.size, exprLitSize,
    pqOpLitSize, pqxdhOps, _root_.ReductionDsl.Ops.sum, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
    Sum.elim_inl]
  omega

theorem ofBudget_cpa_size_bits (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧
      bits (min b.q_total S.N_send_tot) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧
      bits (avlHeightCap F.K_cap) ≤ B := by
  dsimp only
  have hq : bits b.q_total ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by omega)
  have hkon : bits (AuthKindFuels.ofBudget S b).K_on ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (AuthKindFuels.K_on_le_q_total S b)).trans hq
  have hkro : bits (AuthKindFuels.ofBudget S b).K_ro ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (AuthKindFuels.K_ro_le_q_total S b)).trans hq
  have hsend : bits (min b.q_total S.N_send_tot) ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)).trans hq
  have hmdh : bits (min (AuthKindFuels.ofBudget S b).K_on S.N_dh) ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)).trans hkon
  have havl : bits (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) ≤
      bits (stepCostBudget S b) := by
    have h1 : 65536 * (b.q_total + 1) ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) :=
      Nat.le_mul_of_pos_right (2 ^ 16 * (b.q_total + 1)) (Nat.succ_pos b.q_total)
    have h2 : 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) ≤ stepCostBudget S b := by
      refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
        _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
      exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have hbk := ofBudget_bits_K_cap_le S b
    apply _root_.ReductionDsl.bits_mono
    unfold avlHeightCap; omega
  exact ⟨hkon, hkro, hsend, hmdh, havl⟩

/-! ## Section 2: `pqxdhOps` Subroutines (Cost, `.random64`, Prim Queries, Size, LitSize) -/

theorem m5CpaEraseEventsE_cost {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    (m5CpaEraseEventsE m).cost ≤ m.cost + 400 := by
  simp only [m5CpaEraseEventsE, m5SetBase, m5Base, m5Hyb, m5Upd, m5Irc, m5Mkc,
    ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asRoCache, asRootRoCache, asAdvKeys, eLet, v_cost, Expr.cost]
  omega

theorem m5CpaEraseEventsE_size_le {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    (m5CpaEraseEventsE m).size ≤ m.size + 320 ∧
    exprLitSize (m5CpaEraseEventsE m) = exprLitSize m := by
  simp [m5CpaEraseEventsE, m5SetBase, m5Base, m5Hyb, m5Upd, m5Irc, m5Mkc,
    ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asRoCache, asRootRoCache, asAdvKeys, eLet, Expr.size, exprLitSize, v]

theorem m5GetDBytesE_cost {w : ℕ+} {Γ : List PT} (o : Expr pqxdhOps Γ (.opt (B w))) :
    (m5GetDBytesE o).cost ≤ o.cost + w.val + 10 := by
  simp only [m5GetDBytesE, eCaseOpt, cost_litB, List.length_nil, v_cost, Expr.cost]
  omega

theorem m5GetDBytesE_size_le {w : ℕ+} {Γ : List PT} (o : Expr pqxdhOps Γ (.opt (B w))) :
    (m5GetDBytesE o).size ≤ o.size + 10 ∧
    exprLitSize (m5GetDBytesE o) ≤ exprLitSize o + 10 := by
  simp only [m5GetDBytesE, eCaseOpt, litB, Expr.size, exprLitSize, pqOpLitSize,
    pqxdhOps_opSize_inl, List.length_nil, v_size, v_litSize]
  omega

theorem dummyMsgKeysE_cost {Γ : List PT} :
    (dummyMsgKeysE (Γ := Γ)).cost ≤ 100 := by
  simp only [dummyMsgKeysE, cost_litB, List.length_nil, Expr.cost, PNat.val_ofNat]; omega

theorem dummyMsgKeysE_size_le {Γ : List PT} :
    (dummyMsgKeysE (Γ := Γ)).size ≤ 20 ∧
    exprLitSize (dummyMsgKeysE (Γ := Γ)) ≤ 10 := by
  simp only [dummyMsgKeysE, litB, Expr.size, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    List.length_nil]
  omega

theorem m5CpaSampleCkKC_cost_le {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32)) :
    (m5CpaSampleCkKC isIdeal ck1_0).cost ≤ isIdeal.cost + ck1_0.cost + 200 := by
  simp only [m5CpaSampleCkKC, letV, bindV, cost_letC, cost_samplePrim, cost_queryPrim,
    PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat]
  omega

theorem m5CpaSampleCkKC_r64_eq {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32)) :
    (m5CpaSampleCkKC isIdeal ck1_0).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [m5CpaSampleCkKC, letV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq,
    queryPrim_r64_eq, r64W]

theorem m5CpaSampleCkKC_prim_le {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32)) :
    (m5CpaSampleCkKC isIdeal ck1_0).queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  change (m5CpaSampleCkKC isIdeal ck1_0).queries primW primWS ≤ 2
  simp [m5CpaSampleCkKC, letV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq,
    queryPrim_prim_eq]

theorem m5CpaSampleCkKC_size_le {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32)) :
    (m5CpaSampleCkKC isIdeal ck1_0).size ≤ isIdeal.size + ck1_0.size + 40 ∧
    compLitSize (m5CpaSampleCkKC isIdeal ck1_0) = exprLitSize isIdeal + exprLitSize ck1_0 := by
  simp [m5CpaSampleCkKC, letV, bindV, samplePrim, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, v]

theorem evalRecvScheduleForcedNoneKC_cost_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).cost ≤
      53000 + K_on * 160 + K_ro * 550 := by
  let Δst : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy :: Δ
  let Δro : List PT :=
    .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy ::
    Δst
  let Δrr : List PT :=
    .prod (.prod (B 32) (B 32)) _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy ::
    Δro
  let Δc : List PT := B 32 :: Δrr
  let Δt : List PT := B 32 :: Δc
  have hTail := finishRecvG3_7TailKC_cost_le (Γ := Δt)
    (.fst (v (.zero : Var Δro _)))
    (.fst (.fst (v (.zero : Var Δrr _))))
    (v (.zero : Var Δc _))
    (v (.zero : Var Δt _))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
    (.snd (v (.zero : Var Δro _))) (.snd (v (.zero : Var Δrr _)))
    (m5Irc (v mst)) (m5Mkc (v mst))
  have hIrc := evalIdealRootCacheKC_cost_le K_on
    (Γ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy :: Δst)
    (m5Irc (v mst))
    (iasSid (v (.zero : Var (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy :: Δst) _)))
    (pmrDhR (v p))
  unfold evalRecvScheduleForcedNoneKC
  simp only [letV, bindV, caseOptV, cost_letC, Comp.cost, Expr.cost,
    hkdfRoC_cost, rootRoC_cost, cost_queryPrim, cost_bytesBeq, sameSaltKeyE_cost,
    iasMsgPlainWire_cost_eq, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrIsUncorr, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1, iasAd, iasAeadCt,
    asRoCache, asRootRoCache, m5Irc, m5Mkc, v_cost, PNat.val_ofNat, authMaxWireLen_val]
    at hTail hIrc ⊢
  omega

theorem evalRecvScheduleForcedNoneKC_r64_eq (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [evalRecvScheduleForcedNoneKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    hkdfRoC_r64_eq, rootRoC_r64_eq, evalIdealRootCacheKC_r64_eq, finishRecvG3_7TailKC_r64_eq,
    queryPrim_r64_eq]

theorem evalRecvScheduleForcedNoneKC_prim_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 5 := by
  change (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).queries primW primWS ≤ 5
  let Δst : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy :: Δ
  let Δro : List PT :=
    .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy ::
    Δst
  let Δrr : List PT :=
    .prod (.prod (B 32) (B 32)) _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy ::
    Δro
  let Δc : List PT := B 32 :: Δrr
  let Δt : List PT := B 32 :: Δc
  have hT := finishRecvG3_7TailKC_prim_le (Γ := Δt)
    (.fst (v (.zero : Var Δro _)))
    (.fst (.fst (v (.zero : Var Δrr _))))
    (v (.zero : Var Δc _))
    (v (.zero : Var Δt _))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
    (.snd (v (.zero : Var Δro _))) (.snd (v (.zero : Var Δrr _)))
    (m5Irc (v mst)) (m5Mkc (v mst))
  simp only [evalRecvScheduleForcedNoneKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    hkdfRoC_prim_eq, rootRoC_prim_eq, evalIdealRootCacheKC_prim_eq, queryPrim_prim_eq] at hT ⊢
  omega

private theorem sameSaltKeyE_size_le {Γ : List PT}
    (a b : Expr pqxdhOps Γ (.opt (B 32))) :
    (sameSaltKeyE a b).size ≤ a.size + b.size + 180 ∧
    exprLitSize (sameSaltKeyE a b) ≤ exprLitSize a + exprLitSize b + 128 := by
  simp only [sameSaltKeyE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    eCaseOpt, bytesBeq, litB, Expr.size, exprLitSize, pqOpLitSize,
    pqxdhOps_opSize_inl, List.length_replicate, v]
  omega

private theorem hkdfRoC_size_le (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).size ≤ sec.size + 100 + bits K ∧
    compLitSize (hkdfRoC K st sec) = exprLitSize sec := by
  simp only [hkdfRoC, letV, bindV, caseOptV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind,
    bytesBeq, samplePrim, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    asRoCache, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
    pqxdhOps_opSize_inl, v]
  omega

private theorem rootRoC_size_le (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).size ≤ rk.size + dh.size + 120 + bits K ∧
    compLitSize (rootRoC K st rk dh) = exprLitSize rk + exprLitSize dh := by
  simp only [rootRoC, letV, bindV, caseOptV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq, bytesBeq, samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    asRootRoCache, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
    pqxdhOps_opSize_inl, v]
  omega

theorem evalRecvScheduleForcedNoneKC_size_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).size ≤
      1300 + bits K_on + 2 * bits K_ro ∧
    compLitSize (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)) ≤ 160 := by
  let Δst : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy :: Δ
  let Δro : List PT :=
    .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy ::
    Δst
  let Δrr : List PT :=
    .prod (.prod (B 32) (B 32)) _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy ::
    Δro
  let Δc : List PT := B 32 :: Δrr
  let Δt : List PT := B 32 :: Δc
  let Δs : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy :: Δst
  let Δsp : List PT := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: Δs
  have hHk := hkdfRoC_size_le K_ro (Δ := Δst) (.zero : Var Δst _) (pmrSecrets (v p))
  have hRt := rootRoC_size_le K_ro (Δ := Δro) (.zero : Var Δst _) (.fst (.fst (v (.zero : Var Δro _)))) (pmrDhR (v p))
  have hTail := finishRecvG3_7TailKC_size_le (Γ := Δt)
    (.fst (v (.zero : Var Δro _)))
    (.fst (.fst (v (.zero : Var Δrr _))))
    (v (.zero : Var Δc _))
    (v (.zero : Var Δt _))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
    (.snd (v (.zero : Var Δro _))) (.snd (v (.zero : Var Δrr _)))
    (m5Irc (v mst)) (m5Mkc (v mst))
  have hIrc := evalIdealRootCacheKC_size_le K_on (Γ := Δs)
    (m5Irc (v mst)) (iasSid (v (.zero : Var Δs _))) (pmrDhR (v p))
  have hW := iasMsgPlainWire_size (Γ := Δsp) (v (.zero : Var Δs _))
  have hSame := sameSaltKeyE_size_le (Γ := Δsp)
    (.snd (v (.zero : Var Δsp _))) (iasSpqrSalt? (v (.zero : Var Δs _)))
  unfold evalRecvScheduleForcedNoneKC
  simp only [letV, bindV, caseOptV, bytesBeq, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrIsUncorr, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1, iasAd, iasAeadCt,
    asRoCache, asRootRoCache, m5Irc, m5Mkc,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    v_size, v_litSize] at hHk hRt hTail hIrc hW hSame ⊢
  constructor
  · have h1 := hHk.1
    have h2 := hRt.1
    have h3 := hTail.1
    have h4 := hIrc.1
    have h5 := hW.1
    have h6 := hSame.1
    clear hHk hRt hTail hIrc hW hSame
    generalize (hkdfRoC K_ro (Δ := Δst) (.zero : Var Δst _) _).size = s1 at h1 ⊢
    generalize (rootRoC K_ro (Δ := Δro) (.zero : Var Δst _) _ _).size = s2 at h2 ⊢
    generalize (finishRecvG3_7TailKC (Γ := Δt) _ _ _ _ _ _ _ _ _ _ _).size = s3 at h3 ⊢
    generalize (evalIdealRootCacheKC K_on (Γ := Δs) _ _ _).size = s4 at h4 ⊢
    generalize (iasMsgPlainWire (Γ := Δsp) _).size = s5 at h5 ⊢
    generalize (sameSaltKeyE (Γ := Δsp) _ _).size = s6 at h6 ⊢
    simp only [v, Expr.size]
    omega
  · have h1L := hHk.2
    have h2L := hRt.2
    have h3L := hTail.2
    have h4L := hIrc.2
    have h5L := hW.2
    have h6L := hSame.2
    clear hHk hRt hTail hIrc hW hSame
    generalize compLitSize (hkdfRoC K_ro (Δ := Δst) (.zero : Var Δst _) _) = s1L at h1L ⊢
    generalize compLitSize (rootRoC K_ro (Δ := Δro) (.zero : Var Δst _) _ _) = s2L at h2L ⊢
    generalize compLitSize (finishRecvG3_7TailKC (Γ := Δt) _ _ _ _ _ _ _ _ _ _ _) = s3L at h3L ⊢
    generalize compLitSize (evalIdealRootCacheKC K_on (Γ := Δs) _ _ _) = s4L at h4L ⊢
    generalize exprLitSize (iasMsgPlainWire (Γ := Δsp) _) = s5L at h5L ⊢
    generalize exprLitSize (sameSaltKeyE (Γ := Δsp) _ _) = s6L at h6L ⊢
    simp only [v, exprLitSize]
    omega

private theorem m5CpaRecvClosedKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedKC S K_on K_ro opk).cost ≤
      88500 + K_on * 480 + min K_on S.N_dh * 28200 + K_ro * 550 := by
  let Δ0 := [recvQTy, authM5StateTy, .prod authM5StateTy recvQTy]
  let Δ1 := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ0
  let Δ2 := authM5StateTy :: Δ1
  let Δ3 := _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RecvSchedResTy :: Δ2
  let Δ4 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Δ3
  have hP := prepareAuthM5RecvKC_cost_le false S K_on opk
    (.zero : Var [authM5StateTy, .prod authM5StateTy recvQTy] _) (.zero : Var Δ0 _) (Δ := Δ0)
  have hS := evalRecvScheduleForcedNoneKC_cost_le K_on K_ro
    (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hF := finishAuthM5RecvKC_cost_le false S K_on
    (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  have hE := m5CpaEraseEventsE_cost (Γ := RSM5 :: Δ4) (.snd (v (.zero : Var (RSM5 :: Δ4) _)))
  unfold m5CpaRecvClosedKC m5CpaRecvKC
  simp only [letV, bindV, caseOptV, cost_letC, m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone,
    v_cost, Comp.cost, Expr.cost] at hP hS hF hE ⊢
  omega

private theorem m5CpaRecvClosedKC_r64_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedKC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [m5CpaRecvClosedKC, m5CpaRecvKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    prepareAuthM5RecvKC_r64_eq, evalRecvScheduleForcedNoneKC_r64_eq, finishAuthM5RecvKC_r64_eq]

private theorem m5CpaRecvClosedKC_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedKC S K_on K_ro opk).queries primW primWS ≤
      min K_on S.N_dh * 26 + 16 := by
  let Δ0 := [recvQTy, authM5StateTy, .prod authM5StateTy recvQTy]
  let Δ1 := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ0
  let Δ2 := authM5StateTy :: Δ1
  let Δ3 := _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RecvSchedResTy :: Δ2
  let Δ4 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Δ3
  have hP := prepareAuthM5RecvKC_prim_le false S K_on opk
    (.zero : Var [authM5StateTy, .prod authM5StateTy recvQTy] _) (.zero : Var Δ0 _) (Δ := Δ0)
  have hS : (evalRecvScheduleForcedNoneKC K_on K_ro
      (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)).queries primW primWS ≤ 5 :=
    evalRecvScheduleForcedNoneKC_prim_le K_on K_ro
      (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hF := finishAuthM5RecvKC_prim_le false S K_on
    (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  unfold m5CpaRecvClosedKC m5CpaRecvKC
  simp only [letV, bindV, caseOptV, queries_letC, Comp.queries] at hP hS hF ⊢
  omega

private theorem m5CpaRecvClosedKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedKC S K_on K_ro opk).size ≤
      5400 + 11 * bits K_on + 10 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (m5CpaRecvClosedKC S K_on K_ro opk) ≤ 320 := by
  let Δ0 := [recvQTy, authM5StateTy, .prod authM5StateTy recvQTy]
  let Δ1 := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ0
  let Δ2 := authM5StateTy :: Δ1
  let Δ3 := _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RecvSchedResTy :: Δ2
  let Δ4 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Δ3
  have hP := prepareAuthM5RecvKC_size_le false S K_on opk
    (.zero : Var [authM5StateTy, .prod authM5StateTy recvQTy] _) (.zero : Var Δ0 _) (Δ := Δ0)
  have hS := evalRecvScheduleForcedNoneKC_size_le K_on K_ro
    (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hF := finishAuthM5RecvKC_size_le false S K_on
    (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  have hE := m5CpaEraseEventsE_size_le (Γ := RSM5 :: Δ4) (.snd (v (.zero : Var (RSM5 :: Δ4) _)))
  unfold m5CpaRecvClosedKC m5CpaRecvKC
  simp only [letV, bindV, caseOptV, m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, v_size, v_litSize] at hP hS hF hE ⊢
  omega

private theorem m5CpaFinishNormalSendKC_cost_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishNormalSendKC p mst metaV (Δ := Δ)).cost ≤ 78000 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γsp
  let Γad := B 8318 :: Γmk
  let Γct := B authMaxWireLen :: Γad
  have hCk := m5CpaSampleCkKC_cost_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hPers := m5PersistPreparedSendE_cost (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin := finishAuthM5SendNoPE_cost (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen []) (v mst)
  have hDum := dummyMsgKeysE_cost (Γ := Γct)
  have hEr := m5CpaEraseEventsE_cost (Γ := RSM5 :: Γct) (.snd (v (.zero : Var (RSM5 :: Γct) _)))
  unfold m5CpaFinishNormalSendKC
  simp only [letV, bindV, caseOptV, cost_letC, cost_samplePrim, cost_queryPrim, cost_litB,
    firstMsgADE_cost, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    aNone, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val,
    List.length_nil, bits_1_eq] at hCk hPers hFin hDum hEr ⊢
  omega

private theorem m5CpaFinishNormalSendKC_r64_eq {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishNormalSendKC p mst metaV (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [m5CpaFinishNormalSendKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    m5CpaSampleCkKC_r64_eq, samplePrim_r64_eq, queryPrim_r64_eq, r64W]

private theorem m5CpaFinishNormalSendKC_prim_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishNormalSendKC p mst metaV (Δ := Δ)).queries primW primWS ≤ 5 := by
  have hCk : (m5CpaSampleCkKC (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))).queries primW primWS ≤ 2 :=
    m5CpaSampleCkKC_prim_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  simp only [m5CpaFinishNormalSendKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    samplePrim_prim_eq, queryPrim_prim_eq] at hCk ⊢
  omega

private theorem m5CpaFinishNormalSendKC_size_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishNormalSendKC p mst metaV (Δ := Δ)).size ≤ 1900 ∧
    compLitSize (m5CpaFinishNormalSendKC p mst metaV (Δ := Δ)) ≤ 80 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γsp
  let Γad := B 8318 :: Γmk
  let Γct := B authMaxWireLen :: Γad
  have hCk := m5CpaSampleCkKC_size_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hPers := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin := finishAuthM5SendNoPE_size_le (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen []) (v mst)
  have hDum := dummyMsgKeysE_size_le (Γ := Γct)
  have hEr := m5CpaEraseEventsE_size_le (Γ := RSM5 :: Γct) (.snd (v (.zero : Var (RSM5 :: Γct) _)))
  unfold m5CpaFinishNormalSendKC
  simp only [letV, bindV, caseOptV, firstMsgADE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    litB, natEq, bits_0, bits_1_eq, aNone, samplePrim, queryPrim,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    List.length_cons, List.length_nil, v] at hCk hPers hFin hDum hEr ⊢
  refine ⟨?_, ?_⟩
  · grw [hCk.1, hPers.1, hFin.1, hDum.1, hEr.1]; clear * -; omega
  · grw [hCk.2, hPers.2, hFin.2, hDum.2, hEr.2]; clear * -; omega

private theorem m5CpaFinishPreSendKC_cost_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishPreSendKC p mst metaV (Δ := Δ)).cost ≤ 78000 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γad := B 8318 :: Γsp
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γad
  let Γct := B authMaxWireLen :: Γmk
  have hCk := m5CpaSampleCkKC_cost_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hPers := m5PersistPreparedSendE_cost (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin := finishAuthM5SendNoPE_cost (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen []) (v mst)
  have hDum := dummyMsgKeysE_cost (Γ := Γct)
  have hEr := m5CpaEraseEventsE_cost (Γ := RSM5 :: Γct) (.snd (v (.zero : Var (RSM5 :: Γct) _)))
  unfold m5CpaFinishPreSendKC
  simp only [letV, bindV, caseOptV, cost_letC, cost_samplePrim, cost_queryPrim, cost_litB,
    firstMsgADE_cost, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    pmsIsFresh, pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsM01, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    natEq, aNone, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val,
    List.length_nil, bits_1_eq] at hCk hPers hFin hDum hEr ⊢
  omega

private theorem m5CpaFinishPreSendKC_r64_eq {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishPreSendKC p mst metaV (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [m5CpaFinishPreSendKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    m5CpaSampleCkKC_r64_eq, samplePrim_r64_eq, queryPrim_r64_eq, r64W]

private theorem m5CpaFinishPreSendKC_prim_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishPreSendKC p mst metaV (Δ := Δ)).queries primW primWS ≤ 5 := by
  have hCk : (m5CpaSampleCkKC (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))).queries primW primWS ≤ 2 :=
    m5CpaSampleCkKC_prim_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  simp only [m5CpaFinishPreSendKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    samplePrim_prim_eq, queryPrim_prim_eq] at hCk ⊢
  omega

private theorem m5CpaFinishPreSendKC_size_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishPreSendKC p mst metaV (Δ := Δ)).size ≤ 2000 ∧
    compLitSize (m5CpaFinishPreSendKC p mst metaV (Δ := Δ)) ≤ 80 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γad := B 8318 :: Γsp
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γad
  let Γct := B authMaxWireLen :: Γmk
  have hCk := m5CpaSampleCkKC_size_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hPers := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin := finishAuthM5SendNoPE_size_le (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen []) (v mst)
  have hDum := dummyMsgKeysE_size_le (Γ := Γct)
  have hEr := m5CpaEraseEventsE_size_le (Γ := RSM5 :: Γct) (.snd (v (.zero : Var (RSM5 :: Γct) _)))
  unfold m5CpaFinishPreSendKC
  simp only [letV, bindV, caseOptV, firstMsgADE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    litB, natEq, bits_0, bits_1_eq, aNone, samplePrim, queryPrim,
    pmsIsFresh, pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsM01, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    List.length_cons, List.length_nil, v] at hCk hPers hFin hDum hEr ⊢
  refine ⟨?_, ?_⟩
  · grw [hCk.1, hPers.1, hFin.1, hDum.1, hEr.1]; clear * -; omega
  · grw [hCk.2, hPers.2, hFin.2, hDum.2, hEr.2]; clear * -; omega

private theorem m5CpaSendPreClosedKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedKC S K_on K_ro opk).cost ≤
      114000 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 := by
  unfold m5CpaSendPreClosedKC m5CpaSendPreKC
  refine le_trans (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost, v_cost]; exact le_rfl)
      (comp_ite_cost_le
        ((opk_cond_cost_le opk _).trans (by simp only [isSomeE, pkbOpkB?, Expr.cost, v_cost]; exact le_rfl))
        (by simp only [aNone, Comp.cost, Expr.cost, v_cost, bits_1_eq]; exact le_rfl)
        (comp_bind_cost_le
          ((prepareAuthM5SendKC_cost_le false S K_on K_ro opk _ _ _).trans
            (by simp only [natLt, Expr.cost, v_cost]; exact le_rfl))
          (comp_caseOpt_cost_le (by simp only [v_cost]; exact le_rfl)
            (by simp only [aNone, Comp.cost, Expr.cost, v_cost, bits_1_eq]; exact le_rfl)
            (m5CpaFinishPreSendKC_cost_le _ _ _)))))))) ?_
  omega

private theorem m5CpaSendPreClosedKC_r64_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedKC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold m5CpaSendPreClosedKC m5CpaSendPreKC
  refine (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
    (comp_ite_queries_le (Nat.le_refl 0)
      (comp_bind_queries_le (Nat.le_of_eq (prepareAuthM5SendKC_r64_eq false S K_on K_ro opk _ _ _))
        (comp_caseOpt_queries_le (Nat.le_refl 0)
          (Nat.le_of_eq (m5CpaFinishPreSendKC_r64_eq _ _ _))))))))).trans (by omega)

private theorem m5CpaSendPreClosedKC_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedKC S K_on K_ro opk).queries primW primWS ≤
      min K_on S.N_dh * 20 + 18 := by
  unfold m5CpaSendPreClosedKC m5CpaSendPreKC
  refine (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
    (comp_ite_queries_le (Nat.le_refl 0)
      (comp_bind_queries_le (prepareAuthM5SendKC_prim_le false S K_on K_ro opk _ _ _)
        (comp_caseOpt_queries_le (Nat.le_refl 0)
          (m5CpaFinishPreSendKC_prim_le _ _ _)))))))) |>.trans (by omega)

private theorem m5CpaSendPreClosedKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedKC S K_on K_ro opk).size ≤
      3500 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (m5CpaSendPreClosedKC S K_on K_ro opk) ≤ 200 := by
  unfold m5CpaSendPreClosedKC m5CpaSendPreKC
  refine and_le_trans (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize, v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
      (comp_ite_size_le
        ⟨(opk_cond_size_le opk _).trans (by simp only [isSomeE, pkbOpkB?, Expr.size, v_size]; exact le_rfl),
          (Nat.le_of_eq (opk_cond_litSize_eq opk _)).trans
            (by simp only [isSomeE, pkbOpkB?, exprLitSize, v_litSize]; exact le_rfl)⟩
        (by simp only [aNone, Comp.size, Expr.size, compLitSize, exprLitSize, v_size, v_litSize, bits_1_eq]; exact ⟨le_rfl, le_rfl⟩)
        (comp_bind_size_le
          (and_le_trans (prepareAuthM5SendKC_size_le false S K_on K_ro opk _ _ _)
            (by simp only [natLt, Expr.size, v_size]; exact le_rfl)
            (by simp only [natLt, exprLitSize, v_litSize]; exact le_rfl))
          (comp_caseOpt_size_le (by simp only [v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
            (by simp only [aNone, Comp.size, Expr.size, compLitSize, exprLitSize, v_size, v_litSize, bits_1_eq]; exact ⟨le_rfl, le_rfl⟩)
            (m5CpaFinishPreSendKC_size_le _ _ _)))))))) (by omega) (by omega)

private theorem m5CpaSendPostClosedKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedKC S K_on K_ro opk).cost ≤
      114000 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 := by
  unfold m5CpaSendPostClosedKC m5CpaSendPostKC
  refine le_trans (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost, v_cost]; exact le_rfl)
      (comp_ite_cost_le
        ((opk_cond_cost_le opk _).trans (by simp only [isSomeE, pkbOpkB?, Expr.cost, v_cost]; exact le_rfl))
        (by simp only [aNone, Comp.cost, Expr.cost, v_cost, bits_1_eq]; exact le_rfl)
        (comp_bind_cost_le
          ((prepareAuthM5SendKC_cost_le false S K_on K_ro opk _ _ _).trans
            (by simp only [natLt, Expr.cost, v_cost]; exact le_rfl))
          (comp_caseOpt_cost_le (by simp only [v_cost]; exact le_rfl)
            (by simp only [aNone, Comp.cost, Expr.cost, v_cost, bits_1_eq]; exact le_rfl)
            (m5CpaFinishNormalSendKC_cost_le _ _ _)))))))) ?_
  omega

private theorem m5CpaSendPostClosedKC_r64_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedKC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold m5CpaSendPostClosedKC m5CpaSendPostKC
  refine (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
    (comp_ite_queries_le (Nat.le_refl 0)
      (comp_bind_queries_le (Nat.le_of_eq (prepareAuthM5SendKC_r64_eq false S K_on K_ro opk _ _ _))
        (comp_caseOpt_queries_le (Nat.le_refl 0)
          (Nat.le_of_eq (m5CpaFinishNormalSendKC_r64_eq _ _ _))))))))).trans (by omega)

private theorem m5CpaSendPostClosedKC_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedKC S K_on K_ro opk).queries primW primWS ≤
      min K_on S.N_dh * 20 + 18 := by
  unfold m5CpaSendPostClosedKC m5CpaSendPostKC
  refine (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
    (comp_ite_queries_le (Nat.le_refl 0)
      (comp_bind_queries_le (prepareAuthM5SendKC_prim_le false S K_on K_ro opk _ _ _)
        (comp_caseOpt_queries_le (Nat.le_refl 0)
          (m5CpaFinishNormalSendKC_prim_le _ _ _)))))))) |>.trans (by omega)

private theorem m5CpaSendPostClosedKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedKC S K_on K_ro opk).size ≤
      3500 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (m5CpaSendPostClosedKC S K_on K_ro opk) ≤ 200 := by
  unfold m5CpaSendPostClosedKC m5CpaSendPostKC
  refine and_le_trans (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize, v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
      (comp_ite_size_le
        ⟨(opk_cond_size_le opk _).trans (by simp only [isSomeE, pkbOpkB?, Expr.size, v_size]; exact le_rfl),
          (Nat.le_of_eq (opk_cond_litSize_eq opk _)).trans
            (by simp only [isSomeE, pkbOpkB?, exprLitSize, v_litSize]; exact le_rfl)⟩
        (by simp only [aNone, Comp.size, Expr.size, compLitSize, exprLitSize, v_size, v_litSize, bits_1_eq]; exact ⟨le_rfl, le_rfl⟩)
        (comp_bind_size_le
          (and_le_trans (prepareAuthM5SendKC_size_le false S K_on K_ro opk _ _ _)
            (by simp only [natLt, Expr.size, v_size]; exact le_rfl)
            (by simp only [natLt, exprLitSize, v_litSize]; exact le_rfl))
          (comp_caseOpt_size_le (by simp only [v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
            (by simp only [aNone, Comp.size, Expr.size, compLitSize, exprLitSize, v_size, v_litSize, bits_1_eq]; exact ⟨le_rfl, le_rfl⟩)
            (m5CpaFinishNormalSendKC_size_le _ _ _)))))))) (by omega) (by omega)

private theorem m5CpaInitLegC_cost_le (S : Setup) (qTot : ℕ) :
    (m5CpaInitLegC S qTot).cost ≤ 120 + bits (min qTot S.N_send_tot) := by
  simp only [m5CpaInitLegC, emptyAuthM5StateE, emptyAuthHybridStE, emptyAuthStE,
    bindV, cost_samplePrim, PSamp.cost, PSamp.ty, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v_cost, Comp.cost, Expr.cost, bits_0]
  omega

private theorem m5CpaInitLegC_r64_eq (S : Setup) (qTot : ℕ) :
    (m5CpaInitLegC S qTot).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [m5CpaInitLegC, bindV, Comp.queries, samplePrim_r64_eq, r64W]

private theorem m5CpaInitLegC_prim_eq (S : Setup) (qTot : ℕ) :
    (m5CpaInitLegC S qTot).queries primW primWS = 0 := by
  simp [m5CpaInitLegC, bindV, Comp.queries, samplePrim_prim_eq]

private theorem m5CpaInitLegC_size_le (S : Setup) (qTot : ℕ) :
    (m5CpaInitLegC S qTot).size ≤ 120 + bits (min qTot S.N_send_tot) ∧
    compLitSize (m5CpaInitLegC S qTot) ≤ 20 := by
  simp [m5CpaInitLegC, emptyAuthM5StateE, emptyAuthHybridStE, emptyAuthStE,
    bindV, samplePrim, Comp.size, Expr.size, compLitSize, exprLitSize, v]
  omega

private theorem m5CpaChDoneLegC_cost_le : m5CpaChDoneLegC.cost ≤ 16600 := by
  simp only [m5CpaChDoneLegC, cost_litB, List.length_nil, Comp.cost, Expr.cost,
    PNat.val_ofNat, authMaxMsgLen_val]
  omega

private theorem m5CpaChDoneLegC_r64_eq :
    m5CpaChDoneLegC.queries (fun _ => 0) (sampR64W rfl) = 0 := rfl

private theorem m5CpaChDoneLegC_prim_eq :
    m5CpaChDoneLegC.queries primW primWS = 0 := rfl

private theorem m5CpaChDoneLegC_size_le :
    m5CpaChDoneLegC.size ≤ 30 ∧ compLitSize m5CpaChDoneLegC ≤ 20 := by
  simp only [m5CpaChDoneLegC, litB, Comp.size, Expr.size, compLitSize, exprLitSize,
    pqOpLitSize, pqxdhOps_opSize_inl, List.length_nil]
  omega

private theorem m5CpaResumeLegC_cost_le : m5CpaResumeLegC.cost ≤ 24000 := by
  unfold m5CpaResumeLegC
  have hRet : ∀ {Γ₁ Γ₂ : List PT} {rsm : Var Γ₁ RSM5} {metaV : Var Γ₂ m5CpaMetaTy}
      {Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      (Comp.ret (I := pqPrimIface) (.pair (.pair (.fst (v rsm)) (m5CpaEraseEventsE (.snd (v rsm))))
        (cmIncSend (v metaV))) : Comp pqxdhOps pqPrimIface Δ m5CpaResLegTy).cost ≤ 430 := by
    intro _ _ rsm metaV Δ _ _
    have hEr := m5CpaEraseEventsE_cost (Γ := Δ) (.snd (v rsm))
    change (Expr.fst (v rsm)).cost + (m5CpaEraseEventsE (.snd (v rsm))).cost + 1 +
      (cmIncSend (v metaV)).cost + 1 + 1 ≤ 430
    have h1 : (Expr.fst (v (Δ := Δ) rsm)).cost = 2 := by simp [Expr.cost, v_cost]
    have h2 : (cmIncSend (v (Δ := Δ) metaV)).cost ≤ 20 := by
      simp [Expr.cost, v_cost]
    have h3 : (Expr.snd (v (Δ := Δ) rsm)).cost = 2 := by simp [Expr.cost, v_cost]
    omega
  refine le_trans (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost]; exact le_rfl)
    (comp_letV_cost_le ((m5GetDBytesE_cost _).trans (by simp only [v_cost, authMaxWireLen_val]; exact le_rfl))
    (comp_letV_cost_le (by simp only [Expr.cost, v_cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost, v_cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost, v_cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost, v_cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost, v_cost]; exact le_rfl)
    (comp_letV_cost_le (by simp only [Expr.cost, v_cost]; exact le_rfl)
    (comp_letV_cost_le (Be := 14700)
      ((finishAuthM5SendNoPE_cost _ _ _ _ _ _ _ _ _ _).trans (by
        simp only [v_cost, cost_litB, List.length_nil, authMaxMsgLen_val]
        grw [dummyMsgKeysE_cost]; omega))
      hRet)))))))))))) ?_
  omega

private theorem m5CpaResumeLegC_r64_eq :
    m5CpaResumeLegC.queries (fun _ => 0) (sampR64W rfl) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold m5CpaResumeLegC
  exact comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
    (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
    (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
      (Nat.le_refl 0))))))))))))

private theorem m5CpaResumeLegC_prim_eq :
    m5CpaResumeLegC.queries primW primWS = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold m5CpaResumeLegC
  exact comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
    (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
    (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le (comp_letV_queries_le
      (Nat.le_refl 0))))))))))))

private theorem m5CpaResumeLegC_size_le :
    m5CpaResumeLegC.size ≤ 1400 ∧ compLitSize m5CpaResumeLegC ≤ 50 := by
  unfold m5CpaResumeLegC
  have hRet : ∀ {Γ₁ Γ₂ : List PT} {rsm : Var Γ₁ RSM5} {metaV : Var Γ₂ m5CpaMetaTy}
      {Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      (Comp.ret (I := pqPrimIface) (.pair (.pair (.fst (v rsm)) (m5CpaEraseEventsE (.snd (v rsm))))
        (cmIncSend (v metaV))) : Comp pqxdhOps pqPrimIface Δ m5CpaResLegTy).size ≤ 347 ∧
      compLitSize (Comp.ret (I := pqPrimIface) (.pair (.pair (.fst (v rsm)) (m5CpaEraseEventsE (.snd (v rsm))))
        (cmIncSend (v metaV))) : Comp pqxdhOps pqPrimIface Δ m5CpaResLegTy) ≤ 0 := by
    intro _ _ rsm metaV Δ _ _
    have hEr := m5CpaEraseEventsE_size_le (Γ := Δ) (.snd (v (Δ := Δ) rsm))
    change (Expr.fst (v (Δ := Δ) rsm)).size + (m5CpaEraseEventsE (.snd (v (Δ := Δ) rsm))).size + 1 +
      (cmIncSend (v (Δ := Δ) metaV)).size + 1 + 1 ≤ 347 ∧
      exprLitSize (Expr.fst (v (Δ := Δ) rsm)) + exprLitSize (m5CpaEraseEventsE (.snd (v (Δ := Δ) rsm))) +
      exprLitSize (cmIncSend (v (Δ := Δ) metaV)) ≤ 0
    have h1 : (Expr.fst (v (Δ := Δ) rsm)).size = 2 ∧ exprLitSize (Expr.fst (v (Δ := Δ) rsm)) = 0 := by
      simp [Expr.size, exprLitSize, v_size, v_litSize]
    have h2 : (Expr.snd (v (Δ := Δ) rsm)).size = 2 ∧ exprLitSize (Expr.snd (v (Δ := Δ) rsm)) = 0 := by
      simp [Expr.size, exprLitSize, v_size, v_litSize]
    have h3 : (cmIncSend (v (Δ := Δ) metaV)).size ≤ 19 ∧ exprLitSize (cmIncSend (v (Δ := Δ) metaV)) = 0 := by
      simp [Expr.size, exprLitSize, v_size, v_litSize]
    omega
  refine and_le_trans (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (and_le_trans (m5GetDBytesE_size_le _)
      (by simp only [v_size]; exact le_rfl) (by simp only [v_litSize]; exact le_rfl))
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize, v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize, v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize, v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize, v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize, v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (by simp only [Expr.size, exprLitSize, v_size, v_litSize]; exact ⟨le_rfl, le_rfl⟩)
    (comp_letV_size_le (Be := 980) (Le := 10)
      ⟨(finishAuthM5SendNoPE_size_le _ _ _ _ _ _ _ _ _ _).1.trans (by
          simp only [v_size, litB, Expr.size, pqxdhOps_opSize_inl]
          grw [(dummyMsgKeysE_size_le).1]),
        (Nat.le_of_eq (finishAuthM5SendNoPE_size_le _ _ _ _ _ _ _ _ _ _).2).trans (by
          simp only [v_litSize, litB, exprLitSize, pqOpLitSize, List.length_nil]
          grw [(dummyMsgKeysE_size_le).2])⟩
      hRet)))))))))))) (by omega) (by omega)

/-! ## Section 3: Atomic Arm & Stage Component Bounds -/

private abbrev cpaM5ArmB0 (S : Setup) (F : AuthKindFuels) : ℕ :=
  172000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100)

private abbrev cpaM5ArmQ0 (S : Setup) (F : AuthKindFuels) : ℕ :=
  26 * min F.K_on S.N_dh + 18

private theorem cpaM5WrapInl_cost_le {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy)} {B : ℕ} (hm : m.cost ≤ B) :
    (cpaM5WrapInl m).cost ≤ B + 4 := by
  simp only [cpaM5WrapInl, Comp.cost, Expr.cost, Expr.v0]; omega

private theorem cpaM5WrapInl_queries_le {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy)} {Q : ℕ}
    (hm : m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q) :
    (cpaM5WrapInl m).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  simpa [cpaM5WrapInl, Comp.queries] using hm

private theorem cpaM5WrapInl_size_le {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy)} {Z : ℕ} (hm : m.size ≤ Z) :
    (cpaM5WrapInl m).size ≤ Z + 4 := by
  simp only [cpaM5WrapInl, Comp.size, Expr.size, Expr.v0]; omega

theorem cpaM5BaseArmC_cost_two_mul_le {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {C R : ℕ}
    (hc : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).cost ≤ C)
    (hr : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries
      (fun _ => 0) (sampR64W rfl) ≤ R) :
    2 * (cpaM5BaseArmC step (Γ := Γ)).cost ≤ 100 + 3 * C + 78 * R := by
  have hl := liftM5Comp1_cost_two_mul_le tlAuthPrim
    (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x)
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: m5CpaShadowStTy :: Γ) _)
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp] at hl
  unfold cpaM5BaseArmC
  simp only [letV, cost_letC, queries_letC, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hl ⊢
  omega

private theorem cpaM5BaseArmC_cost_le (S : Setup) (F : AuthKindFuels) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {C R : ℕ}
    (hc : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).cost ≤ C)
    (hr : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries
      (fun _ => 0) (sampR64W rfl) ≤ R)
    (hCR : 100 + 3 * C + 78 * R ≤ 2 * cpaM5ArmB0 S F) :
    (cpaM5BaseArmC step (Γ := Γ)).cost ≤ cpaM5ArmB0 S F := by
  have h := cpaM5BaseArmC_cost_two_mul_le step (Γ := Γ) hc hr
  omega

theorem cpaM5BaseArmC_queries_le_raw {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} (Q : ℕ)
    (hq : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    (cpaM5BaseArmC step (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  have hl := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW
    (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x)
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: m5CpaShadowStTy :: Γ) _)
  unfold cpaM5BaseArmC samplerZeroQueryWeight
  simp only [letV, queries_letC, Comp.queries, Nat.add_zero] at hl ⊢
  exact le_trans hl hq

private theorem cpaM5BaseArmC_queries_le (S : Setup) (F : AuthKindFuels) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} (Q : ℕ)
    (hq : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries primW primWS ≤ Q)
    (hQ : Q ≤ cpaM5ArmQ0 S F) :
    (cpaM5BaseArmC step (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaM5ArmQ0 S F :=
  (cpaM5BaseArmC_queries_le_raw step Q hq).trans hQ

theorem cpaM5BaseArmC_size_le {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {Z L : ℕ}
    (hz : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).size ≤ Z)
    (hl : compLitSize (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero) ≤ L) :
    (cpaM5BaseArmC step (Γ := Γ)).size ≤ 120 + 10 * Z + L := by
  have hm := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe
    (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x)
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: m5CpaShadowStTy :: Γ) _)
  unfold cpaM5BaseArmC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2, Nat.zero_add] at hm ⊢
  omega

theorem cpaM5RoArmC_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoArmC cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  have h := roM5ShadowArmC_cost_le aiAuthPrim false cap
    (.fst .v1 : Expr pqAtomicOps (PB 192 :: m5CpaShadowStTy :: Γ) _) .v0
  unfold cpaM5RoArmC
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at h ⊢; omega

theorem cpaM5RoArmC_queries_zero (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoArmC cap (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have h := roM5ShadowArmC_queries_zero aiAuthPrim false authPrimIfacePrimQueryWeight cap
    (.fst .v1 : Expr pqAtomicOps (PB 192 :: m5CpaShadowStTy :: Γ) _) .v0
  unfold cpaM5RoArmC samplerZeroQueryWeight
  simp only [Comp.queries, Nat.add_zero]
  exact h

theorem cpaM5RoArmC_size_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoArmC cap (Γ := Γ)).size ≤ 2400 + 2 * bits (avlHeightCap cap) := by
  have h := roM5ShadowArmC_size_le aiAuthPrim false cap
    (.fst .v1 : Expr pqAtomicOps (PB 192 :: m5CpaShadowStTy :: Γ) _) .v0
  unfold cpaM5RoArmC
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at h ⊢; omega

theorem cpaM5RoRootArmC_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoRootArmC cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  have h := roRootM5ShadowArmC_cost_le aiAuthPrim false cap
    (.fst .v1 : Expr pqAtomicOps (.prod (PB 32) (PB 32) :: m5CpaShadowStTy :: Γ) _) .v0
  have hb := _root_.ReductionDsl.one_le_bits cap
  unfold cpaM5RoRootArmC
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at h ⊢; omega

theorem cpaM5RoRootArmC_queries_zero (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoRootArmC cap (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have h := roRootM5ShadowArmC_queries_zero aiAuthPrim false authPrimIfacePrimQueryWeight cap
    (.fst .v1 : Expr pqAtomicOps (.prod (PB 32) (PB 32) :: m5CpaShadowStTy :: Γ) _) .v0
  unfold cpaM5RoRootArmC samplerZeroQueryWeight
  simp only [Comp.queries, Nat.add_zero]
  exact h

theorem cpaM5RoRootArmC_size_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoRootArmC cap (Γ := Γ)).size ≤ 2450 + 2 * bits (avlHeightCap cap) := by
  have h := roRootM5ShadowArmC_size_le aiAuthPrim false cap
    (.fst .v1 : Expr pqAtomicOps (.prod (PB 32) (PB 32) :: m5CpaShadowStTy :: Γ) _) .v0
  unfold cpaM5RoRootArmC
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at h ⊢; omega

private theorem cpaM5RecvArmC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RecvArmC S F opk (Γ := Γ)).cost ≤ cpaM5ArmB0 S F := by
  unfold cpaM5RecvArmC cpaM5ArmB0
  refine le_trans (acomp_bind_cost_le
    (liftM5Comp1_authPrim_cost_le _ _ (m5CpaRecvClosedKC_cost_le S F.K_on F.K_ro opk)
      (Nat.le_of_eq (m5CpaRecvClosedKC_r64_eq S F.K_on F.K_ro opk))
      (by simp only [Expr.cost, Expr.v0, Expr.v1]; exact le_rfl)
      (B := 133000 + 720 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro)
      (by omega))
    (acomp_bind_cost_le
      ((syncM5ShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap _ _).trans
        (by simp only [Expr.cost, Expr.v0, Expr.v2]; exact le_rfl))
      (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v3]; exact le_rfl))) ?_
  omega

private theorem cpaM5RecvArmC_queries_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RecvArmC S F opk (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaM5ArmQ0 S F := by
  unfold cpaM5RecvArmC cpaM5ArmQ0
  refine le_trans (acomp_bind_queries_le
    (liftM5Comp1_authPrim_queries_le _ _ (m5CpaRecvClosedKC_prim_le S F.K_on F.K_ro opk))
    (acomp_bind_queries_le (syncM5ShadowRespC_authPrim_queries_le F.K_cap _ _) (Nat.le_refl 0))) ?_
  omega

private theorem cpaM5RecvArmC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RecvArmC S F opk (Γ := Γ)).size ≤
      59000 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  unfold cpaM5RecvArmC
  refine le_trans (acomp_bind_size_le
    (liftM5Comp1_authPrim_size_le _ _ (m5CpaRecvClosedKC_size_le S F.K_on F.K_ro opk)
      (by simp only [Expr.size, Expr.v0, Expr.v1]; exact le_rfl)
      (B := 54400 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
      (by omega))
    (acomp_bind_size_le
      ((syncM5ShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap _ _).trans
        (by simp only [Expr.size, Expr.v0, Expr.v2]; exact le_rfl))
      (by simp only [Comp.size, Expr.size, Expr.v0, Expr.v3]; exact le_rfl))) ?_
  omega

private theorem cpaM5SendPreArmC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPreArmC S F opk (Γ := Γ)).cost ≤ cpaM5ArmB0 S F + 4 := by
  unfold cpaM5SendPreArmC cpaM5ArmB0
  refine le_trans (acomp_bind_cost_le
    (liftM5Comp1_authPrim_cost_le _ _ (m5CpaSendPreClosedKC_cost_le S F.K_on F.K_ro opk)
      (Nat.le_of_eq (m5CpaSendPreClosedKC_r64_eq S F.K_on F.K_ro opk))
      (by simp only [Expr.cost, Expr.v0, Expr.v1]; exact le_rfl)
      (B := 171100 + 5400 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro) (by omega))
    (acomp_caseSum_cost_le (by simp only [Expr.cost, Expr.v0]; exact le_rfl)
      (acomp_bind_cost_le
        ((syncM5ShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap _ _).trans
          (by simp only [Expr.cost, Expr.v0, Expr.v3]; exact le_rfl))
        (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; exact le_rfl))
      (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v3]; exact le_rfl))) ?_
  omega

private theorem cpaM5SendPreArmC_queries_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPreArmC S F opk (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaM5ArmQ0 S F := by
  unfold cpaM5SendPreArmC cpaM5ArmQ0
  refine le_trans (acomp_bind_queries_le
    (liftM5Comp1_authPrim_queries_le _ _ (m5CpaSendPreClosedKC_prim_le S F.K_on F.K_ro opk))
    (acomp_caseSum_queries_le
      (acomp_bind_queries_le (syncM5ShadowRespC_authPrim_queries_le F.K_cap _ _) (Nat.le_refl 0))
      (Nat.le_refl 0))) ?_
  omega

private theorem cpaM5SendPreArmC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPreArmC S F opk (Γ := Γ)).size ≤
      40000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  unfold cpaM5SendPreArmC
  refine le_trans (acomp_bind_size_le
    (liftM5Comp1_authPrim_size_le _ _ (m5CpaSendPreClosedKC_size_le S F.K_on F.K_ro opk)
      (by simp only [Expr.size, Expr.v0, Expr.v1]; exact le_rfl)
      (B := 35300 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
      (by omega))
    (acomp_caseSum_size_le (by simp only [Expr.size, Expr.v0]; exact le_rfl)
      (acomp_bind_size_le
        ((syncM5ShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap _ _).trans
          (by simp only [Expr.size, Expr.v0, Expr.v3]; exact le_rfl))
        (by simp only [Comp.size, Expr.size, Expr.v0, Expr.v1]; exact le_rfl))
      (by simp only [Comp.size, Expr.size, Expr.v0, Expr.v3]; exact le_rfl))) ?_
  omega

private theorem cpaM5SendPostArmC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPostArmC S F opk (Γ := Γ)).cost ≤ cpaM5ArmB0 S F := by
  unfold cpaM5SendPostArmC cpaM5ArmB0
  refine le_trans (acomp_bind_cost_le
    (liftM5Comp1_authPrim_cost_le _ _ (m5CpaSendPostClosedKC_cost_le S F.K_on F.K_ro opk)
      (Nat.le_of_eq (m5CpaSendPostClosedKC_r64_eq S F.K_on F.K_ro opk))
      (by simp only [Expr.cost, Expr.v0, Expr.v1]; exact le_rfl)
      (B := 171100 + 5400 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro) (by omega))
    (acomp_bind_cost_le
      ((syncM5ShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap _ _).trans
        (by simp only [Expr.cost, Expr.v0, Expr.v2]; exact le_rfl))
      (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; exact le_rfl))) ?_
  omega

private theorem cpaM5SendPostArmC_queries_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPostArmC S F opk (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaM5ArmQ0 S F := by
  unfold cpaM5SendPostArmC cpaM5ArmQ0
  refine le_trans (acomp_bind_queries_le
    (liftM5Comp1_authPrim_queries_le _ _ (m5CpaSendPostClosedKC_prim_le S F.K_on F.K_ro opk))
    (acomp_bind_queries_le (syncM5ShadowRespC_authPrim_queries_le F.K_cap _ _) (Nat.le_refl 0))) ?_
  omega

private theorem cpaM5SendPostArmC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPostArmC S F opk (Γ := Γ)).size ≤
      40000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  unfold cpaM5SendPostArmC
  refine le_trans (acomp_bind_size_le
    (liftM5Comp1_authPrim_size_le _ _ (m5CpaSendPostClosedKC_size_le S F.K_on F.K_ro opk)
      (by simp only [Expr.size, Expr.v0, Expr.v1]; exact le_rfl)
      (B := 35300 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
      (by omega))
    (acomp_bind_size_le
      ((syncM5ShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap _ _).trans
        (by simp only [Expr.size, Expr.v0, Expr.v2]; exact le_rfl))
      (by simp only [Comp.size, Expr.size, Expr.v0, Expr.v1]; exact le_rfl))) ?_
  omega

/-! ### Stage-Level Cost, Query, and Size Bounds -/

theorem cpaM5KindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitC S b).cost ≤ 800 + 2 * Nat.log 2 S.N_sess_tot := by
  have hMin : min b.q_total S.N_send_tot ≤ S.N_sess_tot := by
    have h1 := Nat.min_le_right b.q_total S.N_send_tot
    unfold Setup.N_sess_tot; omega
  have hLog : Nat.log 2 (min b.q_total S.N_send_tot) ≤ Nat.log 2 S.N_sess_tot :=
    Nat.log_mono_right hMin
  have hc := m5CpaInitLegC_cost_le S b.q_total
  unfold bits at hc
  unfold cpaM5KindInitC
  refine le_trans (acomp_bind_cost_le (Bk := 540)
    (liftM5Comp1_authPrim_cost_le _ _ hc (Nat.le_of_eq (m5CpaInitLegC_r64_eq S b.q_total))
      (by simp only [Expr.cost, Expr.v0]; exact le_rfl) (B := 250 + 2 * Nat.log 2 S.N_sess_tot) (by omega))
    (by
      have he := emptyRoBothAvlE_cost_le
        (Γ := [embedTy (.prod .unit (.prod authM5StateTy m5CpaMetaTy)), .unit])
      simp only [Comp.cost, Expr.cost, Expr.v0]
      omega)) ?_
  omega

theorem cpaM5KindInitC_queries_eq (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold cpaM5KindInitC
  exact (acomp_bind_queries_le
    (liftM5Comp1_authPrim_queries_le _ _ (Nat.le_of_eq (m5CpaInitLegC_prim_eq S b.q_total)))
    (Nat.le_refl 0)).trans (by omega)

theorem cpaM5KindInitC_size_le (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitC S b).size ≤ 1800 + 10 * bits (min b.q_total S.N_send_tot) := by
  unfold cpaM5KindInitC
  refine le_trans (acomp_bind_size_le (Bk := 540)
    (liftM5Comp1_authPrim_size_le _ _ (m5CpaInitLegC_size_le S b.q_total)
      (by simp only [Expr.size, Expr.v0]; exact le_rfl)
      (B := 1250 + 10 * bits (min b.q_total S.N_send_tot)) (by omega))
    (by
      have he := emptyRoBothAvlE_size_le
        (Γ := [embedTy (.prod .unit (.prod authM5StateTy m5CpaMetaTy)), .unit])
      simp only [Comp.size, Expr.size, Expr.v0]
      omega)) ?_
  omega

theorem cpaM5KindChDoneC_cost_le : cpaM5KindChDoneC.cost ≤ 25000 := by
  unfold cpaM5KindChDoneC
  exact liftM5Comp1_authPrim_cost_le _ _ m5CpaChDoneLegC_cost_le
    (Nat.le_of_eq m5CpaChDoneLegC_r64_eq) (by simp only [Expr.cost]; exact le_rfl) (by omega)

theorem cpaM5KindChDoneC_queries_eq :
    cpaM5KindChDoneC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold cpaM5KindChDoneC
  exact liftM5Comp1_authPrim_queries_le _ _ (Nat.le_of_eq m5CpaChDoneLegC_prim_eq)

theorem cpaM5KindChDoneC_size_le : cpaM5KindChDoneC.size ≤ 400 := by
  unfold cpaM5KindChDoneC
  exact liftM5Comp1_authPrim_size_le _ _ m5CpaChDoneLegC_size_le
    (by simp only [Expr.size]; exact le_rfl) (by omega)

theorem cpaM5KindResumeC_cost_le (S : Setup) : (cpaM5KindResumeC S).cost ≤ 37000 := by
  unfold cpaM5KindResumeC
  refine le_trans (acomp_bind_cost_le
    (liftM5Comp1_authPrim_cost_le _ _ m5CpaResumeLegC_cost_le
      (Nat.le_of_eq m5CpaResumeLegC_r64_eq)
      (by simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]; exact le_rfl) (B := 36020) (by omega))
    (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; exact le_rfl)) ?_
  omega

theorem cpaM5KindResumeC_queries_eq (S : Setup) :
    (cpaM5KindResumeC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold cpaM5KindResumeC
  exact (acomp_bind_queries_le
    (liftM5Comp1_authPrim_queries_le _ _ (Nat.le_of_eq m5CpaResumeLegC_prim_eq))
    (Nat.le_refl 0)).trans (by omega)

theorem cpaM5KindResumeC_size_le (S : Setup) : (cpaM5KindResumeC S).size ≤ 15000 := by
  unfold cpaM5KindResumeC
  refine le_trans (acomp_bind_size_le
    (liftM5Comp1_authPrim_size_le _ _ m5CpaResumeLegC_size_le
      (by simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2]; exact le_rfl) (B := 14100) (by omega))
    (by simp only [Comp.size, Expr.size, Expr.v0, Expr.v1]; exact le_rfl)) ?_
  omega

theorem cpaM5KindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishC S F).cost ≤
      300 + 630 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 := by
  unfold cpaM5KindFinishC
  exact liftM5Comp1_authPrim_cost_le _ _ (finalizeAuthM5ClosedKC_cost_le false S F.K_on)
    (Nat.le_of_eq (finalizeAuthM5ClosedKC_r64_eq false S F.K_on))
    (by simp only [Expr.cost, Expr.v0, Expr.v1]; exact le_rfl) (by omega)

theorem cpaM5KindFinishC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 := by
  unfold cpaM5KindFinishC
  exact liftM5Comp1_authPrim_queries_le _ _ (finalizeAuthM5ClosedKC_prim_le false S F.K_on)

theorem cpaM5KindFinishC_size_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishC S F).size ≤
      6600 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  unfold cpaM5KindFinishC
  exact liftM5Comp1_authPrim_size_le _ _ (finalizeAuthM5ClosedKC_size_le false S F.K_on)
    (by simp only [Expr.size, Expr.v0, Expr.v1]; exact le_rfl) (by omega)

theorem cpaM5KindHandlePreC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (cpaM5KindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 := by
  unfold cpaM5KindHandlePreC
  refine le_trans (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₁ := 4420 * bits F.K_cap + 1600) hk
    ((cpaM5WrapInl_cost_le (cpaM5RoArmC_cost_le F.K_cap)).trans (by omega))
    ((cpaM5WrapInl_cost_le (cpaM5RoRootArmC_cost_le F.K_cap)).trans (by omega))) (by omega)

theorem cpaM5KindHandlePreC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (cpaM5KindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      172050 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  unfold cpaM5KindHandlePreC
  refine le_trans (dispatchAuthQ_v1_costAt_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₀ := cpaM5ArmB0 S F + 4) hk
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5InitPrin1KeyB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5InitPrin1KeyB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega)))
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5CorruptB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5CorruptB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega)))
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5GenSpkB_cost_le false F.K_on _ _)
      (m5GenSpkB_r64_le false F.K_on _ _) (by unfold cpaM5ArmB0; omega)))
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5GenOpkB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5GenOpkB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega)))
    (cpaM5SendPreArmC_cost_le S F true)
    (cpaM5SendPreArmC_cost_le S F false)
    (cpaM5WrapInl_cost_le (cpaM5RecvArmC_cost_le S F true))
    (cpaM5WrapInl_cost_le (cpaM5RecvArmC_cost_le S F false))
    (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; unfold cpaM5ArmB0; omega)
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5RegisterB_cost_le false _ _)
      (Nat.le_of_eq (m5RegisterB_r64_eq false _ _)) (by unfold cpaM5ArmB0; omega))))
    (by unfold cpaM5ArmB0; omega)

theorem cpaM5KindHandlePreC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreC S F).cost ≤
      172050 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  unfold cpaM5KindHandlePreC
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := cpaM5ArmB0 S F + 4)
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5InitPrin1KeyB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5InitPrin1KeyB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega)))
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5CorruptB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5CorruptB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega)))
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5GenSpkB_cost_le false F.K_on _ _)
      (m5GenSpkB_r64_le false F.K_on _ _) (by unfold cpaM5ArmB0; omega)))
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5GenOpkB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5GenOpkB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega)))
    (cpaM5SendPreArmC_cost_le S F true)
    (cpaM5SendPreArmC_cost_le S F false)
    (cpaM5WrapInl_cost_le (cpaM5RecvArmC_cost_le S F true))
    (cpaM5WrapInl_cost_le (cpaM5RecvArmC_cost_le S F false))
    ((cpaM5WrapInl_cost_le (cpaM5RoArmC_cost_le F.K_cap)).trans (by unfold cpaM5ArmB0; omega))
    ((cpaM5WrapInl_cost_le (cpaM5RoRootArmC_cost_le F.K_cap)).trans (by unfold cpaM5ArmB0; omega))
    (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; unfold cpaM5ArmB0; omega)
    (cpaM5WrapInl_cost_le (cpaM5BaseArmC_cost_le S F _ (m5RegisterB_cost_le false _ _)
      (Nat.le_of_eq (m5RegisterB_r64_eq false _ _)) (by unfold cpaM5ArmB0; omega))))
    (by simp only [Expr.cost]; unfold cpaM5ArmB0; omega)

theorem cpaM5KindHandlePreC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * min F.K_on S.N_dh + 18 := by
  change _ ≤ cpaM5ArmQ0 S F
  unfold cpaM5KindHandlePreC
  exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cpaM5WrapInl_queries_le (cpaM5BaseArmC_queries_le S F _ 1
      (m5InitPrin1KeyB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQ0; omega)))
    (cpaM5WrapInl_queries_le (cpaM5BaseArmC_queries_le S F _ 0
      (Nat.le_of_eq (m5CorruptB_prim_eq false F.K_on _ _)) (by unfold cpaM5ArmQ0; omega)))
    (cpaM5WrapInl_queries_le (cpaM5BaseArmC_queries_le S F _ 4
      (m5GenSpkB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQ0; omega)))
    (cpaM5WrapInl_queries_le (cpaM5BaseArmC_queries_le S F _ 1
      (m5GenOpkB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQ0; omega)))
    (cpaM5SendPreArmC_queries_le S F true)
    (cpaM5SendPreArmC_queries_le S F false)
    (cpaM5WrapInl_queries_le (cpaM5RecvArmC_queries_le S F true))
    (cpaM5WrapInl_queries_le (cpaM5RecvArmC_queries_le S F false))
    (cpaM5WrapInl_queries_le (by rw [cpaM5RoArmC_queries_zero]; exact Nat.zero_le _))
    (cpaM5WrapInl_queries_le (by rw [cpaM5RoRootArmC_queries_zero]; exact Nat.zero_le _))
    (by simp only [Comp.queries]; exact Nat.zero_le _)
    (cpaM5WrapInl_queries_le (cpaM5BaseArmC_queries_le S F _ 2
      (m5RegisterB_prim_le false _ _) (by unfold cpaM5ArmQ0; omega)))

theorem cpaM5KindHandlePostC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (cpaM5KindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 := by
  unfold cpaM5KindHandlePostC
  refine le_trans (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₁ := 4420 * bits F.K_cap + 1600) hk
    ((cpaM5RoArmC_cost_le F.K_cap).trans (by omega))
    ((cpaM5RoRootArmC_cost_le F.K_cap).trans (by omega))) (by omega)

theorem cpaM5KindHandlePostC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (cpaM5KindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      172050 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  unfold cpaM5KindHandlePostC
  refine le_trans (dispatchAuthQ_v1_costAt_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₀ := cpaM5ArmB0 S F) hk
    (cpaM5BaseArmC_cost_le S F _ (m5InitPrin1KeyB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5InitPrin1KeyB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega))
    (cpaM5BaseArmC_cost_le S F _ (m5CorruptB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5CorruptB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega))
    (cpaM5BaseArmC_cost_le S F _ (m5GenSpkB_cost_le false F.K_on _ _)
      (m5GenSpkB_r64_le false F.K_on _ _) (by unfold cpaM5ArmB0; omega))
    (cpaM5BaseArmC_cost_le S F _ (m5GenOpkB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5GenOpkB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega))
    (cpaM5SendPostArmC_cost_le S F true)
    (cpaM5SendPostArmC_cost_le S F false)
    (cpaM5RecvArmC_cost_le S F true)
    (cpaM5RecvArmC_cost_le S F false)
    (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; unfold cpaM5ArmB0; omega)
    (cpaM5BaseArmC_cost_le S F _ (m5RegisterB_cost_le false _ _)
      (Nat.le_of_eq (m5RegisterB_r64_eq false _ _)) (by unfold cpaM5ArmB0; omega)))
    (by unfold cpaM5ArmB0; omega)

theorem cpaM5KindHandlePostC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostC S F).cost ≤
      172050 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  unfold cpaM5KindHandlePostC
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := cpaM5ArmB0 S F)
    (cpaM5BaseArmC_cost_le S F _ (m5InitPrin1KeyB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5InitPrin1KeyB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega))
    (cpaM5BaseArmC_cost_le S F _ (m5CorruptB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5CorruptB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega))
    (cpaM5BaseArmC_cost_le S F _ (m5GenSpkB_cost_le false F.K_on _ _)
      (m5GenSpkB_r64_le false F.K_on _ _) (by unfold cpaM5ArmB0; omega))
    (cpaM5BaseArmC_cost_le S F _ (m5GenOpkB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5GenOpkB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmB0; omega))
    (cpaM5SendPostArmC_cost_le S F true)
    (cpaM5SendPostArmC_cost_le S F false)
    (cpaM5RecvArmC_cost_le S F true)
    (cpaM5RecvArmC_cost_le S F false)
    ((cpaM5RoArmC_cost_le F.K_cap).trans (by unfold cpaM5ArmB0; omega))
    ((cpaM5RoRootArmC_cost_le F.K_cap).trans (by unfold cpaM5ArmB0; omega))
    (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; unfold cpaM5ArmB0; omega)
    (cpaM5BaseArmC_cost_le S F _ (m5RegisterB_cost_le false _ _)
      (Nat.le_of_eq (m5RegisterB_r64_eq false _ _)) (by unfold cpaM5ArmB0; omega)))
    (by simp only [Expr.cost]; unfold cpaM5ArmB0; omega)

theorem cpaM5KindHandlePostC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * min F.K_on S.N_dh + 18 := by
  change _ ≤ cpaM5ArmQ0 S F
  unfold cpaM5KindHandlePostC
  exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cpaM5BaseArmC_queries_le S F _ 1
      (m5InitPrin1KeyB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQ0; omega))
    (cpaM5BaseArmC_queries_le S F _ 0
      (Nat.le_of_eq (m5CorruptB_prim_eq false F.K_on _ _)) (by unfold cpaM5ArmQ0; omega))
    (cpaM5BaseArmC_queries_le S F _ 4
      (m5GenSpkB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQ0; omega))
    (cpaM5BaseArmC_queries_le S F _ 1
      (m5GenOpkB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQ0; omega))
    (cpaM5SendPostArmC_queries_le S F true)
    (cpaM5SendPostArmC_queries_le S F false)
    (cpaM5RecvArmC_queries_le S F true)
    (cpaM5RecvArmC_queries_le S F false)
    (by
      have h := cpaM5RoArmC_queries_zero F.K_cap (Γ := [(authCodec S).Q])
      change (cpaM5RoArmC F.K_cap (Γ := [(authCodec S).Q])).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
      rw [h]; exact Nat.zero_le _)
    (by
      have h := cpaM5RoRootArmC_queries_zero F.K_cap (Γ := [(authCodec S).Q])
      change (cpaM5RoRootArmC F.K_cap (Γ := [(authCodec S).Q])).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
      rw [h]; exact Nat.zero_le _)
    (by simp only [Comp.queries]; exact Nat.zero_le _)
    (cpaM5BaseArmC_queries_le S F _ 2
      (m5RegisterB_prim_le false _ _) (by unfold cpaM5ArmQ0; omega))

/-! ## Section 4: Top-Level `aeadCpaM5_1KeyKindProg` Exported Theorems -/

theorem aeadCpaM5_1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  obtain ⟨hbOn, hbRo, hbSend, hbDh, hbAvl⟩ := ofBudget_cpa_size_bits S b
  have hB1 := cpaM5BaseArmC_size_le (fun mst u => m5InitPrin1KeyB false F.K_on mst u)
    (Γ := [authQueryAtomicTy])
    (m5InitPrin1KeyB_size_le false F.K_on _ _).1 (m5InitPrin1KeyB_size_le false F.K_on _ _).2
  have hB2 := cpaM5BaseArmC_size_le (fun mst u => m5CorruptB false F.K_on mst u)
    (Γ := [authQueryAtomicTy])
    (m5CorruptB_size_le false F.K_on _ _).1 (m5CorruptB_size_le false F.K_on _ _).2
  have hB3 := cpaM5BaseArmC_size_le (fun mst x => m5GenSpkB false F.K_on mst x)
    (Γ := [authQueryAtomicTy])
    (m5GenSpkB_size_le false F.K_on _ _).1 (m5GenSpkB_size_le false F.K_on _ _).2
  have hB4 := cpaM5BaseArmC_size_le (fun mst x => m5GenOpkB false F.K_on mst x)
    (Γ := [authQueryAtomicTy])
    (m5GenOpkB_size_le false F.K_on _ _).1 (m5GenOpkB_size_le false F.K_on _ _).2
  have hB12 := cpaM5BaseArmC_size_le (fun mst sk => m5RegisterB false mst sk)
    (Γ := [authQueryAtomicTy])
    (m5RegisterB_size_le false _ _).1 (m5RegisterB_size_le false _ _).2
  have hRcvT := cpaM5RecvArmC_size_le S F true (Γ := [authQueryAtomicTy])
  have hRcvF := cpaM5RecvArmC_size_le S F false (Γ := [authQueryAtomicTy])
  have hRo := cpaM5RoArmC_size_le F.K_cap (Γ := [authQueryAtomicTy])
  have hRoR := cpaM5RoRootArmC_size_le F.K_cap (Γ := [authQueryAtomicTy])
  have hqE : (Expr.var (.succ .zero) :
      Expr pqAtomicOps [m5CpaShadowStTy, (authCodec S).Q] _).size = 1 := rfl
  have hPost : (cpaM5KindHandlePostC S F).size ≤
      225000 + 440 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
    have hRev : (Comp.ret (.pair aNoneAtomicE .v1) :
        Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStTy, (authCodec S).Q]
          (.prod (authCodec S).R m5CpaShadowStTy)).size ≤ 35 := by
      simp only [aNoneAtomicE, Comp.size, Expr.size, Expr.v1]; omega
    unfold cpaM5KindHandlePostC
    refine le_trans (dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.le_of_eq hqE) hB1) hB2) hB3) hB4)
      (cpaM5SendPostArmC_size_le S F true)) (cpaM5SendPostArmC_size_le S F false))
      hRcvT) hRcvF) hRo) hRoR) hRev) hB12) 21) (by omega)
  have hPre : (cpaM5KindHandlePreC S F).size ≤
      225100 + 440 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
    have hRev : (Comp.ret (.inl (.pair aNoneAtomicE .v1)) :
        Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStTy, (authCodec S).Q]
          m5CpaPreAtomTy).size ≤ 36 := by
      simp only [aNoneAtomicE, Comp.size, Expr.size, Expr.v1]; omega
    unfold cpaM5KindHandlePreC
    refine le_trans (dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.le_of_eq hqE) (cpaM5WrapInl_size_le hB1))
      (cpaM5WrapInl_size_le hB2)) (cpaM5WrapInl_size_le hB3))
      (cpaM5WrapInl_size_le hB4))
      (cpaM5SendPreArmC_size_le S F true)) (cpaM5SendPreArmC_size_le S F false))
      (cpaM5WrapInl_size_le hRcvT)) (cpaM5WrapInl_size_le hRcvF))
      (cpaM5WrapInl_size_le hRo)) (cpaM5WrapInl_size_le hRoR)) hRev)
      (cpaM5WrapInl_size_le hB12)) 21) (by omega)
  have hInit := cpaM5KindInitC_size_le S b
  have hDone := cpaM5KindChDoneC_size_le
  have hRes := cpaM5KindResumeC_size_le S
  have hFin := cpaM5KindFinishC_size_le S F
  have hBud : reductionSizeBudget = 2 ^ 24 := rfl
  change (cpaM5KindInitC S b).size + (cpaM5KindHandlePreC S F).size +
      cpaM5KindChDoneC.size + (cpaM5KindResumeC S).size +
      (cpaM5KindHandlePostC S F).size + (cpaM5KindFinishC S F).size ≤
    reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)
  dsimp only [F] at *
  rw [hBud]
  omega

theorem aeadCpaM5_1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  set F := AuthKindFuels.ofBudget S b
  have hInit := cpaM5KindInitC_cost_le S b
  have hPre := cpaM5KindHandlePreC_cost_le S F
  have hPost := cpaM5KindHandlePostC_cost_le S F
  have hDone := cpaM5KindChDoneC_cost_le
  have hRes := cpaM5KindResumeC_cost_le S
  have hFin := cpaM5KindFinishC_cost_le S F
  have hBits := ofBudget_bits_K_cap_le S b
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hMdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdhQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hMdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 :=
    Nat.pow_le_pow_left hMdh 2
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _)
  change (cpaM5KindInitC S b).cost +
      b.q_total * max 1 (max (cpaM5KindHandlePreC S F).cost (cpaM5KindHandlePostC S F).cost + 32) +
      max cpaM5KindChDoneC.cost (cpaM5KindResumeC S).cost +
      (cpaM5KindFinishC S F).cost ≤
    498016 * (b.q_total + 1) * (b.q_total + 1) +
      2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
      2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 11 * (min b.q_total S.N_dh) ^ 2 +
      2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot
  generalize (cpaM5KindInitC S b).cost = cInit at hInit ⊢
  generalize (cpaM5KindHandlePreC S F).cost = cPre at hPre ⊢
  generalize (cpaM5KindHandlePostC S F).cost = cPost at hPost ⊢
  generalize cpaM5KindChDoneC.cost = cDone at hDone ⊢
  generalize (cpaM5KindResumeC S).cost = cRes at hRes ⊢
  generalize (cpaM5KindFinishC S F).cost = cFin at hFin ⊢
  generalize bits F.K_cap = bCap at hBits hPre hPost
  generalize min F.K_on S.N_dh = kMdh at hMdh hMdhSq hPre hPost hFin
  generalize F.K_on = kOn at hKon hKonSq hPre hPost hFin
  generalize F.K_ro = kRo at hKro hPre hPost
  generalize min b.q_total S.N_dh = mDh at hMdh hMdhQ hMdhSq ⊢
  generalize min b.q_total S.N_sess_tot = mSess
  generalize Nat.log 2 S.N_dh = lDh
  generalize Nat.log 2 S.N_sess_tot = lSess at hInit ⊢
  have hMax1 : max 1 (max cPre cPost + 32) ≤
      199682 + 24257 * b.q_total + 32768 * mDh := by omega
  have hMulH := Nat.mul_le_mul_left b.q_total hMax1
  have hMaxDR : max cDone cRes ≤ 37000 := by omega
  generalize max 1 (max cPre cPost + 32) = mArm at hMulH ⊢
  generalize max cDone cRes = mDR at hMaxDR ⊢
  have hLog : 2 * lSess ≤ 2 ^ 10 * (b.q_total + 1) * (lDh + lSess) := by nlinarith
  have hSessNonneg : 0 ≤ 2 ^ 8 * mDh * mSess := Nat.zero_le _
  nlinarith

theorem aeadCpaM5_1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  set F := AuthKindFuels.ofBudget S b
  have hInit := cpaM5KindInitC_queries_eq S b
  have hPre := cpaM5KindHandlePreC_queries_le S F
  have hPost := cpaM5KindHandlePostC_queries_le S F
  have hDone := cpaM5KindChDoneC_queries_eq
  have hRes := cpaM5KindResumeC_queries_eq S
  have hFin := cpaM5KindFinishC_queries_le S F
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  change (cpaM5KindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight +
      b.q_total * max
        ((cpaM5KindHandlePreC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        ((cpaM5KindHandlePostC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) +
      max (cpaM5KindChDoneC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        ((cpaM5KindResumeC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) +
      (cpaM5KindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
    16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12)
  rw [hInit, hDone, hRes]
  have hMax0 : max (0 : ℕ) 0 = 0 := rfl
  rw [hMax0]
  have hMaxH : max
      ((cpaM5KindHandlePreC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
      ((cpaM5KindHandlePostC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) ≤
      26 * S.N_dh + 18 := by omega
  have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
  nlinarith

theorem aeadCpaM5_1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRed2BlockBounded S b ℓ (aeadCpaM5_1KeyKindProg S b) :=
  gred2BlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost S b ℓ (aeadCpaM5_1KeyKindProg S b)
    (aeadCpaM5_1KeyKindProg_totalCost_le_stepCostBudget S b)
    (aeadCpaM5_1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (aeadCpaM5_1KeyKindProg_fix S b)

theorem aeadCpaM5_1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine twoStageCostBoundedByKind_fin2_of_armCosts (aeadCpaM5_1KeyKindProg S b)
    authQueryKind (authKindCounts b)
    (cpaM5KindHandlePreC_costAt_kind0_le S (AuthKindFuels.ofBudget S b))
    (cpaM5KindHandlePostC_costAt_kind0_le S (AuthKindFuels.ofBudget S b))
    (cpaM5KindHandlePreC_costAt_kind1_le S (AuthKindFuels.ofBudget S b))
    (cpaM5KindHandlePostC_costAt_kind1_le S (AuthKindFuels.ofBudget S b))
    ?_
  dsimp only [aeadCpaM5_1KeyKindProg]
  set F := AuthKindFuels.ofBudget S b
  have hInit := cpaM5KindInitC_cost_le S b
  have hDone := cpaM5KindChDoneC_cost_le
  have hRes := cpaM5KindResumeC_cost_le S
  have hFin := cpaM5KindFinishC_cost_le S F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
  have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
      F.M_on * (8500 * bits F.K_cap + 2100) ≤
    2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      924 * F.M_on ^ 2 + 308 * F.M_on := avl_split_budget_le F.M_on F.M_off
  have hQ0 : authKindCounts b 0 = F.M_on := rfl
  have hQ1 : authKindCounts b 1 = F.M_off := rfl
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hQ0, hQ1, hCodec, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
  rw [hMdh, hKon] at hFin ⊢
  have hOn : F.M_on * (172050 + 5400 * F.M_on + 42300 * F.M_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) + 32) ≤
      F.M_on * (172082 + 15757 * F.M_on + 32768 * F.M_dh + 825 * F.M_off +
        (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤
      F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by omega)
  have hMaxDR : max cpaM5KindChDoneC.cost (cpaM5KindResumeC S).cost ≤ 37000 :=
    Nat.max_le.mpr ⟨hDone.trans (by omega), hRes⟩
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
  change (cpaM5KindInitC S b).cost + _ + _ + max cpaM5KindChDoneC.cost (cpaM5KindResumeC S).cost +
      (cpaM5KindFinishC S F).cost ≤
    498016 * (F.M_on + 1) * (F.M_on + 1) +
      2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      2 ^ 13 * F.M_off * F.M_on +
      2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  have hLog : 2 * Nat.log 2 S.N_sess_tot ≤
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by nlinarith
  have hSessNonneg : 0 ≤ 2 ^ 8 * F.M_dh * F.M_sess := Nat.zero_le _
  grw [hInit, hMaxDR, hFin]
  clear * - hAvl hOn hOff hLog hSessNonneg
  nlinarith

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost
