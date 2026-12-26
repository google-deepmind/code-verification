/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrf
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHm
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedFixed
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Per-Reduction `pqAtomicOps` PRF Bounds and Fuel Fold Lemmas

Proves fuel and bit-length bounds for `AuthKindFuels.ofBudget`, together with kind-split `costAt`,
static `cost`, primitive-query, and `CostedReduction.size` bounds over `pqAtomicOps` for
`prfCk1KeyKindProg`, `prfMsgKeys1KeyKindProg`, and `prfHmac1KeyKindProg`. Exports shared
`AtomicCsq` / `Leg5` / `BaseRoCsq` / `coreDispatch_csq` / `liftSync_csq` / `ckOnline_csq`
combinators consumed by `AuthCoreKCostH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost

open _root_.ReductionDsl (
  Ty Var Comp Expr Iface pqAtomicSig pqAtomicOps PB bits bits_mono reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle PSamp B msgKeyPrfOracle hmacPrfOracle
  primIfacePrimQueryWeight chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Security (
  stepCostBudget authQueryKind authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface TagLift embedTy mapComp compRename compLitSize exprLitSize
  tlAuthPrim tlPrfMk tlPrfHmac aiAuthPrim aiPrfMk aiPrfHmac
  tlAuthPrim_primW tlAuthPrim_sizeLe tlPrfMk_sizeLe tlPrfHmac_sizeLe
  mapComp_cost_two_mul_le mapComp_cost_eleven_mul_le mapComp_queries_le mapComp_size_le
  exprRename_cost exprRename_size compRename_cost compRename_queries compRename_size
  sampR64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT RSF Ext v letV bindV liftPrimComp primW primWS mkPrimW mkWS chalPrimW
  authHybridStateFixedTy prfCkStTy prfMkStTy prfMkCoreTy prfMkStepPreTy
  msgKeysTy recvQTy preKeyMsgTy preparedAuthRecvTy drKeyTy
  authMkSaltCacheTy recvFinishTagTy recvFinishResTy
  prfCkInitDslK prfCkFinishDsl prfMsgKeysInitDslK prfMsgKeysFinishDsl
  prfCkFinishDsl_cost prfCkFinishDsl_queries
  prfMsgKeysFinishDsl_cost prfMsgKeysFinishDsl_queries_prim
  finishAuthRecvMkC recvFinishTagRunC
  cost_letC queries_letC cost_liftPrimComp queries_liftPrimComp_mkPrim)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  hmStTy hmPreTy hmInitCK hmFinishC
  hmInitCK_cost_le hm_finish_cost hmInitCK_queries_prim hm_finish_queries_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE aNoneAtomicE fixedRoCacheE fixedRootRoCacheE
  syncFixedShadowRespC syncRoBothC authSendQAtomicTy authRecvQAtomicTy authFixedAtomicTy
  authFixedShadowStTy authRespAtomicTy initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB
  genOpkFixedKB registerFixedKB roFixedShadowArmC roRootFixedShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (
  prfCkKindInitC prfCkKindHandleC prfCkKindFinishC prfCk1KeyKindProg
  ckRebuildE ckBaseArmC liftAuthPrim1 dropShadow0 dropShadow1
  prfMkKindInitC prfMkKindHandleC prfMkKindFinishC prfMsgKeys1KeyKindProg
  mkRebuildE mkBaseArmC liftPrfMk1 mkPostRunC
  prfHmacKindInitC prfHmacKindHandleC prfHmacKindFinishC prfHmac1KeyKindProg
  hmRebuildE hmBaseArmC liftPrfHmac1 hmPostRunC authMkRecvPreKB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrf (
  authCkSendKB_cost_le authCkSendKB_r64_le authCkSendKB_queries_prim_le
  authCkSendKB_size_le authCkSendKB_litSize_le
  authCkRecvKB_cost_le authCkRecvKB_r64_le authCkRecvKB_queries_prim_le
  authCkRecvKB_size_le authCkRecvKB_litSize_le
  authMkSendPreKB_cost_le authMkSendPreKB_r64_le authMkSendPreKB_queries_prim_le
  authMkSendPreKB_size_le authMkSendPreKB_litSize_le
  authMkRecvPreKB_cost_le authMkRecvPreKB_r64_le authMkRecvPreKB_queries_prim_le
  authMkRecvPreKB_litSize_le
  brPrf_finishAuthRecvMkC_cost_tight brPrf_recvFinishTagRunC_size brPrf_recvFinishTagRunC_litSize)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHm (
  hmSendKC_cost_le hmSendKC_r64_le hmSendKC_queries_prim_le
  hmSendKC_size_le hmSendKC_litSize_le
  hmRecvKC_cost_le hmRecvKC_r64_le hmRecvKC_queries_prim_le
  hmRecvKC_size_le hmRecvKC_litSize_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslSizeSpec litSpec
  comp_cost_eq_astW comp_queries_eq_astW comp_size_eq_astM comp_lit_le_astM
  v_cost v_size v_litSize)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
  _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## §1. `AuthKindFuels.ofBudget` Cap, Fuel, and Bit-Length Bounds -/

section BudgetFuels

theorem ofBudget_K_cap_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 :=
  PqAstSpecs.ofBudget_K_cap_le S b

theorem ofBudget_bits_K_cap_le_bits (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ bits b.q_total + 2 :=
  PqAstSpecs.ofBudget_bits_K_cap_le_bits S b

theorem ofBudget_bits_K_cap_le (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ b.q_total + 3 :=
  PqAstSpecs.ofBudget_bits_K_cap_le S b

theorem ofBudget_K_on_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total :=
  PqAstSpecs.ofBudget_K_on_le S b

theorem ofBudget_K_on1_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_on1 ≤ b.q_total :=
  PqAstSpecs.ofBudget_K_on1_le S b

theorem ofBudget_M_dh_le_M_on (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).M_dh ≤ (AuthKindFuels.ofBudget S b).M_on :=
  Nat.min_le_left _ _

theorem ofBudget_M_sess_le_M_on (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).M_sess ≤ (AuthKindFuels.ofBudget S b).M_on :=
  Nat.min_le_left _ _

theorem min_K_on_N_dh_le_K_on (S : Setup) (F : AuthKindFuels) :
    min F.K_on S.N_dh ≤ F.K_on :=
  Nat.min_le_left _ _

theorem ofBudget_size_bits (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧
      bits (min b.q_total S.N_sess_tot) ≤ B ∧
      bits (min b.q_total S.N_recv_tot + 1) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧
      bits (4 * min F.K_on S.N_dh) ≤ B + 3 ∧
      bits (avlHeightCap F.K_cap) ≤ B := by
  dsimp only
  rcases PqAstSpecs.ofBudget_size_bits_m5 S b with ⟨hkon, hkro, _, hmdh, havl⟩
  have hsess : bits (min b.q_total S.N_sess_tot) ≤ bits (stepCostBudget S b) :=
    (bits_mono (Nat.min_le_left _ _)).trans (PqAstSpecs.bits_le_bits_stepCostBudget S b (by omega))
  have hrecv : bits (min b.q_total S.N_recv_tot + 1) ≤ bits (stepCostBudget S b) := by
    have hm : min b.q_total S.N_recv_tot ≤ b.q_total := Nat.min_le_left _ _
    exact PqAstSpecs.bits_le_bits_stepCostBudget S b (by omega)
  exact ⟨hkon, hkro, hsess, hrecv, hmdh,
    (AuthCoreKBranchCostHm.bits_four_min_le _ _).trans (by omega), havl⟩

end BudgetFuels

/-! ## §2. Shared `AtomicCsq`, `Leg5`, Dispatch, Sync, & Legacy Metric Helpers -/

/-- Bundled `(cost, queries, size)` upper bounds for an atomic `pqAtomicOps` computation, shared
across all three PRF families and `AuthCoreKCostH`. Kept as a `structure` so `whnf` never unfolds
into `Comp.queries` during handler unification. -/
structure AtomicCsq {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {r : Ty pqAtomicSig}
    (w : I.Tag → ℕ) (c : Comp pqAtomicOps I Γ r) (BC BQ BS : ℕ) : Prop where
  /-- Static AST cost bound. -/
  cost_le : c.cost ≤ BC
  /-- Weighted primitive-query bound. -/
  queries_le : c.queries w samplerZeroQueryWeight ≤ BQ
  /-- Static AST size bound. -/
  size_le : c.size ≤ BS

/-- Bundled 5-metric syntactic upper bounds (`cost`, `.random64` samples, primitive queries, AST
`size`, and `compLitSize`) on a legacy `pqxdhOps` computation, shared with `AuthCoreKCostH`. -/
structure Leg5 {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {r : Ty pqSig} (c : Comp pqxdhOps I Γ r)
    (w : I.Tag → ℕ) (ws wsR : I.smp.Samp → ℕ) (C R Q Z L : ℕ) : Prop where
  /-- Static AST cost bound. -/
  cost_le : c.cost ≤ C
  /-- `.random64` sample-count bound. -/
  r64_le : c.queries (fun _ => 0) wsR ≤ R
  /-- Weighted primitive-query bound. -/
  queries_le : c.queries w ws ≤ Q
  /-- Static AST size bound. -/
  size_le : c.size ≤ Z
  /-- Literal-payload size bound. -/
  lit_le : compLitSize c ≤ L

/-- Pure `letV` step adding `d + 2` to `cost` and `size` when `e` has cost/size `≤ d` and zero
literals (default `d = 8`), shared with `AuthCoreKCostH`. -/
theorem leg5_letV_p {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a r : PT} {w : I.Tag → ℕ} {ws wsR : I.smp.Samp → ℕ}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) r}
    {C R Q Z L : ℕ} (hk : Leg5 (k .zero) w ws wsR C R Q Z L) (d : ℕ := 8)
    (he : e.cost ≤ d ∧ e.size ≤ d ∧ exprLitSize e = 0 := by
      simp [Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize]) :
    Leg5 (letV e k) w ws wsR (C + (d + 2)) R Q (Z + (d + 2)) L := by
  rcases hk with ⟨hC, hR, hQ, hZ, hL⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [letV, cost_letC]
    omega
  · simpa only [letV, queries_letC] using hR
  · simpa only [letV, queries_letC] using hQ
  · simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size]
    omega
  · simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize]
    omega

/-- Sequential `bindV` composition for `Leg5` bounds, shared with `AuthCoreKCostH`. -/
theorem leg5_bindV {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {a r : Ty pqSig} {w : I.Tag → ℕ} {ws wsR : I.smp.Samp → ℕ}
    {m : Comp pqxdhOps I Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) r}
    {C1 R1 Q1 Z1 L1 C2 R2 Q2 Z2 L2 : ℕ}
    (hm : Leg5 m w ws wsR C1 R1 Q1 Z1 L1) (hk : Leg5 (k .zero) w ws wsR C2 R2 Q2 Z2 L2) :
    Leg5 (bindV m k) w ws wsR (C1 + C2 + 1) (R1 + R2) (Q1 + Q2) (Z1 + Z2 + 1) (L1 + L2) := by
  rcases hm with ⟨mC, mR, mQ, mZ, mL⟩
  rcases hk with ⟨kC, kR, kQ, kZ, kL⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [bindV, Comp.cost]
    omega
  · simp only [bindV, Comp.queries]
    omega
  · simp only [bindV, Comp.queries]
    omega
  · simp only [bindV, Comp.size]
    omega
  · simp only [bindV, compLitSize]
    omega

/-- Transports a `Leg5` bound across `liftPrimComp` for any challenger oracle `C`, shared with
`AuthCoreKCostH`. -/
theorem leg5_liftPrimComp {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {wsR wsR' : PSamp → ℕ} {c : Comp pqxdhOps pqPrimIface Γ t} {C0 R0 Q0 Z0 L0 : ℕ}
    (h : Leg5 c (fun _ => 1) (fun _ => 0) wsR C0 R0 Q0 Z0 L0)
    (hwsR : wsR' = wsR := by exact funext fun _ => rfl) :
    Leg5 (liftPrimComp (C := C) c) chalIfacePrimQueryWeight (fun _ => 0) wsR'
      C0 R0 Q0 Z0 L0 := by
  subst hwsR
  exact ⟨(cost_liftPrimComp c).le.trans h.cost_le,
   (PqAstSpecs.liftPrimComp_queries (C := C) (fun _ => 0) wsR' c).le.trans h.r64_le,
   (PqAstSpecs.liftPrimComp_queries (C := C) chalIfacePrimQueryWeight (fun _ => 0) c).le.trans
     h.queries_le,
   (PqAstSpecs.liftPrimComp_size c).le.trans h.size_le,
   (PqAstSpecs.liftPrimComp_litSize c).le.trans h.lit_le⟩

private theorem baseStep_leg5 {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {C R Q Z L : ℕ}
    (h : Leg5 (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
        (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
        (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _))
      (fun _ => 1) (fun _ => 0) (sampR64W rfl) C R Q Z L) :
    Leg5 (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x :
      Comp pqxdhOps pqPrimIface [.prod authHybridStateFixedTy arg] RSF)
      (fun _ => 1) (fun _ => 0) (sampR64W rfl) (C + 4 + 4) R Q (Z + 4 + 4) L :=
  leg5_letV_p (leg5_letV_p h 2) 2

theorem sampR64W_bool :
    sampR64W tlAuthPrim.hsmp PSamp.bool = 0 := rfl

theorem sampR64W_index (n : ℕ) :
    sampR64W tlAuthPrim.hsmp (PSamp.index n) = 0 := rfl

theorem queries_liftPrimComp_r64 :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      (liftPrimComp (C := msgKeyPrfOracle) c).queries
        (fun _ => 0) (sampR64W tlPrfMk.hsmp) =
      c.queries (fun _ => 0) (sampR64W tlAuthPrim.hsmp) :=
  fun c => PqAstSpecs.liftPrimComp_queries (C := msgKeyPrfOracle)
    (fun _ => 0) (sampR64W tlPrfMk.hsmp) c

theorem size_liftPrimComp :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      (liftPrimComp (C := msgKeyPrfOracle) c).size = c.size :=
  fun c => PqAstSpecs.liftPrimComp_size (C := msgKeyPrfOracle) c

theorem litSize_liftPrimComp :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      compLitSize (liftPrimComp (C := msgKeyPrfOracle) c) = compLitSize c :=
  fun c => PqAstSpecs.liftPrimComp_litSize (C := msgKeyPrfOracle) c

theorem queries_liftPrimComp_hm_r64 :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      (liftPrimComp (C := hmacPrfOracle) c).queries
        (fun _ => 0) (sampR64W tlPrfHmac.hsmp) =
      c.queries (fun _ => 0) (sampR64W tlAuthPrim.hsmp) :=
  fun c => PqAstSpecs.liftPrimComp_queries (C := hmacPrfOracle)
    (fun _ => 0) (sampR64W tlPrfHmac.hsmp) c

theorem queries_liftPrimComp_chalPrim
    (w : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag → ℕ)
    (w' : pqPrimIface.Tag → ℕ)
    (ws1 : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.smp.Samp → ℕ)
    (ws2 : pqPrimIface.smp.Samp → ℕ)
    (hw : ∀ g, w (Sum.inl g) = w' g)
    (hws : ∀ s, ws1 s = ws2 s) :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      (liftPrimComp (C := hmacPrfOracle) c).queries w ws1 = c.queries w' ws2 := by
  intro Γ t c
  rw [PqAstSpecs.liftPrimComp_queries (C := hmacPrfOracle) w ws1 c]
  have hw' : (fun g => w (Sum.inl g)) = w' := funext hw
  have hws' : ws1 = ws2 := funext hws
  erw [hw', hws']

theorem size_liftPrimComp_hm :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      (liftPrimComp (C := hmacPrfOracle) c).size = c.size :=
  fun c => PqAstSpecs.liftPrimComp_size (C := hmacPrfOracle) c

theorem litSize_liftPrimComp_hm :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      compLitSize (liftPrimComp (C := hmacPrfOracle) c) = compLitSize c :=
  fun c => PqAstSpecs.liftPrimComp_litSize (C := hmacPrfOracle) c

theorem letC_cost_step {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqSig T} {a r : Ty pqSig} {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ a) (body : Comp pqxdhOps I (a :: Γ) r)
    {B : ℕ} (hb : body.cost ≤ B) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e body).cost ≤
      e.cost + B + 2 := by
  rw [cost_letC]
  omega

theorem letC_size_step {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqSig T} {a r : Ty pqSig} {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ a) (body : Comp pqxdhOps I (a :: Γ) r)
    {B : ℕ} (hb : body.size ≤ B) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e body).size ≤
      e.size + B + 2 := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size]
  omega

theorem letC_litSize_step {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqSig T} {a r : Ty pqSig} {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ a) (body : Comp pqxdhOps I (a :: Γ) r)
    {B : ℕ} (hb : compLitSize body ≤ B) :
    compLitSize (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e body) ≤
      exprLitSize e + B := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize]
  omega

theorem dispatchAuthQ_size_of_bounds {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {r : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ AuthCoreK.authQueryAtomicTy)
    (a1 a2 : Comp pqAtomicOps I (Ty.nat :: Γ) r)
    (a3 : Comp pqAtomicOps I (Ty.nat.prod Ty.nat :: Γ) r)
    (a4 : Comp pqAtomicOps I (Ty.nat.prod (Ty.nat.prod Ty.nat) :: Γ) r)
    (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) r)
    (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) r)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) r)
    (a10 : Comp pqAtomicOps I ((PB 32).prod (PB 32) :: Γ) r)
    (a11 : Comp pqAtomicOps I (Ty.unit :: Γ) r)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) r)
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 B : ℕ}
    (h0 : qE.size ≤ b0) (h1 : a1.size ≤ b1) (h2 : a2.size ≤ b2) (h3 : a3.size ≤ b3)
    (h4 : a4.size ≤ b4) (h5 : a5.size ≤ b5) (h6 : a6.size ≤ b6) (h7 : a7.size ≤ b7)
    (h8 : a8.size ≤ b8) (h9 : a9.size ≤ b9) (h10 : a10.size ≤ b10) (h11 : a11.size ≤ b11)
    (h12 : a12.size ≤ b12)
    (hB : b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + 21 ≤ B) :
    (AuthCoreK.dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).size ≤ B := by
  have hd := AuthCoreKCostBase.dispatchAuthQ_size_le
    qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem finishAuthRecvMkC_cost_tight_aux (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 ck1_1 : Expr pqxdhOps Δ (B 32))
    (rc' : Expr pqxdhOps Δ .nat) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy)
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks).cost =
      drKey.cost + rk1.cost + ck1_1.cost + rc'.cost + cache'.cost + mks.cost +
      51172 + K * 39 + min K S.N_dh * 20010 :=
  brPrf_finishAuthRecvMkC_cost_tight S K msg prep drKey rk1 ck1_1 rc' cache' mks

theorem recvFinishTagRunC_size_aux (S : Setup) (K : Nat) {Γ₁ Δ : List PT}
    (tag : Var Γ₁ recvFinishTagTy) (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    (recvFinishTagRunC S K tag res?).size =
      res?.size + bits K + 4 * bits (min K S.N_dh) + 1864 :=
  brPrf_recvFinishTagRunC_size S K tag res?

theorem recvFinishTagRunC_litSize_aux (S : Setup) (K : Nat) {Γ₁ Δ : List PT}
    (tag : Var Γ₁ recvFinishTagTy) (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    compLitSize (recvFinishTagRunC S K tag res?) = exprLitSize res? :=
  brPrf_recvFinishTagRunC_litSize S K tag res?

private theorem syncRoBoth_fixed_csq {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} (w : I.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    AtomicCsq w (syncRoBothC (I := I) cap (fixedRoCacheE fhstE) (fixedRootRoCacheE fhstE) roBothE)
      (8500 * bits cap + 1894 + 2 * fhstE.cost + roBothE.cost) 0
      (3750 + 4 * bits (avlHeightCap cap) + 2 * fhstE.size + roBothE.size) := by
  have hL : ∀ {a b : Ty pqSig} (f : Expr pqxdhOps [a] b),
      (_root_.Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr f).cost + 1 ≤ 22 →
      (_root_.Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr f).size + 1 ≤ 22 →
      ∀ (argE : Expr pqAtomicOps Γ (embedTy a)),
        (AuthCoreK.liftExpr1 f argE).cost ≤ argE.cost + 22 ∧
        (AuthCoreK.liftExpr1 f argE).size ≤ argE.size + 22 := by
    intro _ _ f hc hs argE
    simp only [AuthCoreK.liftExpr1, Expr.cost, Expr.size, exprRename_cost, exprRename_size]
    omega
  have h1 : (fixedRoCacheE fhstE).cost ≤ fhstE.cost + 22 ∧ (fixedRoCacheE fhstE).size ≤ fhstE.size + 22 :=
    hL _ (by decide) (by decide) fhstE
  have h2 : (fixedRootRoCacheE fhstE).cost ≤ fhstE.cost + 22 ∧
      (fixedRootRoCacheE fhstE).size ≤ fhstE.size + 22 :=
    hL _ (by decide) (by decide) fhstE
  have hC := AuthCoreKCostBase.syncRoBothC_cost_le (I := I) cap
    (fixedRoCacheE fhstE) (fixedRootRoCacheE fhstE) roBothE
  have hS := AuthCoreKCostBase.syncRoBothC_size_le (I := I) cap
    (fixedRoCacheE fhstE) (fixedRootRoCacheE fhstE) roBothE
  have hQ := AuthCoreKCostBase.syncRoBothC_queries_zero (I := I) w samplerZeroQueryWeight cap
    (fixedRoCacheE fhstE) (fixedRootRoCacheE fhstE) roBothE
  exact ⟨by omega, by omega, by omega⟩

theorem syncRoBoth_fixed_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncRoBothC (I := pqPrfMkIface) cap
      (fixedRoCacheE fhstE) (fixedRootRoCacheE fhstE) roBothE).cost ≤
      8500 * bits cap + 1894 + 2 * fhstE.cost + roBothE.cost :=
  (syncRoBoth_fixed_csq (I := pqPrfMkIface) authChalIfacePrimQueryWeight cap fhstE roBothE).cost_le

theorem syncRoBoth_fixed_size_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncRoBothC (I := pqPrfMkIface) cap
      (fixedRoCacheE fhstE) (fixedRootRoCacheE fhstE) roBothE).size ≤
      3750 + 4 * bits (avlHeightCap cap) + 2 * fhstE.size + roBothE.size :=
  (syncRoBoth_fixed_csq (I := pqPrfMkIface) authChalIfacePrimQueryWeight cap fhstE roBothE).size_le

/-- Bundled `AtomicCsq` bounds for the 5 fixed base arms and both RO shadow arms of a PRF
handler, shared across `prfCk`, `prfMk`, `prfHmac`, and `AuthCoreKCostH`. -/
abbrev BaseRoCsq {ι : Type} {T : _root_.OracleSpec ι}
    (A : AtomicIface T) (w : A.toIface.Tag → ℕ) (S : Setup) (F : AuthKindFuels)
    (stTy : Ty pqAtomicSig)
    (baseArm : ∀ {arg : Ty pqSig},
      (∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF) →
      Comp pqAtomicOps A.toIface [embedTy arg, .prod stTy roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod stTy roBothAvlTy)))
    (extr : ∀ {a : Ty pqAtomicSig},
      Expr pqAtomicOps [a, .prod stTy roBothAvlTy, (authCodec S).Q] authFixedShadowStTy)
    (reb : ∀ {a : Ty pqAtomicSig},
      Expr pqAtomicOps [.prod authRespAtomicTy authFixedShadowStTy, a,
        .prod stTy roBothAvlTy, (authCodec S).Q] (.prod stTy roBothAvlTy))
    (bC bS rS1 rS2 : ℕ) : Prop :=
  AtomicCsq w (baseArm (fun fhst u => initPrin1KeyFixedKB F fhst u)) bC 4 bS ∧
  AtomicCsq w (baseArm (fun fhst u => corruptFixedKB F fhst u)) bC 4 bS ∧
  AtomicCsq w (baseArm (fun fhst x => genSpkFixedKB F fhst x)) bC 4 bS ∧
  AtomicCsq w (baseArm (fun fhst x => genOpkFixedKB F fhst x)) bC 4 bS ∧
  AtomicCsq w (baseArm (fun fhst sk => registerFixedKB fhst sk)) bC 4 bS ∧
  AtomicCsq w (Comp.bind (roFixedShadowArmC A F.K_cap extr .v0) (.ret (.pair (.fst .v0) reb)))
    (4420 * bits F.K_cap + 1630) 0 (rS1 + 2 * bits (avlHeightCap F.K_cap)) ∧
  AtomicCsq w (Comp.bind (roRootFixedShadowArmC A F.K_cap extr .v0) (.ret (.pair (.fst .v0) reb)))
    (4420 * bits F.K_cap + 1630) 0 (rS2 + 2 * bits (avlHeightCap F.K_cap))

/-- Bundled `(cost, queries, size)` and kind-1 `costAt` bounds for any 12-arm
`AuthCoreK.dispatchAuthQ (.var (.succ .zero))` handler over `pqAtomicOps` whose non-online arms
are lifted by `wrap` (`id` in `AuthCoreKCost`, `shadowArmC` in `AuthCoreKCostH`). -/
theorem coreDispatch_csq {ι : Type} {T : _root_.OracleSpec ι}
    (I : Iface pqAtomicSig T) {S : Setup} {σ0 σ : Ty pqAtomicSig}
    (w : I.Tag → ℕ)
    (wrap : ∀ {a : Ty pqAtomicSig},
      Comp pqAtomicOps I [a, σ0, (authCodec S).Q] (.prod (authCodec S).R σ0) →
      Comp pqAtomicOps I [a, σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    {ΔC ΔS : ℕ}
    (hWrap : ∀ {a : Ty pqAtomicSig}
      {m : Comp pqAtomicOps I [a, σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
      {BC BQ BS : ℕ},
      AtomicCsq w m BC BQ BS → AtomicCsq w (wrap m) (BC + ΔC) BQ (BS + ΔS))
    {a1 a2 : Comp pqAtomicOps I [.nat, σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
    {a3 : Comp pqAtomicOps I [.prod .nat .nat, σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
    {a4 : Comp pqAtomicOps I [.prod .nat (.prod .nat .nat), σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
    {a5 a6 : Comp pqAtomicOps I [authSendQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a7 a8 : Comp pqAtomicOps I [authRecvQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a9 : Comp pqAtomicOps I [PB 192, σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
    {a10 : Comp pqAtomicOps I [.prod (PB 32) (PB 32), σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
    {a12 : Comp pqAtomicOps I [PB 32, σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
    {bC bQ bS rC rS1 rS2 oC oQ oS1 oS2 BC BQ BS B1 : ℕ}
    (hBaseRo :
      AtomicCsq w a1 bC bQ bS ∧ AtomicCsq w a2 bC bQ bS ∧
      AtomicCsq w a3 bC bQ bS ∧ AtomicCsq w a4 bC bQ bS ∧
      AtomicCsq w a12 bC bQ bS ∧
      AtomicCsq w a9 rC 0 rS1 ∧ AtomicCsq w a10 rC 0 rS2)
    {h : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    (hh : h = AuthCoreK.dispatchAuthQ (.var (.succ .zero))
      (wrap a1) (wrap a2) (wrap a3) (wrap a4) a5 a6 a7 a8
      (wrap a9) (wrap a10) (wrap (.ret (.pair aNoneAtomicE .v1))) (wrap a12))
    (h56 : AtomicCsq w a5 oC oQ oS1 ∧ AtomicCsq w a6 oC oQ oS1)
    (h78 : AtomicCsq w a7 oC oQ oS2 ∧ AtomicCsq w a8 oC oQ oS2)
    (hC : max (bC + ΔC) (max (rC + ΔC) (max (40 + ΔC) oC)) + 22 ≤ BC)
    (hQ : max bQ oQ ≤ BQ)
    (hS : 5 * (bS + ΔS) + (rS1 + ΔS) + (rS2 + ΔS) + (25 + ΔS) + 2 * oS1 + 2 * oS2 + 22 ≤ BS)
    (hB1 : rC + ΔC + 20 ≤ B1) :
    AtomicCsq w h BC BQ BS ∧
    (∀ (s : σ.denote) (q : AuthQuery S), authQueryKind q = 1 →
      h.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B1) := by
  subst hh
  rcases hBaseRo with ⟨g1, g2, g3, g4, g12, g9, g10⟩
  rcases h56 with ⟨⟨c5, q5, s5⟩, ⟨c6, q6, s6⟩⟩
  rcases h78 with ⟨⟨c7, q7, s7⟩, ⟨c8, q8, s8⟩⟩
  rcases hWrap g1 with ⟨c1, q1, s1⟩
  rcases hWrap g2 with ⟨c2, q2, s2⟩
  rcases hWrap g3 with ⟨c3, q3, s3⟩
  rcases hWrap g4 with ⟨c4, q4, s4⟩
  rcases hWrap g9 with ⟨c9, q9, s9⟩
  rcases hWrap g10 with ⟨c10, q10, s10⟩
  rcases hWrap g12 with ⟨c12, q12, s12⟩
  rcases hWrap (a := .unit) (m := .ret (.pair aNoneAtomicE .v1)) (BC := 40) (BQ := 0) (BS := 25)
      ⟨(Nat.add_le_add_right (PqAstSpecs.aNoneAtomicE_cost_le (Γ := _)) 3).trans (by omega),
       by simp [Comp.queries],
       (Nat.add_le_add_right (PqAstSpecs.aNoneAtomicE_size_le (Γ := _)) 3).trans (by omega)⟩
    with ⟨c11, q11, s11⟩
  refine ⟨⟨?_, ?_, ?_⟩, fun s q hk =>
    (AuthCoreKCostBase.dispatchAuthQ_v1_costAt_kind1_le
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil (B₁ := rC + ΔC) hk c9 c10).trans (by omega)⟩
  · refine (AuthCoreKCostBase.dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _
      (B := max (bC + ΔC) (max (rC + ΔC) (max (40 + ΔC) oC)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
    all_goals try simp only [Expr.cost]
    all_goals omega
  · refine AuthCoreKCostBase.dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals omega
  · exact dispatchAuthQ_size_of_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ (b0 := 1) (by rfl)
      s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 (by omega)

/-- Uniform program AST-size rollup (`init + handle + finish ≤ reductionSizeBudget + 2^12 * bits`)
shared by all six `prf*1KeyKindProg{,H}_size_le` theorems. -/
theorem coreProg_size_le (S : Setup) (b : QueryBudget) {si sh sf : ℕ}
    (hi : si ≤ 10000 + 40 * bits (stepCostBudget S b))
    (hh : sh ≤ 1800000 + 3800 * bits (stepCostBudget S b))
    (hf : sf ≤ 10000 + 200 * bits (stepCostBudget S b)) :
    si + sh + sf ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hB : reductionSizeBudget = 2 ^ 24 := rfl
  rw [hB]
  omega

private theorem bits_succ_le_log_add_two {x y : ℕ} (h : x ≤ y) :
    bits (x + 1) ≤ Nat.log 2 y + 2 := by
  unfold bits
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 : Nat.log 2 (x + 1) ≤ Nat.log 2 (x * 2) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (x * 2) = Nat.log 2 x + 1 := Nat.log_mul_base (by omega) (by omega)
    have h3 : Nat.log 2 x ≤ Nat.log 2 y := Nat.log_mono_right h
    omega

private theorem lift1_cost_le_gen {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A) {a r : Ty pqSig}
    (c : Comp pqxdhOps I [a] r) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    {B R M : ℕ} (hc : c.cost ≤ B) (hr : c.queries (fun _ => 0) (sampR64W tl.hsmp) ≤ R)
    (hM : 3 * B + 78 * R ≤ 2 * M) :
    (Comp.bind (.ret e) (compRename dropShadow0 (mapComp tl c)) :
      Comp pqAtomicOps A.toIface Γ (embedTy r)).cost ≤ M + e.cost + 2 := by
  have hm := mapComp_cost_two_mul_le tl c
  have hrc := compRename_cost (dropShadow0 (Γ := Γ)) (mapComp tl c)
  simp only [Comp.cost]
  omega

private theorem lift1_size_le_gen {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A) (htl : tl.QuerySizeLe)
    {a r : Ty pqSig} (c : Comp pqxdhOps I [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) {S0 L0 : ℕ} (hs : c.size ≤ S0) (hl : compLitSize c ≤ L0) :
    (Comp.bind (.ret e) (compRename dropShadow0 (mapComp tl c)) :
      Comp pqAtomicOps A.toIface Γ (embedTy r)).size ≤ 10 * S0 + L0 + e.size + 2 := by
  have hm := mapComp_size_le tl htl c
  have hrs := compRename_size (dropShadow0 (Γ := Γ)) (mapComp tl c)
  simp only [Comp.size]
  omega

private theorem lift1_queries_le_gen {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A) {a r : Ty pqSig}
    (c : Comp pqxdhOps I [a] r) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.toIface.Tag → ℕ)
    (hw : ∀ {Δ} (g : I.Tag) (e' : Expr pqAtomicOps Δ (embedTy (I.dom g))),
      (tl.mapQuery g e').queries w' (fun _ => 0) ≤ w g)
    {Q : ℕ} (hq : c.queries w ws ≤ Q) :
    (Comp.bind (.ret e) (compRename dropShadow0 (mapComp tl c)) :
      Comp pqAtomicOps A.toIface Γ (embedTy r)).queries w' samplerZeroQueryWeight ≤ Q := by
  simp only [Comp.queries, Nat.zero_add]
  exact (compRename_queries _ _ _ _).le.trans ((mapComp_queries_le tl w ws w' hw c).trans hq)

private theorem lift1_csq {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (htl : tl.QuerySizeLe) {a r : Ty pqSig}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.toIface.Tag → ℕ)
    (hw : ∀ {Δ} (g : I.Tag) (e' : Expr pqAtomicOps Δ (embedTy (I.dom g))),
      (tl.mapQuery g e').queries w' (fun _ => 0) ≤ w g)
    {c : Comp pqxdhOps I [a] r} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) {B R Q S0 L0 MC MS : ℕ}
    (h : Leg5 c w ws (sampR64W tl.hsmp) B R Q S0 L0)
    (hC : 3 * B + 78 * R + 24 ≤ 2 * MC) (hS : 10 * S0 + L0 + 12 ≤ MS)
    (he : e.cost ≤ 10 ∧ e.size ≤ 10 := by
      simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2]) :
    AtomicCsq w' (Comp.bind (.ret e) (compRename dropShadow0 (mapComp tl c)) :
      Comp pqAtomicOps A.toIface Γ (embedTy r)) MC Q MS := by
  rcases h with ⟨cC, cR, cQ, cS, cL⟩
  exact ⟨(lift1_cost_le_gen tl c e cC cR (M := MC - 12) (by omega)).trans (by omega),
    lift1_queries_le_gen tl c e w ws w' hw cQ,
    (lift1_size_le_gen tl htl c e cS cL).trans (by omega)⟩

/-- Query-weight transport for `tlPrfMk` using canonical `chalIfacePrimQueryWeight`, shared with
`AuthCoreKCostH`. -/
theorem tlPrfMk_chalW {Δ} (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag)
    (e' : Expr pqAtomicOps Δ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g))) :
    (tlPrfMk.mapQuery g e').queries authChalIfacePrimQueryWeight (fun _ => 0) ≤
      chalIfacePrimQueryWeight g :=
  (PqAstSpecs.tlPrfMk_mkPrimW g e').trans (match g with | .inl _ => le_rfl | .inr _ => le_rfl)

/-- Query-weight transport for `tlPrfHmac` using canonical `chalIfacePrimQueryWeight`, shared with
`AuthCoreKCostH`. -/
theorem tlPrfHmac_chalW {Δ} (g : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag)
    (e' : Expr pqAtomicOps Δ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.dom g))) :
    (tlPrfHmac.mapQuery g e').queries authChalIfacePrimQueryWeight (fun _ => 0) ≤
      chalIfacePrimQueryWeight g :=
  (PqAstSpecs.tlPrfHmac_chalPrimW g e').trans (match g with | .inl _ => le_rfl | .inr _ => le_rfl)

private theorem bind_csq {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} {w : I.Tag → ℕ}
    {m1 : Comp pqAtomicOps I Γ a} {m2 : Comp pqAtomicOps I (a :: Γ) b} {c1 q1 s1 c2 q2 s2 : ℕ}
    (h1 : AtomicCsq w m1 c1 q1 s1) (h2 : AtomicCsq w m2 c2 q2 s2) :
    AtomicCsq w (.bind m1 m2) (c1 + c2 + 1) (q1 + q2) (s1 + s2 + 1) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add h1.cost_le h2.cost_le) 1,
   Nat.add_le_add h1.queries_le h2.queries_le,
   Nat.add_le_add_right (Nat.add_le_add h1.size_le h2.size_le) 1⟩

private theorem bind2_csq {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig} {w : I.Tag → ℕ}
    {m1 : Comp pqAtomicOps I Γ a} {m2 : Comp pqAtomicOps I (a :: Γ) b}
    {m3 : Comp pqAtomicOps I (b :: Γ) c} {c1 q1 s1 c2 q2 s2 c3 q3 s3 : ℕ}
    (h1 : AtomicCsq w m1 c1 q1 s1) (h2 : AtomicCsq w m2 c2 q2 s2) (h3 : AtomicCsq w m3 c3 q3 s3) :
    AtomicCsq w (.bind (.bind m1 m2) m3) (c1 + c2 + c3 + 2) (q1 + q2 + q3) (s1 + s2 + s3 + 2) := by
  rcases bind_csq (bind_csq h1 h2) h3 with ⟨hc, hq, hs⟩
  exact ⟨hc.trans (by omega), hq, hs.trans (by omega)⟩

/-- Parametric `AtomicCsq` bound composing a lifted challenger computation with the `syncRoBothC`
post-sync tail via `comb` (`Comp.bind` in `AuthCoreKCost`, `shadowBindC` in `AuthCoreKCostH`). -/
theorem liftSync_csq {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (htl : tl.QuerySizeLe) (w' : A.toIface.Tag → ℕ)
    (hw : ∀ {Δ} (g : (pqChalIface C).Tag) (e' : Expr pqAtomicOps Δ (embedTy ((pqChalIface C).dom g))),
      (tl.mapQuery g e').queries w' (fun _ => 0) ≤ chalIfacePrimQueryWeight g)
    (cap : ℕ) {Γ Γpre Γout : List (Ty pqAtomicSig)} {respTy stTy argTy argIn outIn : Ty pqSig}
    {retOut : Ty pqAtomicSig}
    {eArg : Expr pqAtomicOps Γpre (embedTy argIn)}
    {inner : Comp pqxdhOps (pqChalIface C) [argIn] outIn}
    {fhstE : Expr pqAtomicOps
      (embedTy (.prod respTy stTy) :: embedTy argTy :: .prod (embedTy stTy) roBothAvlTy :: Γ)
      authFixedAtomicTy}
    (comb : Comp pqAtomicOps A.toIface Γpre (embedTy outIn) →
      Comp pqAtomicOps A.toIface
        (embedTy (.prod respTy stTy) :: embedTy argTy :: .prod (embedTy stTy) roBothAvlTy :: Γ)
        (.prod (embedTy respTy) (.prod (embedTy stTy) roBothAvlTy)) →
      Comp pqAtomicOps A.toIface Γout retOut)
    {ΔC ΔS B R Q S0 L0 MC MS BC BQ BS : ℕ}
    (hComb : ∀ {m1 m2 c1 q1 s1 c2 q2 s2},
      AtomicCsq w' m1 c1 q1 s1 → AtomicCsq w' m2 c2 q2 s2 →
      AtomicCsq w' (comb m1 m2) (c1 + c2 + ΔC) (q1 + q2) (s1 + s2 + ΔS))
    (h : Leg5 inner chalIfacePrimQueryWeight (fun _ => 0) (sampR64W tl.hsmp) B R Q S0 L0)
    (hfe : fhstE.cost ≤ 10 ∧ fhstE.size ≤ 10 ∧ eArg.cost ≤ 10 ∧ eArg.size ≤ 10)
    (hMC : 3 * B + 78 * R + 24 ≤ 2 * MC) (hMS : 10 * S0 + L0 + 12 ≤ MS)
    (hC : MC + (8500 * bits cap + 1930) + ΔC ≤ BC) (hQ : Q ≤ BQ)
    (hS : MS + (3785 + 4 * bits (avlHeightCap cap)) + ΔS ≤ BS) :
    AtomicCsq w'
      (comb (Comp.bind (.ret eArg) (compRename dropShadow0 (mapComp tl inner)))
        (.bind (syncRoBothC (I := A.toIface) cap (fixedRoCacheE fhstE) (fixedRootRoCacheE fhstE) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))))
      BC BQ BS := by
  have hm := lift1_csq tl htl chalIfacePrimQueryWeight (fun _ => 0) w' hw eArg h hMC hMS
    ⟨hfe.2.2.1, hfe.2.2.2⟩
  rcases syncRoBoth_fixed_csq (I := A.toIface) w' cap fhstE (.snd .v2) with ⟨syC, syQ, syS⟩
  have hs : AtomicCsq w'
      (.bind (syncRoBothC (I := A.toIface) cap (fixedRoCacheE fhstE) (fixedRootRoCacheE fhstE) (.snd .v2))
        (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))
      (8500 * bits cap + 1930) 0 (3785 + 4 * bits (avlHeightCap cap)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at syC ⊢
      omega
    · simp only [Comp.queries, Nat.add_zero]
      omega
    · simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at syS ⊢
      omega
  rcases hComb hm hs with ⟨cC, cQ, cS⟩
  exact ⟨cC.trans (by omega), cQ.trans (by omega), cS.trans (by omega)⟩

/-- Parametric `AtomicCsq` bound for the `prfCk` online send/recv arms, shared between
`AuthCoreKCost` (`Comp.bind`) and `AuthCoreKCostH` (`shadowBind2C`). -/
theorem ckOnline_csq {S : Setup} {F : AuthKindFuels} {arg argIn outIn : Ty pqSig}
    {Γpre Γout : List (Ty pqAtomicSig)} {retOut : Ty pqAtomicSig}
    {eArg : Expr pqAtomicOps Γpre (embedTy argIn)}
    {inner : Comp pqxdhOps pqPrimIface [argIn] outIn}
    (comb : Comp pqAtomicOps pqAuthPrimIface Γpre (embedTy outIn) →
      Comp pqAtomicOps pqAuthPrimIface
        [embedTy RSF, embedTy arg, .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod authRespAtomicTy authFixedShadowStTy) →
      Comp pqAtomicOps pqAuthPrimIface
        [.prod authRespAtomicTy authFixedShadowStTy, embedTy arg,
          .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy)) →
      Comp pqAtomicOps pqAuthPrimIface Γout retOut)
    {ΔC ΔS B R Q Z L MC MS BC BQ BS : ℕ}
    (hComb : ∀ {m1 m2 m3 c1 q1 s1 c2 q2 s2 c3 q3 s3},
      AtomicCsq authPrimIfacePrimQueryWeight m1 c1 q1 s1 →
      AtomicCsq authPrimIfacePrimQueryWeight m2 c2 q2 s2 →
      AtomicCsq authPrimIfacePrimQueryWeight m3 c3 q3 s3 →
      AtomicCsq authPrimIfacePrimQueryWeight (comb m1 m2 m3)
        (c1 + c2 + c3 + ΔC) (q1 + q2 + q3) (s1 + s2 + s3 + ΔS))
    (h : Leg5 inner (fun _ => 1) (fun _ => 0) (sampR64W tlAuthPrim.hsmp) B R Q Z L)
    (he : eArg.cost ≤ 10 ∧ eArg.size ≤ 10)
    (hMC : 3 * B + 78 * R + 24 ≤ 2 * MC) (hMS : 10 * Z + L + 12 ≤ MS)
    (hC : MC + (8500 * bits F.K_cap + 2080) + ΔC ≤ BC) (hQ : Q ≤ BQ)
    (hS : MS + (3930 + 4 * bits (avlHeightCap F.K_cap)) + ΔS ≤ BS) :
    AtomicCsq authPrimIfacePrimQueryWeight
      (comb (liftAuthPrim1 inner eArg)
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))
      BC BQ BS := by
  have hm := lift1_csq tlAuthPrim tlAuthPrim_sizeLe primIfacePrimQueryWeight
    _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight authPrimIfacePrimQueryWeight
    tlAuthPrim_primW eArg h hMC hMS he
  let v0E : Expr pqAtomicOps
      [embedTy RSF, embedTy arg, .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q] _ := .v0
  have hSyC := AuthCoreKCostBase.syncFixedShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap v0E (.snd .v2)
  have hSyS := AuthCoreKCostBase.syncFixedShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap v0E (.snd .v2)
  have hSy : AtomicCsq authPrimIfacePrimQueryWeight
      (syncFixedShadowRespC (I := pqAuthPrimIface) F.K_cap v0E (.snd .v2))
      (8500 * bits F.K_cap + 2054) 0 (3904 + 4 * bits (avlHeightCap F.K_cap)) := by
    refine ⟨?_, le_of_eq (AuthCoreKCostBase.syncFixedShadowRespC_queries_zero _ _ _ _ _), ?_⟩
    · simp only [v0E, Expr.cost, Expr.v0, Expr.v2] at hSyC ⊢
      omega
    · simp only [v0E, Expr.size, Expr.v0, Expr.v2] at hSyS ⊢
      omega
  have hR : AtomicCsq authPrimIfacePrimQueryWeight
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))) :
        Comp pqAtomicOps pqAuthPrimIface
          [.prod authRespAtomicTy authFixedShadowStTy, embedTy arg,
            .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q]
          (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy)))
      26 0 26 :=
    ⟨by simp [Comp.cost, ckRebuildE, Expr.cost, Expr.v0, Expr.v2], by simp [Comp.queries],
     by simp [Comp.size, ckRebuildE, Expr.size, Expr.v0, Expr.v2]⟩
  rcases hComb hm hSy hR with ⟨cC, cQ, cS⟩
  exact ⟨cC.trans (by omega), cQ.trans (by omega), cS.trans (by omega)⟩

private theorem kindInit_csq {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} {a st : Ty pqSig}
    (tl : TagLift I A) (htl : tl.QuerySizeLe)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.toIface.Tag → ℕ)
    (hw : ∀ {Δ} (g : I.Tag) (e' : Expr pqAtomicOps Δ (embedTy (I.dom g))),
      (tl.mapQuery g e').queries w' (fun _ => 0) ≤ w g)
    (dsl : Comp pqxdhOps I [a] (.prod .unit st)) {BC Q S0 L0 BS : ℕ}
    (hC : (mapComp tl dsl).cost + 610 ≤ BC) (hQ : dsl.queries w ws ≤ Q)
    (hS : astCompM (dslSizeSpec I) dsl ≤ S0) (hL : astCompM (litSpec I) dsl ≤ L0)
    (hBS : 10 * S0 + L0 + 510 ≤ BS) :
    AtomicCsq w'
      (.bind (mapComp tl dsl) (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE))) :
        Comp pqAtomicOps A.toIface [embedTy a] (.prod .unit (.prod (embedTy st) roBothAvlTy)))
      BC Q BS := by
  have heC := PqAstSpecs.emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod .unit st), embedTy a])
  have heS := PqAstSpecs.emptyRoBothAvlE_size_le (Γ := [embedTy (.prod .unit st), embedTy a])
  have hmS := mapComp_size_le tl htl dsl
  have hds := (comp_size_eq_astM dsl).le.trans hS
  have hdl := (comp_lit_le_astM dsl).trans hL
  refine ⟨?_, ?_, ?_⟩
  · simp only [Comp.cost, Expr.cost, Expr.v0]
    omega
  · simp only [Comp.queries, Nat.add_zero]
    exact (mapComp_queries_le tl w ws w' hw dsl).trans hQ
  · simp only [Comp.size, Expr.size, Expr.v0]
    omega

private theorem kindFinish_csq {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} {st : Ty pqSig}
    (tl : TagLift I A) (htl : tl.QuerySizeLe)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.toIface.Tag → ℕ)
    (hw : ∀ {Δ} (g : I.Tag) (e' : Expr pqAtomicOps Δ (embedTy (I.dom g))),
      (tl.mapQuery g e').queries w' (fun _ => 0) ≤ w g)
    (dsl : Comp pqxdhOps I [st, .bool] .bool) {BC Q S0 L0 BS : ℕ}
    (hC : (mapComp tl dsl).cost + 4 ≤ BC) (hQ : dsl.queries w ws ≤ Q)
    (hS : astCompM (dslSizeSpec I) dsl ≤ S0) (hL : astCompM (litSpec I) dsl ≤ L0)
    (hBS : 10 * S0 + L0 + 4 ≤ BS) :
    AtomicCsq w'
      (.bind (.ret (.fst .v0)) (compRename dropShadow1 (mapComp tl dsl)) :
        Comp pqAtomicOps A.toIface [.prod (embedTy st) roBothAvlTy, .bool] .bool)
      BC Q BS := by
  have hmS := mapComp_size_le tl htl dsl
  have hrC := compRename_cost dropShadow1 (mapComp tl dsl)
  have hrS := compRename_size dropShadow1 (mapComp tl dsl)
  have hds := (comp_size_eq_astM dsl).le.trans hS
  have hdl := (comp_lit_le_astM dsl).trans hL
  refine ⟨?_, ?_, ?_⟩
  · simp only [Comp.cost, Expr.cost, Expr.v0]
    omega
  · simp only [Comp.queries, Nat.zero_add]
    exact (compRename_queries _ _ _ _).le.trans ((mapComp_queries_le tl w ws w' hw dsl).trans hQ)
  · simp only [Comp.size, Expr.size, Expr.v0]
    omega

private theorem bindRetPair_csq {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {r1 s1 s2 : Ty pqAtomicSig}
    {w : I.Tag → ℕ} {m : Comp pqAtomicOps I Γ (.prod r1 s1)}
    (reb : Expr pqAtomicOps (.prod r1 s1 :: Γ) s2)
    {MC MQ MS BC BS : ℕ} (hm : AtomicCsq w m MC MQ MS)
    (hC : MC + reb.cost + 5 ≤ BC) (hS : MS + reb.size + 5 ≤ BS) :
    AtomicCsq w (.bind m (.ret (.pair (.fst .v0) reb)) : Comp pqAtomicOps I Γ (.prod r1 s2))
      BC MQ BS := by
  rcases hm with ⟨mC, mQ, mS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Comp.cost, Expr.cost, Expr.v0]
    omega
  · simp only [Comp.queries, Nat.add_zero]
    exact mQ
  · simp only [Comp.size, Expr.size, Expr.v0]
    omega

private theorem baseArm_csq {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A) (htl : tl.QuerySizeLe)
    {a r1 s1 : Ty pqSig} {s2 : Ty pqAtomicSig}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.toIface.Tag → ℕ)
    (hw : ∀ {Δ} (g : I.Tag) (e' : Expr pqAtomicOps Δ (embedTy (I.dom g))),
      (tl.mapQuery g e').queries w' (fun _ => 0) ≤ w g)
    {c : Comp pqxdhOps I [a] (.prod r1 s1)} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a))
    (reb : Expr pqAtomicOps (.prod (embedTy r1) (embedTy s1) :: Γ) s2)
    {B R Q S0 L0 MC MS BC BS : ℕ}
    (h : Leg5 c w ws (sampR64W tl.hsmp) B R Q S0 L0)
    (hMC : 3 * B + 78 * R + 24 ≤ 2 * MC) (hMS : 10 * S0 + L0 + 12 ≤ MS)
    (hBC : MC + 40 ≤ BC) (hBS : MS + 40 ≤ BS)
    (he : e.cost ≤ 10 ∧ e.size ≤ 10 := by
      simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2])
    (hr : reb.cost ≤ 35 ∧ reb.size ≤ 35 := by
      simp [ckRebuildE, mkRebuildE, hmRebuildE, Expr.cost, Expr.size, Expr.v0, Expr.v2]) :
    AtomicCsq w'
      (.bind (Comp.bind (.ret e) (compRename dropShadow0 (mapComp tl c)))
        (.ret (.pair (.fst .v0) reb)) :
        Comp pqAtomicOps A.toIface Γ (.prod (embedTy r1) s2)) BC Q BS :=
  bindRetPair_csq reb (lift1_csq tl htl w ws w' hw e h hMC hMS he) (by omega) (by omega)

private theorem fixedKB_of_crq {Γ : List PT} {r : PT} (c : Comp pqxdhOps pqPrimIface Γ r)
    {C R Q Z L : ℕ}
    (hC : c.cost ≤ C) (hR : c.queries (fun _ => 0) (sampR64W rfl) ≤ R)
    (hQ : c.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hZ : astCompM (dslSizeSpec pqPrimIface) c ≤ Z) (hL : astCompM (litSpec pqPrimIface) c ≤ L) :
    Leg5 c (fun _ => 1) (fun _ => 0) (sampR64W rfl) C R Q Z L :=
  ⟨hC, hR, hQ, (comp_size_eq_astM c).le.trans hZ, (comp_lit_le_astM c).trans hL⟩

private theorem coreBaseRo_csq {ι : Type} {T : _root_.OracleSpec ι}
    {A : AtomicIface T} {w : A.toIface.Tag → ℕ} {S : Setup} {F : AuthKindFuels}
    {stTy : Ty pqAtomicSig}
    {baseArm : ∀ {arg : Ty pqSig},
      (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF) →
      Comp pqAtomicOps A.toIface [embedTy arg, .prod stTy roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod stTy roBothAvlTy))}
    {extr : ∀ {a : Ty pqAtomicSig},
      Expr pqAtomicOps [a, .prod stTy roBothAvlTy, (authCodec S).Q] authFixedShadowStTy}
    {reb : ∀ {a : Ty pqAtomicSig},
      Expr pqAtomicOps [.prod authRespAtomicTy authFixedShadowStTy, a,
        .prod stTy roBothAvlTy, (authCodec S).Q] (.prod stTy roBothAvlTy)}
    {bC bS rS1 rS2 : ℕ}
    (hBase : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF),
      Leg5 (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
          (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _))
        (fun _ => 1) (fun _ => 0) (sampR64W rfl)
        (9500 + F.K_on * 50) 3 4 (600 + 2 * bits F.K_on) 20 →
      AtomicCsq w (baseArm step) bC 4 bS)
    (hE : ∀ {a : Ty pqAtomicSig},
      (extr (a := a)).cost + (reb (a := a)).cost ≤ 43 ∧
      (extr (a := a)).size + (reb (a := a)).size ≤ 43)
    (hr1 : 2400 ≤ rS1 := by omega) (hr2 : 2450 ≤ rS2 := by omega) :
    BaseRoCsq A w S F stTy baseArm extr reb bC bS rS1 rS2 := by
  have hE1 := hE (a := PB 192)
  have hE2 := hE (a := .prod (PB 32) (PB 32))
  have hv : ∀ {a : Ty pqAtomicSig},
      (Expr.v0 : Expr pqAtomicOps [a, .prod stTy roBothAvlTy, (authCodec S).Q] a).cost = 1 ∧
      (Expr.v0 : Expr pqAtomicOps [a, .prod stTy roBothAvlTy, (authCodec S).Q] a).size = 1 :=
    ⟨rfl, rfl⟩
  have ⟨hv1, hv1s⟩ := hv (a := PB 192)
  have ⟨hv2, hv2s⟩ := hv (a := .prod (PB 32) (PB 32))
  refine ⟨hBase _ (fixedKB_of_crq _
      ((AuthCoreKCostBaseClampedFixed.initPrin1KeyFixedKB_cost_le F _ _).trans (by omega))
      ((AuthCoreKCostBaseClampedFixed.initPrin1KeyFixedKB_r64_le F _ _).le.trans (by omega))
      ((AuthCoreKCostBaseClampedFixed.initPrin1KeyFixedKB_queries_prim_le F _ _).trans (by omega))
      (by auto_ast) (by auto_ast)),
    hBase _ (fixedKB_of_crq _
      ((AuthCoreKCostBaseClampedFixed.corruptFixedKB_cost_le F _ _).trans (by omega))
      ((AuthCoreKCostBaseClampedFixed.corruptFixedKB_r64_le F _ _).le.trans (by omega))
      ((AuthCoreKCostBaseClampedFixed.corruptFixedKB_queries_prim_le F _ _).le.trans (by omega))
      (by auto_ast) (by auto_ast)),
    hBase _ (fixedKB_of_crq _
      ((AuthCoreKCostBaseClampedFixed.genSpkFixedKB_cost_le F _ _).trans (by omega))
      (AuthCoreKCostBaseClampedFixed.genSpkFixedKB_r64_le F _ _)
      (AuthCoreKCostBaseClampedFixed.genSpkFixedKB_queries_prim_le F _ _)
      (by auto_ast) (by auto_ast)),
    hBase _ (fixedKB_of_crq _
      ((AuthCoreKCostBaseClampedFixed.genOpkFixedKB_cost_le F _ _).trans (by omega))
      ((AuthCoreKCostBaseClampedFixed.genOpkFixedKB_r64_le F _ _).le.trans (by omega))
      ((AuthCoreKCostBaseClampedFixed.genOpkFixedKB_queries_prim_le F _ _).trans (by omega))
      (by auto_ast) (by auto_ast)),
    hBase _ (fixedKB_of_crq _
      ((AuthCoreKCostBaseClampedFixed.registerFixedKB_cost_le _ _).trans (by omega))
      ((AuthCoreKCostBaseClampedFixed.registerFixedKB_r64_le _ _).le.trans (by omega))
      ((AuthCoreKCostBaseClampedFixed.registerFixedKB_queries_prim_le _ _).trans (by omega))
      (by auto_ast) (by auto_ast)),
    bindRetPair_csq (reb (a := PB 192))
      ⟨AuthCoreKCostBase.roFixedShadowArmC_cost_le A F.K_cap (extr (a := PB 192)) .v0,
       le_of_eq (AuthCoreKCostBase.roFixedShadowArmC_queries_zero A w F.K_cap (extr (a := PB 192)) .v0),
       AuthCoreKCostBase.roFixedShadowArmC_size_le A F.K_cap (extr (a := PB 192)) .v0⟩
      (by omega) (by omega),
    bindRetPair_csq (reb (a := .prod (PB 32) (PB 32)))
      ⟨AuthCoreKCostBase.roRootFixedShadowArmC_cost_le A F.K_cap (extr (a := .prod (PB 32) (PB 32))) .v0,
       le_of_eq (AuthCoreKCostBase.roRootFixedShadowArmC_queries_zero A w F.K_cap _ .v0),
       AuthCoreKCostBase.roRootFixedShadowArmC_size_le A F.K_cap (extr (a := .prod (PB 32) (PB 32))) .v0⟩
      (by omega) (by omega)⟩

/-! ## §3. `prfCk1KeyKindProg` Bounds & Shared `Ck` Base/RO Bundle -/

section PrfCkBounds

theorem liftAuthPrim1_cost_le {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) {B R M : ℕ}
    (hc : c.cost ≤ B) (hr : c.queries (fun _ => 0) (sampR64W tlAuthPrim.hsmp) ≤ R)
    (hM : 3 * B + 78 * R ≤ 2 * M) :
    (liftAuthPrim1 c e).cost ≤ M + e.cost + 2 :=
  lift1_cost_le_gen tlAuthPrim c e hc hr hM

theorem liftAuthPrim1_queries_le {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) {Q : ℕ}
    (hq : c.queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    (liftAuthPrim1 c e).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q :=
  lift1_queries_le_gen tlAuthPrim c e primIfacePrimQueryWeight
    _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight authPrimIfacePrimQueryWeight
    tlAuthPrim_primW hq

theorem liftAuthPrim1_size_le {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) {S0 L0 : ℕ}
    (hs : c.size ≤ S0) (hl : compLitSize c ≤ L0) :
    (liftAuthPrim1 c e).size ≤ 10 * S0 + L0 + e.size + 2 :=
  lift1_size_le_gen tlAuthPrim tlAuthPrim_sizeLe c e hs hl

theorem ckBaseArmC_cost_le (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)}
    (hc : (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
      (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).cost ≤
      9500 + F.K_on * 50)
    (hr : (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
      (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).queries
      (fun _ => 0) (sampR64W rfl) ≤ 3) :
    (ckBaseArmC S step (Γ := Γ)).cost ≤ 14440 + 75 * F.K_on :=
  (baseArm_csq tlAuthPrim tlAuthPrim_sizeLe primIfacePrimQueryWeight
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight authPrimIfacePrimQueryWeight
      tlAuthPrim_primW _ _ (baseStep_leg5 step ⟨hc, hr, le_rfl, le_rfl, le_rfl⟩)
      (MC := 14400 + 75 * F.K_on) (MS := 10 * _ + _ + 12) (by omega) le_rfl (by omega) le_rfl :
    AtomicCsq _ (ckBaseArmC S step (Γ := Γ)) (14440 + 75 * F.K_on) _ _).cost_le

theorem ckBaseArmC_queries_le (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} {Q : ℕ}
    (hq : (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
      (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).queries
      (fun _ => 1) (fun _ => 0) ≤ Q) :
    (ckBaseArmC S step (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  simp only [ckBaseArmC, Comp.queries, Nat.add_zero]
  exact liftAuthPrim1_queries_le _ _ (baseStep_leg5 step ⟨le_rfl, le_rfl, hq, le_rfl, le_rfl⟩).queries_le

/-- Bundled `AtomicCsq` bounds for all 5 fixed base arms and both RO arms of `prfCkKindHandleC`,
shared with `AuthCoreKCostH`. -/
theorem ckBaseRo_csq (S : Setup) (F : AuthKindFuels) :
    BaseRoCsq aiAuthPrim authPrimIfacePrimQueryWeight S F (embedTy prfCkStTy)
      (fun step => ckBaseArmC S step (Γ := [(authCodec S).Q]))
      (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1))
      (ckRebuildE (.fst .v2) (.snd .v0))
      (14440 + 75 * F.K_on) (6200 + 20 * bits F.K_on) 2400 2450 :=
  coreBaseRo_csq
    (fun step h => baseArm_csq tlAuthPrim tlAuthPrim_sizeLe primIfacePrimQueryWeight
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight authPrimIfacePrimQueryWeight
      tlAuthPrim_primW _ _ (baseStep_leg5 step h)
      (MC := 14400 + 75 * F.K_on) (MS := 6150 + 20 * bits F.K_on)
      (by omega) (by omega) (by omega) (by omega))
    (by simp [ckRebuildE, Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2])

theorem ckRoArm_cost_tight (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface [PB 192, .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy))).cost ≤
      4420 * bits F.K_cap + 1630 :=
  (ckBaseRo_csq S F).2.2.2.2.2.1.cost_le

theorem ckRoRootArm_cost_tight (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy))).cost ≤
      4420 * bits F.K_cap + 1630 :=
  (ckBaseRo_csq S F).2.2.2.2.2.2.cost_le

private theorem prfCkInit_csq (S : Setup) (b : QueryBudget) :
    AtomicCsq authPrimIfacePrimQueryWeight (prfCkKindInitC S b)
      (1000 + 2 * Nat.log 2 S.N_sess_tot) 0 (2600 + 20 * bits (min b.q_total S.N_sess_tot)) := by
  have hC : (prfCkInitDslK S b.q_total).cost ≤ 71 + bits (min b.q_total S.N_sess_tot) :=
    (comp_cost_eq_astW _).le.trans (by auto_ast)
  have hR : (prfCkInitDslK S b.q_total).queries (fun _ => 0) (sampR64W tlAuthPrim.hsmp) ≤ 0 :=
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast)
  have hlog : bits (min b.q_total S.N_sess_tot) ≤ Nat.log 2 S.N_sess_tot + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.min_le_right b.q_total S.N_sess_tot)) 1
  have := mapComp_cost_two_mul_le tlAuthPrim (prfCkInitDslK S b.q_total)
  exact kindInit_csq tlAuthPrim tlAuthPrim_sizeLe primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (prfCkInitDslK S b.q_total) (by omega)
    ((comp_queries_eq_astW _ _ _).le.trans (by auto_ast))
    (S0 := 200 + 2 * bits (min b.q_total S.N_sess_tot)) (L0 := 0)
    (by auto_ast) (by auto_ast) (by omega)

private theorem prfCkFinish_csq (S : Setup) (F : AuthKindFuels) :
    AtomicCsq authPrimIfacePrimQueryWeight (prfCkKindFinishC S F)
      (200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2)
      (20 + 20 * S.N_dh)
      (3400 + 40 * bits (min F.K_on S.N_dh) + 50 * bits (4 * min F.K_on S.N_dh) +
        70 * bits F.K_on) := by
  have hc := prfCkFinishDsl_cost S F.K_on
  have hq := prfCkFinishDsl_queries S F.K_on
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hR : (prfCkFinishDsl S F.K_on).queries (fun _ => 0) (sampR64W tlAuthPrim.hsmp) ≤ 0 :=
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast)
  have := mapComp_cost_two_mul_le tlAuthPrim (prfCkFinishDsl S F.K_on)
  exact kindFinish_csq tlAuthPrim tlAuthPrim_sizeLe primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (prfCkFinishDsl S F.K_on) (by omega) (hq.le.trans (by omega))
    (S0 := 330 + 4 * bits (min F.K_on S.N_dh) + 5 * bits (4 * min F.K_on S.N_dh) + 7 * bits F.K_on)
    (L0 := 0) (by auto_ast) (by auto_ast) (by omega)

theorem prfCkKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfCkKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot :=
  (prfCkInit_csq S b).cost_le

theorem prfCkKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (prfCkKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (prfCkInit_csq S b).queries_le

theorem prfCkKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindFinishC S F).cost ≤
      200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  (prfCkFinish_csq S F).cost_le

theorem prfCkKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 20 * S.N_dh :=
  (prfCkFinish_csq S F).queries_le

private theorem prfCkHandle_all (S : Setup) (F : AuthKindFuels) :
    AtomicCsq authPrimIfacePrimQueryWeight (prfCkKindHandleC S F)
      (123500 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh)
      (880000 + 2660 * bits F.K_on + 400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)) ∧
    (∀ (s : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote) (q : AuthQuery S),
      authQueryKind q = 1 →
      (prfCkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        4420 * bits F.K_cap + 1650) := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  let MC := 123400 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro
  let MS := 204550 + 640 * bits F.K_on + 100 * bits F.K_ro
  let oS := 208500 + 640 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap)
  refine coreDispatch_csq pqAuthPrimIface authPrimIfacePrimQueryWeight (fun m => m)
    (ΔC := 0) (ΔS := 0) (fun h => h) (ckBaseRo_csq S F)
    (oC := 123500 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2058))
    (oQ := 40 + 30 * S.N_dh) (oS1 := oS) (oS2 := oS) rfl
    ?_ ?_ (by omega) (by omega) (by omega) (by omega)
  · constructor
    all_goals
      apply ckOnline_csq (S := S) (F := F) (outIn := RSF)
        (fun m1 m2 m3 => .bind (.bind m1 m2) m3) bind2_csq (MC := MC) (MS := MS)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p
          ⟨authCkSendKB_cost_le _ _ _ _ _ _ _ _, authCkSendKB_r64_le _ _ _ _ _ _ _ _,
           authCkSendKB_queries_prim_le _ _ _ _ _ _ _ _, authCkSendKB_size_le _ _ _ _ _ _ _ _,
           authCkSendKB_litSize_le _ _ _ _ _ _ _ _⟩
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1]
      all_goals omega
  · constructor
    all_goals
      apply ckOnline_csq (S := S) (F := F) (outIn := RSF)
        (fun m1 m2 m3 => .bind (.bind m1 m2) m3) bind2_csq (MC := MC) (MS := MS)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p
          ⟨authCkRecvKB_cost_le _ _ _ _ _ _ _ _, authCkRecvKB_r64_le _ _ _ _ _ _ _ _,
           authCkRecvKB_queries_prim_le _ _ _ _ _ _ _ _, authCkRecvKB_size_le _ _ _ _ _ _ _ _,
           authCkRecvKB_litSize_le _ _ _ _ _ _ _ _⟩
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1]
      all_goals omega

theorem prfCkKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (prfCkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 :=
  (prfCkHandle_all S F).2 s q hk

theorem prfCkKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (_hk : authQueryKind q = 0) :
    (prfCkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      123500 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080) :=
  (Comp.costAt_le_cost _ _).trans (prfCkHandle_all S F).1.cost_le

theorem prfCkKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindHandleC S F).cost ≤
      123500 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080) :=
  (prfCkHandle_all S F).1.cost_le

theorem prfCkKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindHandleC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh :=
  (prfCkHandle_all S F).1.queries_le

theorem ckShared_size_le (S : Setup) (b : QueryBudget) (F : AuthKindFuels) :
    (prfCkKindInitC S b).size ≤ 2600 + 20 * bits (min b.q_total S.N_sess_tot) ∧
    (prfCkKindFinishC S F).size ≤
      3400 + 40 * bits (min F.K_on S.N_dh) + 50 * bits (4 * min F.K_on S.N_dh) + 70 * bits F.K_on ∧
    (ckBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u) (Γ := [(authCodec S).Q])).size ≤
      6200 + 20 * bits F.K_on ∧
    (ckBaseArmC S (fun fhst u => corruptFixedKB F fhst u) (Γ := [(authCodec S).Q])).size ≤
      6200 + 20 * bits F.K_on ∧
    (ckBaseArmC S (fun fhst x => genSpkFixedKB F fhst x) (Γ := [(authCodec S).Q])).size ≤
      6200 + 20 * bits F.K_on ∧
    (ckBaseArmC S (fun fhst x => genOpkFixedKB F fhst x) (Γ := [(authCodec S).Q])).size ≤
      6200 + 20 * bits F.K_on ∧
    (ckBaseArmC S (fun fhst sk => registerFixedKB fhst sk) (Γ := [(authCodec S).Q])).size ≤
      6200 + 20 * bits F.K_on ∧
    (Comp.bind
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface [PB 192, .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy))).size ≤
      2400 + 2 * bits (avlHeightCap F.K_cap) ∧
    (Comp.bind
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy))).size ≤
      2450 + 2 * bits (avlHeightCap F.K_cap) := by
  rcases ckBaseRo_csq S F with ⟨b1, b2, b3, b4, b12, ro1, ro2⟩
  exact ⟨(prfCkInit_csq S b).size_le, (prfCkFinish_csq S F).size_le,
    b1.size_le, b2.size_le, b3.size_le, b4.size_le, b12.size_le, ro1.size_le, ro2.size_le⟩

theorem prfCk1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_size_bits S b with ⟨hkon, hkro, hsess, _, hmdh, h4mdh, havl⟩
  exact coreProg_size_le S b
    ((prfCkInit_csq S b).size_le.trans (by omega))
    ((prfCkHandle_all S (AuthKindFuels.ofBudget S b)).1.size_le.trans (by omega))
    ((prfCkFinish_csq S (AuthKindFuels.ofBudget S b)).size_le.trans (by omega))

end PrfCkBounds

/-! ## §4. `prfMsgKeys1KeyKindProg` Bounds & Shared `Mk` Base/RO Bundle -/

section PrfMkBounds

theorem liftPrfMk1_cost_le {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) {B R M : ℕ}
    (hc : c.cost ≤ B) (hr : c.queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) ≤ R)
    (hM : 3 * B + 78 * R ≤ 2 * M) :
    (liftPrfMk1 c e).cost ≤ M + e.cost + 2 :=
  lift1_cost_le_gen tlPrfMk c e hc hr hM

theorem liftPrfMk1_queries_le {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) {Q : ℕ}
    (w : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → ℕ)
    (ws : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.smp.Samp → ℕ)
    (hw : ∀ g, chalIfacePrimQueryWeight g ≤ w g) (hws : ∀ s, ws s = 0)
    (hq : c.queries w ws ≤ Q) :
    (liftPrfMk1 c e).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  have hws_eq : ws = mkWS := funext hws
  rw [hws_eq] at hq
  exact lift1_queries_le_gen tlPrfMk c e w mkWS authChalIfacePrimQueryWeight
    (fun g e' => (tlPrfMk_chalW g e').trans (hw g)) hq

theorem liftPrfMk1_size_le {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) {S0 L0 : ℕ}
    (hs : c.size ≤ S0) (hl : compLitSize c ≤ L0) :
    (liftPrfMk1 c e).size ≤ 10 * S0 + L0 + e.size + 2 :=
  lift1_size_le_gen tlPrfMk tlPrfMk_sizeLe c e hs hl

theorem mkBaseArmC_cost_le (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)}
    (hc : (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
      (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).cost ≤
      9500 + F.K_on * 50)
    (hr : (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
      (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).queries
      (fun _ => 0) (sampR64W rfl) ≤ 3) :
    (mkBaseArmC S step (Γ := Γ)).cost ≤ 14500 + 75 * F.K_on :=
  (baseArm_csq tlPrfMk tlPrfMk_sizeLe chalIfacePrimQueryWeight (fun _ => 0)
      authChalIfacePrimQueryWeight tlPrfMk_chalW _ _
      (leg5_liftPrimComp (C := msgKeyPrfOracle) (wsR' := sampR64W tlPrfMk.hsmp)
        (baseStep_leg5 step ⟨hc, hr, le_rfl, le_rfl, le_rfl⟩))
      (MC := 14400 + 75 * F.K_on) (MS := 10 * _ + _ + 12) (by omega) le_rfl (by omega) le_rfl :
    AtomicCsq _ (mkBaseArmC S step (Γ := Γ)) (14500 + 75 * F.K_on) _ _).cost_le

theorem mkBaseArmC_queries_le (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} {Q : ℕ}
    (hq : (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
      (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).queries
      (fun _ => 1) (fun _ => 0) ≤ Q) :
    (mkBaseArmC S step (Γ := Γ)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  simp only [mkBaseArmC, Comp.queries, Nat.add_zero]
  exact lift1_queries_le_gen tlPrfMk _ _ chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlPrfMk_chalW
    (leg5_liftPrimComp (C := msgKeyPrfOracle)
      (baseStep_leg5 step ⟨le_rfl, le_rfl, hq, le_rfl, le_rfl⟩)).queries_le

/-- Bundled `AtomicCsq` bounds for all 5 fixed base arms and both RO arms of `prfMkKindHandleC`,
shared with `AuthCoreKCostH`. -/
theorem mkBaseRo_csq (S : Setup) (F : AuthKindFuels) :
    BaseRoCsq aiPrfMk authChalIfacePrimQueryWeight S F (embedTy prfMkStTy)
      (fun step => mkBaseArmC S step (Γ := [(authCodec S).Q]))
      (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1))
      (mkRebuildE (.fst .v2) (.snd .v0))
      (14500 + 75 * F.K_on) (6250 + 20 * bits F.K_on) 2420 2470 :=
  coreBaseRo_csq
    (fun step h => baseArm_csq tlPrfMk tlPrfMk_sizeLe chalIfacePrimQueryWeight (fun _ => 0)
      authChalIfacePrimQueryWeight tlPrfMk_chalW _ _
      (leg5_liftPrimComp (C := msgKeyPrfOracle) (wsR' := sampR64W tlPrfMk.hsmp) (baseStep_leg5 step h))
      (MC := 14400 + 75 * F.K_on) (MS := 6150 + 20 * bits F.K_on)
      (by omega) (by omega) (by omega) (by omega))
    (by simp [mkRebuildE, Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2])

theorem mkRoArm_cost_tight (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqPrfMkIface [PB 192, .prod (embedTy prfMkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy prfMkStTy) roBothAvlTy))).cost ≤
      4420 * bits F.K_cap + 1630 :=
  (mkBaseRo_csq S F).2.2.2.2.2.1.cost_le

theorem mkRoRootArm_cost_tight (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roRootFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqPrfMkIface [.prod (PB 32) (PB 32), .prod (embedTy prfMkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy prfMkStTy) roBothAvlTy))).cost ≤
      4420 * bits F.K_cap + 1630 :=
  (mkBaseRo_csq S F).2.2.2.2.2.2.cost_le

private theorem prfMkInit_csq (S : Setup) (b : QueryBudget) :
    AtomicCsq authChalIfacePrimQueryWeight (prfMkKindInitC S b)
      (1000 + 4 * Nat.log 2 S.N_sess_tot) 0
      (3100 + 20 * bits (min b.q_total S.N_sess_tot) +
        20 * bits (min b.q_total S.N_recv_tot + 1)) := by
  have _ : Nat.log 2 (min b.q_total S.N_recv_tot + 1) + 1 = bits (min b.q_total S.N_recv_tot + 1) := rfl
  have hC : (prfMsgKeysInitDslK S b.q_total).cost ≤
      74 + bits (min b.q_total S.N_sess_tot) + bits (min b.q_total S.N_recv_tot + 1) :=
    (comp_cost_eq_astW _).le.trans (by auto_ast)
  have hR : (prfMsgKeysInitDslK S b.q_total).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) ≤ 0 :=
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast)
  have hlog1 : bits (min b.q_total S.N_sess_tot) ≤ Nat.log 2 S.N_sess_tot + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.min_le_right b.q_total S.N_sess_tot)) 1
  have hlog2 : bits (min b.q_total S.N_recv_tot + 1) ≤ Nat.log 2 S.N_sess_tot + 2 :=
    bits_succ_le_log_add_two (by
      unfold Setup.N_sess_tot
      omega)
  have := mapComp_cost_two_mul_le tlPrfMk (prfMsgKeysInitDslK S b.q_total)
  exact kindInit_csq tlPrfMk tlPrfMk_sizeLe mkPrimW mkWS authChalIfacePrimQueryWeight
    PqAstSpecs.tlPrfMk_mkPrimW (prfMsgKeysInitDslK S b.q_total) (by omega)
    ((comp_queries_eq_astW _ _ _).le.trans (by auto_ast))
    (S0 := 250 + 2 * bits (min b.q_total S.N_sess_tot) + 2 * bits (min b.q_total S.N_recv_tot + 1))
    (L0 := 0) (by auto_ast) (by auto_ast) (by omega)

private theorem prfMkFinish_csq (S : Setup) (F : AuthKindFuels) :
    AtomicCsq authChalIfacePrimQueryWeight (prfMkKindFinishC S F)
      (200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2)
      (20 + 20 * S.N_dh)
      (3600 + 40 * bits (min F.K_on S.N_dh) + 50 * bits (4 * min F.K_on S.N_dh) +
        70 * bits F.K_on) := by
  have hc := prfMsgKeysFinishDsl_cost S F.K_on
  have hq := prfMsgKeysFinishDsl_queries_prim S F.K_on
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have _ := @PqAstSpecs.astW_q_liftPrimComp msgKeyPrfOracle (fun _ => 0) (sampR64W tlPrfMk.hsmp)
  have _ := @PqAstSpecs.astM_size_liftPrimComp msgKeyPrfOracle
  have _ := @PqAstSpecs.astM_lit_liftPrimComp msgKeyPrfOracle
  have hR : (prfMsgKeysFinishDsl S F.K_on).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) ≤ 0 :=
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast)
  have := mapComp_cost_two_mul_le tlPrfMk (prfMsgKeysFinishDsl S F.K_on)
  exact kindFinish_csq tlPrfMk tlPrfMk_sizeLe mkPrimW mkWS authChalIfacePrimQueryWeight
    PqAstSpecs.tlPrfMk_mkPrimW (prfMsgKeysFinishDsl S F.K_on) (by omega) (hq.le.trans (by omega))
    (S0 := 350 + 4 * bits (min F.K_on S.N_dh) + 5 * bits (4 * min F.K_on S.N_dh) + 7 * bits F.K_on)
    (L0 := 0) (by auto_ast) (by auto_ast) (by omega)

theorem prfMkKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfMkKindInitC S b).cost ≤ 1000 + 4 * Nat.log 2 S.N_sess_tot :=
  (prfMkInit_csq S b).cost_le

theorem prfMkKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (prfMkKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (prfMkInit_csq S b).queries_le

theorem prfMkKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindFinishC S F).cost ≤
      200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  (prfMkFinish_csq S F).cost_le

theorem prfMkKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindFinishC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 20 * S.N_dh :=
  (prfMkFinish_csq S F).queries_le

private theorem mkPostRunC_leg5 (S : Setup) (K_on : ℕ) {Δ : List PT}
    (bud : Var Δ .nat) (core : Var Δ prfMkCoreTy) (pre : Var Δ prfMkStepPreTy) :
    Leg5 (mkPostRunC S K_on bud core pre)
      chalIfacePrimQueryWeight (fun _ => 0) (sampR64W tlPrfMk.hsmp)
      (56380 + 4000 * K_on + 21000 * min K_on S.N_dh) 0 (1 + S.N_dh * 12)
      (12100 + 12 * bits K_on) 2100 := by
  have _ : min K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ := @PqAstSpecs.astW_cost_liftPrimComp msgKeyPrfOracle
  have _ := @PqAstSpecs.astW_q_liftPrimComp msgKeyPrfOracle (fun _ => 0) (sampR64W tlPrfMk.hsmp)
  have _ := @PqAstSpecs.astW_q_liftPrimComp_chalPrim msgKeyPrfOracle
  have _ := @PqAstSpecs.astM_size_liftPrimComp msgKeyPrfOracle
  have _ := @PqAstSpecs.astM_lit_liftPrimComp msgKeyPrfOracle
  exact ⟨(comp_cost_eq_astW _).le.trans (by auto_ast),
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast),
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast),
    (comp_size_eq_astM _).le.trans (by auto_ast),
    (comp_lit_le_astM _).trans (by auto_ast)⟩

private theorem authMkRecvPreKB_size_tight_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x).size ≤
      38000 + 96 * bits K_on + 2 * bits K_ro := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ : bits (min K_on S.N_sess_tot) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  rw [comp_size_eq_astM]
  auto_ast

private theorem prfMkHandle_all (S : Setup) (F : AuthKindFuels) :
    AtomicCsq authChalIfacePrimQueryWeight (prfMkKindHandleC S F)
      (207500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080))
      (40 + 40 * S.N_dh)
      (1610000 + 3500 * bits F.K_on + 240 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)) ∧
    (∀ (s : (Ty.prod (embedTy prfMkStTy) roBothAvlTy).denote) (q : AuthQuery S),
      authQueryKind q = 1 →
      (prfMkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        4420 * bits F.K_cap + 1650) := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  let MC := 207500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro
  let MS1 := 247700 + 620 * bits F.K_on + 100 * bits F.K_ro
  let MS2 := 507700 + 1080 * bits F.K_on + 20 * bits F.K_ro
  refine coreDispatch_csq pqPrfMkIface authChalIfacePrimQueryWeight (fun m => m)
    (ΔC := 0) (ΔS := 0) (fun h => h) (mkBaseRo_csq S F)
    (oC := MC + (8500 * bits F.K_cap + 2058)) (oQ := 40 + 40 * S.N_dh)
    (oS1 := MS1 + 3800 + 4 * bits (avlHeightCap F.K_cap))
    (oS2 := MS2 + 3800 + 4 * bits (avlHeightCap F.K_cap))
    rfl ?_ ?_ (by omega) (by omega) (by omega) (by omega)
  · constructor
    all_goals
      apply liftSync_csq tlPrfMk tlPrfMk_sizeLe authChalIfacePrimQueryWeight tlPrfMk_chalW
        F.K_cap (argIn := .prod _ _) (outIn := .prod _ _) Comp.bind bind_csq (MC := MC) (MS := MS1)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <|
          leg5_bindV (leg5_liftPrimComp (C := msgKeyPrfOracle) (wsR' := sampR64W tlPrfMk.hsmp)
            ⟨authMkSendPreKB_cost_le _ _ _ _ _ _, authMkSendPreKB_r64_le _ _ _ _ _ _,
             authMkSendPreKB_queries_prim_le _ _ _ _ _ _, authMkSendPreKB_size_le _ _ _ _ _ _,
             authMkSendPreKB_litSize_le _ _ _ _ _ _⟩)
          (mkPostRunC_leg5 S F.K_on (.succ (.succ .zero)) (.succ .zero) .zero)
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1]
      all_goals omega
  · constructor
    all_goals
      apply liftSync_csq tlPrfMk tlPrfMk_sizeLe authChalIfacePrimQueryWeight tlPrfMk_chalW
        F.K_cap (argIn := .prod _ _) (outIn := .prod _ _) Comp.bind bind_csq (MC := MC) (MS := MS2)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <|
          leg5_bindV (leg5_liftPrimComp (C := msgKeyPrfOracle) (wsR' := sampR64W tlPrfMk.hsmp)
            ⟨authMkRecvPreKB_cost_le _ _ _ _ _ _, authMkRecvPreKB_r64_le _ _ _ _ _ _,
             authMkRecvPreKB_queries_prim_le _ _ _ _ _ _, authMkRecvPreKB_size_tight_le _ _ _ _ _ _,
             authMkRecvPreKB_litSize_le _ _ _ _ _ _⟩)
          (mkPostRunC_leg5 S F.K_on (.succ (.succ .zero)) (.succ .zero) .zero)
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1]
      all_goals omega

theorem prfMkKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy prfMkStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (prfMkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 :=
  (prfMkHandle_all S F).2 s q hk

theorem prfMkKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy prfMkStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (_hk : authQueryKind q = 0) :
    (prfMkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      207500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080) :=
  (Comp.costAt_le_cost _ _).trans (prfMkHandle_all S F).1.cost_le

theorem prfMkKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindHandleC S F).cost ≤
      207500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080) :=
  (prfMkHandle_all S F).1.cost_le

theorem prfMkKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 40 * S.N_dh :=
  (prfMkHandle_all S F).1.queries_le

theorem mkShared_size_le (S : Setup) (b : QueryBudget) (F : AuthKindFuels) :
    (prfMkKindInitC S b).size ≤
      3100 + 20 * bits (min b.q_total S.N_sess_tot) + 20 * bits (min b.q_total S.N_recv_tot + 1) ∧
    (prfMkKindFinishC S F).size ≤
      3600 + 40 * bits (min F.K_on S.N_dh) + 50 * bits (4 * min F.K_on S.N_dh) + 70 * bits F.K_on ∧
    (mkBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u) (Γ := [(authCodec S).Q])).size ≤
      6250 + 20 * bits F.K_on ∧
    (mkBaseArmC S (fun fhst u => corruptFixedKB F fhst u) (Γ := [(authCodec S).Q])).size ≤
      6250 + 20 * bits F.K_on ∧
    (mkBaseArmC S (fun fhst x => genSpkFixedKB F fhst x) (Γ := [(authCodec S).Q])).size ≤
      6250 + 20 * bits F.K_on ∧
    (mkBaseArmC S (fun fhst x => genOpkFixedKB F fhst x) (Γ := [(authCodec S).Q])).size ≤
      6250 + 20 * bits F.K_on ∧
    (mkBaseArmC S (fun fhst sk => registerFixedKB fhst sk) (Γ := [(authCodec S).Q])).size ≤
      6250 + 20 * bits F.K_on ∧
    (Comp.bind
      (roFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqPrfMkIface [PB 192, .prod (embedTy prfMkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy prfMkStTy) roBothAvlTy))).size ≤
      2420 + 2 * bits (avlHeightCap F.K_cap) ∧
    (Comp.bind
      (roRootFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqPrfMkIface [.prod (PB 32) (PB 32), .prod (embedTy prfMkStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy prfMkStTy) roBothAvlTy))).size ≤
      2470 + 2 * bits (avlHeightCap F.K_cap) := by
  rcases mkBaseRo_csq S F with ⟨b1, b2, b3, b4, b12, ro1, ro2⟩
  exact ⟨(prfMkInit_csq S b).size_le, (prfMkFinish_csq S F).size_le,
    b1.size_le, b2.size_le, b3.size_le, b4.size_le, b12.size_le, ro1.size_le, ro2.size_le⟩

theorem prfMsgKeys1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_size_bits S b with ⟨hkon, hkro, hsess, hrecv, hmdh, h4mdh, havl⟩
  exact coreProg_size_le S b
    ((prfMkInit_csq S b).size_le.trans (by omega))
    ((prfMkHandle_all S (AuthKindFuels.ofBudget S b)).1.size_le.trans (by omega))
    ((prfMkFinish_csq S (AuthKindFuels.ofBudget S b)).size_le.trans (by omega))

end PrfMkBounds

/-! ## §5. `prfHmac1KeyKindProg` Bounds & Shared `Hmac` Base/RO Bundle -/

section PrfHmacBounds

theorem liftPrfHmac1_cost_le {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) {B R M : ℕ}
    (hc : c.cost ≤ B) (hr : c.queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) ≤ R)
    (hM : 3 * B + 78 * R ≤ 2 * M) :
    (liftPrfHmac1 c e).cost ≤ M + e.cost + 2 :=
  lift1_cost_le_gen tlPrfHmac c e hc hr hM

theorem liftPrfHmac1_queries_le {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) {Q : ℕ}
    (w : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag → ℕ)
    (ws : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.smp.Samp → ℕ)
    (hw : ∀ g, chalIfacePrimQueryWeight g ≤ w g) (hws : ∀ s, ws s = 0)
    (hq : c.queries w ws ≤ Q) :
    (liftPrfHmac1 c e).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  have hws_eq : ws = _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight := funext hws
  rw [hws_eq] at hq
  exact lift1_queries_le_gen tlPrfHmac c e w
    _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight authChalIfacePrimQueryWeight
    (fun g e' => (tlPrfHmac_chalW g e').trans (hw g)) hq

theorem liftPrfHmac1_size_le {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftPrfHmac1 c e).size ≤ 10 * c.size + compLitSize c + e.size + 2 :=
  lift1_size_le_gen tlPrfHmac tlPrfHmac_sizeLe c e le_rfl le_rfl

theorem hmBaseArmC_cost_le (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)}
    (hc : (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
      (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).cost ≤
      9500 + F.K_on * 50) :
    (hmBaseArmC S step (Γ := Γ)).cost ≤ 20200 + 110 * F.K_on := by
  let inner : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod authHybridStateFixedTy arg] RSF :=
    liftPrimComp (C := hmacPrfOracle)
      (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
  have hb : inner.cost ≤ 9500 + F.K_on * 50 + 8 :=
    (leg5_liftPrimComp (C := hmacPrfOracle)
      (baseStep_leg5 step ⟨hc, le_rfl, le_rfl, le_rfl, le_rfl⟩)).cost_le
  have hmc := mapComp_cost_eleven_mul_le tlPrfHmac inner
  have hrc := compRename_cost (dropShadow0 (Γ := embedTy arg :: .prod (embedTy hmStTy) roBothAvlTy :: Γ))
    (mapComp tlPrfHmac inner)
  unfold hmBaseArmC liftPrfHmac1
  change ((Comp.ret _).bind (compRename dropShadow0 (mapComp tlPrfHmac inner))).cost + _ + 1 ≤ _
  simp only [Comp.cost, hmRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

theorem hmBaseArmC_queries_le (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} {Q : ℕ}
    (hq : (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
      (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).queries
      (fun _ => 1) (fun _ => 0) ≤ Q) :
    (hmBaseArmC S step (Γ := Γ)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  simp only [hmBaseArmC, Comp.queries, Nat.add_zero]
  exact lift1_queries_le_gen tlPrfHmac _ _ chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlPrfHmac_chalW
    (leg5_liftPrimComp (C := hmacPrfOracle)
      (baseStep_leg5 step ⟨le_rfl, le_rfl, hq, le_rfl, le_rfl⟩)).queries_le

/-- Bundled `AtomicCsq` bounds for all 5 fixed base arms and both RO arms of `prfHmacKindHandleC`,
shared with `AuthCoreKCostH`. -/
theorem hmBaseRo_csq (S : Setup) (F : AuthKindFuels) :
    BaseRoCsq aiPrfHmac authChalIfacePrimQueryWeight S F (embedTy hmStTy)
      (fun step => hmBaseArmC S step (Γ := [(authCodec S).Q]))
      (.pair (.fst (.snd (.fst .v1))) (.snd .v1))
      (hmRebuildE (.fst .v2) (.snd .v0))
      (20200 + 110 * F.K_on) (21000 + 100 * bits F.K_on) 2600 2600 :=
  coreBaseRo_csq
    (fun step h => baseArm_csq tlPrfHmac tlPrfHmac_sizeLe chalIfacePrimQueryWeight (fun _ => 0)
      authChalIfacePrimQueryWeight tlPrfHmac_chalW _ _
      (leg5_liftPrimComp (C := hmacPrfOracle) (wsR' := sampR64W tlPrfHmac.hsmp) (baseStep_leg5 step h))
      (MC := 14400 + 75 * F.K_on) (MS := 6150 + 20 * bits F.K_on)
      (by omega) (by omega) (by omega) (by omega))
    (by simp [hmRebuildE, Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2])

theorem hmRoArm_cost_tight (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy))).cost ≤
      4420 * bits F.K_cap + 1630 :=
  (hmBaseRo_csq S F).2.2.2.2.2.1.cost_le

theorem hmRoRootArm_cost_tight (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roRootFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy))).cost ≤
      4420 * bits F.K_cap + 1630 :=
  (hmBaseRo_csq S F).2.2.2.2.2.2.cost_le

private theorem prfHmacInit_csq (S : Setup) (b : QueryBudget) :
    AtomicCsq authChalIfacePrimQueryWeight (prfHmacKindInitC S b)
      (1000 + 4 * Nat.log 2 S.N_sess_tot) 0 4000 := by
  have hc := hmInitCK_cost_le S b.q_total
  have hb : bits S.N_sess_tot = Nat.log 2 S.N_sess_tot + 1 := rfl
  have := mapComp_cost_eleven_mul_le tlPrfHmac (hmInitCK S b.q_total)
  exact kindInit_csq tlPrfHmac tlPrfHmac_sizeLe chalPrimW
    _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight authChalIfacePrimQueryWeight
    PqAstSpecs.tlPrfHmac_chalPrimW (hmInitCK S b.q_total) (by omega)
    (hmInitCK_queries_prim S b.q_total).le (S0 := 300) (L0 := 50)
    (by auto_ast) (by auto_ast) (by omega)

private theorem prfHmacFinish_csq (F : AuthKindFuels) :
    AtomicCsq authChalIfacePrimQueryWeight (prfHmacKindFinishC F)
      (100 + 52090 * F.K_on + 208035 * F.K_on ^ 2) 0 (6500 + 100 * bits F.K_on) := by
  have hc : (hmFinishC F.K_on).cost = 35 + F.K_on * 24912 + F.K_on ^ 2 * 99495 :=
    hm_finish_cost ⟨0, 0, 0, 0, 0, 0⟩ F.K_on
  have _ := @PqAstSpecs.astM_size_liftPrimComp hmacPrfOracle
  have _ := @PqAstSpecs.astM_lit_liftPrimComp hmacPrfOracle
  have := mapComp_cost_eleven_mul_le tlPrfHmac (hmFinishC F.K_on)
  exact kindFinish_csq tlPrfHmac tlPrfHmac_sizeLe chalPrimW
    _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight authChalIfacePrimQueryWeight
    PqAstSpecs.tlPrfHmac_chalPrimW (hmFinishC F.K_on) (by omega)
    (hm_finish_queries_prim ⟨0, 0, 0, 0, 0, 0⟩ F.K_on).le
    (S0 := 600 + 10 * bits F.K_on) (L0 := 200) (by auto_ast) (by auto_ast) (by omega)

theorem prfHmacKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfHmacKindInitC S b).cost ≤ 1000 + 4 * Nat.log 2 S.N_sess_tot :=
  (prfHmacInit_csq S b).cost_le

theorem prfHmacKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (prfHmacKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (prfHmacInit_csq S b).queries_le

theorem prfHmacKindFinishC_cost_le (F : AuthKindFuels) :
    (prfHmacKindFinishC F).cost ≤ 100 + 52090 * F.K_on + 208035 * F.K_on ^ 2 :=
  (prfHmacFinish_csq F).cost_le

theorem prfHmacKindFinishC_queries_prim_le (F : AuthKindFuels) :
    (prfHmacKindFinishC F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (prfHmacFinish_csq F).queries_le

private theorem hmPostRunC_leg5 (K_on : ℕ) {Δ : List PT}
    (jt : Var Δ .nat) (pre : Var Δ hmPreTy) :
    Leg5 (hmPostRunC K_on jt pre)
      chalIfacePrimQueryWeight (fun _ => 0) (sampR64W tlPrfHmac.hsmp)
      (307800 + 99502 * K_on) 0 0 (1200 + 10 * bits K_on) 600 := by
  have _ := @PqAstSpecs.astW_cost_liftPrimComp hmacPrfOracle
  have _ := @PqAstSpecs.astW_q_liftPrimComp hmacPrfOracle (fun _ => 0) (sampR64W tlPrfHmac.hsmp)
  have _ := @PqAstSpecs.astW_q_liftPrimComp_chalPrim hmacPrfOracle
  have _ := @PqAstSpecs.astM_size_liftPrimComp hmacPrfOracle
  have _ := @PqAstSpecs.astM_lit_liftPrimComp hmacPrfOracle
  exact ⟨(comp_cost_eq_astW _).le.trans (by auto_ast),
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast),
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast),
    (comp_size_eq_astM _).le.trans (by auto_ast),
    (comp_lit_le_astM _).trans (by auto_ast)⟩

private theorem prfHmacHandle_all (S : Setup) (F : AuthKindFuels) :
    AtomicCsq authChalIfacePrimQueryWeight (prfHmacKindHandleC S F)
      (1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh + 12 * S.N_sess_tot)
      (920000 + 2500 * bits F.K_on + 400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)) ∧
    (∀ (s : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) (q : AuthQuery S),
      authQueryKind q = 1 →
      (prfHmacKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        4420 * bits F.K_cap + 1650) := by
  have hmin1 : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hmin2 : min F.K_on S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  let MC := 1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh +
    15500 * min F.K_on S.N_sess_tot + 1111 * F.K_ro
  let MS := 196200 + 500 * bits F.K_on + 100 * bits F.K_ro
  refine coreDispatch_csq pqPrfHmacIface authChalIfacePrimQueryWeight (fun m => m)
    (ΔC := 0) (ΔS := 0) (fun h => h) (hmBaseRo_csq S F)
    (oC := MC + (8500 * bits F.K_cap + 2058)) (oQ := 40 + 30 * S.N_dh + 12 * S.N_sess_tot)
    (oS1 := MS + 3800 + 4 * bits (avlHeightCap F.K_cap))
    (oS2 := MS + 3800 + 4 * bits (avlHeightCap F.K_cap))
    rfl ?_ ?_ (by omega) (by omega) (by omega) (by omega)
  · constructor
    all_goals
      apply liftSync_csq tlPrfHmac tlPrfHmac_sizeLe authChalIfacePrimQueryWeight tlPrfHmac_chalW
        F.K_cap (argIn := .prod _ _) (outIn := .prod _ _) Comp.bind bind_csq (MC := MC) (MS := MS)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <|
          leg5_bindV (leg5_liftPrimComp (C := hmacPrfOracle) (wsR' := sampR64W tlPrfHmac.hsmp)
            ⟨hmSendKC_cost_le _ _ _ _ _ _ _ _, hmSendKC_r64_le _ _ _ _ _ _ _ _,
             hmSendKC_queries_prim_le _ _ _ _ _ _ _ _, hmSendKC_size_le _ _ _ _ _ _ _ _,
             hmSendKC_litSize_le _ _ _ _ _ _ _ _⟩)
          (hmPostRunC_leg5 F.K_on (.succ (.succ (.succ .zero))) .zero)
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1]
      all_goals omega
  · constructor
    all_goals
      apply liftSync_csq tlPrfHmac tlPrfHmac_sizeLe authChalIfacePrimQueryWeight tlPrfHmac_chalW
        F.K_cap (argIn := .prod _ _) (outIn := .prod _ _) Comp.bind bind_csq (MC := MC) (MS := MS)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <|
          leg5_bindV (leg5_liftPrimComp (C := hmacPrfOracle) (wsR' := sampR64W tlPrfHmac.hsmp)
            ⟨hmRecvKC_cost_le _ _ _ _ _ _ _ _, hmRecvKC_r64_le _ _ _ _ _ _ _ _,
             hmRecvKC_queries_prim_le _ _ _ _ _ _ _ _, hmRecvKC_size_le _ _ _ _ _ _ _ _,
             hmRecvKC_litSize_le _ _ _ _ _ _ _ _⟩)
          (hmPostRunC_leg5 F.K_on (.succ (.succ (.succ .zero))) .zero)
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1]
      all_goals omega

theorem prfHmacKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (prfHmacKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 :=
  (prfHmacHandle_all S F).2 s q hk

theorem prfHmacKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (prfHmacKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2080) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (prfHmacHandle_all S F).1.cost_le

theorem prfHmacKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacKindHandleC S F).cost ≤
      1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2080) :=
  (prfHmacHandle_all S F).1.cost_le

theorem prfHmacKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot :=
  (prfHmacHandle_all S F).1.queries_le

theorem hmShared_size_le (S : Setup) (b : QueryBudget) (F : AuthKindFuels) :
    (prfHmacKindInitC S b).size ≤ 4000 ∧
    (prfHmacKindFinishC F).size ≤ 6500 + 100 * bits F.K_on ∧
    (hmBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u) (Γ := [(authCodec S).Q])).size ≤
      21000 + 100 * bits F.K_on ∧
    (hmBaseArmC S (fun fhst u => corruptFixedKB F fhst u) (Γ := [(authCodec S).Q])).size ≤
      21000 + 100 * bits F.K_on ∧
    (hmBaseArmC S (fun fhst x => genSpkFixedKB F fhst x) (Γ := [(authCodec S).Q])).size ≤
      21000 + 100 * bits F.K_on ∧
    (hmBaseArmC S (fun fhst x => genOpkFixedKB F fhst x) (Γ := [(authCodec S).Q])).size ≤
      21000 + 100 * bits F.K_on ∧
    (hmBaseArmC S (fun fhst sk => registerFixedKB fhst sk) (Γ := [(authCodec S).Q])).size ≤
      21000 + 100 * bits F.K_on ∧
    (Comp.bind
      (roFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy))).size ≤
      2600 + 2 * bits (avlHeightCap F.K_cap) ∧
    (Comp.bind
      (roRootFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy))).size ≤
      2600 + 2 * bits (avlHeightCap F.K_cap) := by
  rcases hmBaseRo_csq S F with ⟨b1, b2, b3, b4, b12, ro1, ro2⟩
  exact ⟨(prfHmacInit_csq S b).size_le, (prfHmacFinish_csq F).size_le,
    b1.size_le, b2.size_le, b3.size_le, b4.size_le, b12.size_le, ro1.size_le, ro2.size_le⟩

theorem prfHmac1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_size_bits S b with ⟨hkon, hkro, _, _, _, _, havl⟩
  exact coreProg_size_le S b
    ((prfHmacInit_csq S b).size_le.trans (by omega))
    ((prfHmacHandle_all S (AuthKindFuels.ofBudget S b)).1.size_le.trans (by omega))
    ((prfHmacFinish_csq (AuthKindFuels.ofBudget S b)).size_le.trans (by omega))

end PrfHmacBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
