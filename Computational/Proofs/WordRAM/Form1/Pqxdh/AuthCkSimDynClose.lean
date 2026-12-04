/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels

/-!
# Closed `exactX` bounds for `canonAuCkR` from the dynX state invariant (`AuthCkSimDynClose`,
`#17 PQ-AU-SIM-ck`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

For `64 ≤ w ≤ 192`, starting from `CkDynStInv Lq s`:

* `ckDynStInv_mkFinShort`: the invariant implies the finalizer shortness `MkFinShort` (all
  constrained leaves are constants `≤ 30000`, independent of `Lq`).
* `canonAuCk_finish_exactX_le_ckXF`: finish `exactX ≤ (canonAuthHeadlineFuels S b n).ckXF`.
* `bits_K_cap_le_ck_cOff`: `4420 · bits K_cap ≤ ck.cOff`.
* `canonAuCkR_costAtS_off_le`: on offline queries, `35 · costAtS ≤ 35 · ck.cOff`.
* `canonAuCk_handle_exactX_off_le_cOff`: on offline queries with `Lq ≤ 116508`,
  `exactX ≤ min (4·10^9·(q_total+1) + 150·(n+1)) (10800·ck.cOff + 30·(n+1) + 4·10^8)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimDynClose

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (pureEval?_canonAuthPTagQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (compRename_pureEval?)
open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ty Var atomicPureOps bits pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename compRename_cost
  exprRename_cost exprRename_eval liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlCountE
  avlHeightCap avlInsertAtPathC avlKvE avlMkE avlPathItemTy avlRebalanceStepE avlSearchB192C
  avlShapeE avlTy joinHeightE maxNatE mkShapeNodeE nodeHeightE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  roAvlTy roFixedShadowArmC roListAtomicTy roShadowStepC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (ckRebuildE
  prfCk1KeyKindProgH prfCkKindHandleC shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_eq_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (costAtS_reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (prfCk1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinClose (MkFinShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (CkStTy pos64
  canonAuCk_finish_exactX_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (CkDynStInv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff (canonAuCk_handle_exactX_off_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOn (IsOnAuthQ
  canonAuCk_handle_exactX_on_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXBase (ckBasePoly)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSR (ckSendPoly ckRecvPoly
  ckRecvPolyT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (FuelPoly FuelPoly.eval
  FuelPoly.zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (prfCk1KeyKindProgH_splitCert_cOn)
open _root_.ReductionDsl (PTag)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PBT canonAuthPTagQuery
  widenAeadDom widenDmkDom widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (auPTagHmExactB cost_widenPBE_le_succ
  mapQueryComp_costAtS_le_mul)

/-! ## §1. Finalizer shortness from the dynX invariant -/

private theorem len_le_30000 {α : Type} {xs : List α} {c L : ℕ} (h : xs.length ≤ c + 0 * L)
    (hc : c ≤ 30000) : xs.length ≤ 30000 := by
  omega

/-- **`CkDynStInv Lq s` implies `MkFinShort`** of the hybrid state (for every `Lq`). -/
theorem ckDynStInv_mkFinShort {Lq : ℕ} {s : CkStTy.denote} (hs : CkDynStInv Lq s) :
    MkFinShort s.1.1.2.2.2.1 where
  prin p hp := len_le_30000 (c := 14564) (L := Lq) ((hs.1.1.2.2.2.1.1.2.2.1 p hp).2.2.1) (by decide)
  spk e he := len_le_30000 (c := 30000) (L := Lq) ((hs.1.1.2.2.2.1.1.2.2.2.1 e he).2.2.1) (by decide)
  pqspk e he := len_le_30000 (c := 30000) (L := Lq)
    ((hs.1.1.2.2.2.1.1.2.2.2.1 e he).2.2.2.2.2.1) (by decide)
  opk o ho := len_le_30000 (c := 14564) (L := Lq)
    ((hs.1.1.2.2.2.1.1.2.2.2.2.1 o ho).2.2.1) (by decide)
  sess x hx := len_le_30000 (c := 32) (L := Lq)
    ((hs.1.1.2.2.2.1.1.2.2.2.2.2.1 x hx).2.2.2.2.2.2.2.2.1) (by decide)
  initK r hr := ⟨len_le_30000 (c := 30000) (L := Lq) ((hs.1.1.2.2.2.1.2.1 r hr).2.2.1) (by decide),
    len_le_30000 (c := 30000) (L := Lq) ((hs.1.1.2.2.2.1.2.1 r hr).2.2.2) (by decide)⟩
  recvK r hr := len_le_30000 (c := 30000) (L := Lq) ((hs.1.1.2.2.2.1.2.2.1 r hr).2.2.1) (by decide)

/-! ## §2. Finish bound against `ckXF` -/

theorem canonAuthHeadlineFuels_ckXF (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).ckXF =
      1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) :=
  rfl

/-- **Finish `exactX ≤ ckXF`** from the dynX invariant (no separate shortness hypothesis). -/
theorem canonAuCk_finish_exactX_le_ckXF {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (b : QueryBudget) (n : ℕ) {Lq : ℕ} (s : CkStTy.denote)
    (bo : (Ty.bool : Ty pqAtomicSig).denote) (hs : CkDynStInv Lq s) :
    exactX (auCkAns w (pos64 hw64)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw64) authAnsCap)
        (canonAuCkR S b w (pos64 hw64)).finish (.cons s (.cons bo .nil)) ≤
      (canonAuthHeadlineFuels S b n).ckXF := by
  rw [canonAuthHeadlineFuels_ckXF]
  have h := canonAuCk_finish_exactX_le hw64 hw192 S b s bo (ckDynStInv_mkFinShort hs)
  have hK : (AuthKindFuels.ofBudget S b).K_on = authKindCounts b 0 := by
    rw [AuthKindFuels.K_on_eq_M_on]; rfl
  rw [hK] at h
  exact h

/-! ## §3. `4420 · bits K_cap ≤ ck.cOff` (via the certificate's `off_le` on `.roQuery []`) -/

private theorem liftRen_get_local {Γ Δ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    {ξ : ∀ {a}, Var Γ a → Var Δ a} {ρ : Env Γ} {ρ' : Env Δ} (x : u.denote)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    ∀ {a} (v : Var (u :: Γ) a), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hρ v

private theorem compRename_costAtS_local {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    costAtS (compRename ξ c) ρ' = costAtS c ρ := by
  induction c generalizing Δ with
  | ret e => simp [compRename, costAtS, exprRename_cost]
  | bind c k ihc ihk =>
    simp only [compRename, costAtS, compRename_pureEval? ξ c ρ ρ' hρ, ihc ξ ρ ρ' hρ]
    cases c.pureEval? ρ with
    | none => simp [compRename_cost]
    | some x => simp [ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get_local x hρ)]
  | ite b c d ihc ihd =>
    simp only [compRename, costAtS, exprRename_cost, exprRename_eval b ξ ρ ρ' hρ]
    cases b.eval ρ <;> simp [ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
    simp only [compRename, costAtS, exprRename_cost, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => simp [ihn ξ ρ ρ' hρ]
    | some x => simp [ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get_local x hρ)]
  | caseSum e l r ihl ihr =>
    simp only [compRename, costAtS, exprRename_cost, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => simp [ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get_local x hρ)]
    | inr y => simp [ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (liftRen_get_local y hρ)]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    simp [compRename, costAtS, Comp.cost, exprRename_cost, compRename_cost]

private def canZero : Ty pqAtomicSig → Bool
  | .unit | .bool | .nat | .opt _ | .list _ => true
  | .base (.pbytes _) | .base (.bytes _) => true
  | .base _ => false
  | .prod a b => canZero a && canZero b
  | .sum a _ => canZero a
  | .tbl a => canZero a

private def zeroVal : (t : Ty pqAtomicSig) → canZero t = true → t.denote
  | .unit, _ => ()
  | .bool, _ => false
  | .nat, _ => 0
  | .opt _, _ => none
  | .list _, _ => []
  | .base (.pbytes _), _ => []
  | .base (.bytes _), _ => []
  | .base (.pu32), h | .base .u8, h | .base .u32, h | .base .u64, h
  | .base .bv128, h | .base .bv256, h | .base .bv512, h | .base (.fin _), h
  | .base .pk, h | .base .idKey, h | .base .plain, h | .base .pt, h
  | .base .ghostSt, h | .base .binSt, h => by cases h
  | .prod a b, h =>
      (zeroVal a (Bool.and_eq_true_iff.mp h).1, zeroVal b (Bool.and_eq_true_iff.mp h).2)
  | .sum a _, h => .inl (zeroVal a h)
  | .tbl a, h => fun _ => zeroVal a h

private def ckSt0Val : (prfCk1KeyKindProgH ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩).σ.denote :=
  zeroVal _ rfl

private theorem ckSt0Val_hasWon_false {Γ : List (Ty pqAtomicSig)} {t0 : Ty pqAtomicSig}
    (x : t0.denote) (ρ : Env Γ) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedHasWonE
      (.fst (.fst .v0))).eval
        (.cons ((ckSt0Val.1.1.2.2.2, ckSt0Val.1.2), x) ρ) = false := rfl

private theorem costAtS_bind_ge_left {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O₀ I Γ a) (k : Comp O₀ I (a :: Γ) b) (ρ : Env Γ) :
    costAtS c ρ ≤ costAtS (.bind c k) ρ := by
  dsimp only [costAtS]
  omega

private theorem costAtS_bind_none_eq {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O₀ I Γ a) (k : Comp O₀ I (a :: Γ) b) (ρ : Env Γ)
    (hc : c.pureEval? ρ = none) :
    costAtS (.bind c k) ρ = costAtS c ρ + k.cost + 1 := by
  dsimp only [costAtS]
  rw [hc]

private theorem shadowArmC_costAtS_ge {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: Γ) (.prod r σR))
    (x : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    costAtS arm (.cons x (.cons st.1 ρ)) ≤ costAtS (shadowArmC arm) (.cons x (.cons st ρ)) := by
  have hD : DispatchesToS (shadowArmC arm) (.cons x (.cons st ρ)) _ _ _ :=
    DispatchesToS.bind_pure rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  refine le_of_eq (compRename_costAtS_local _ arm (.cons x (.cons st.1 ρ)) _ ?_).symm
  intro u v
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => rfl

private theorem iter_costAtS_ge_mul {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (m c : ℕ) (initE : Expr pqAtomicOps Γ t) (body : Comp pqAtomicOps I (t :: Γ) t) (ρ : Env Γ)
    (hc : c ≤ body.cost + 1) :
    m * c ≤ costAtS (.iter m initE body) ρ := by
  have h : costAtS (.iter m initE body) ρ = initE.cost + m * (body.cost + 1) + 1 := rfl
  have hm := Nat.mul_le_mul_left m hc
  rw [h]; omega

private theorem avlSearchB192C_costAtS_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) (ρ : Env Γ) :
    1108 * bits cap ≤ costAtS (I := I) (avlSearchB192C cap tblE keyE) ρ ∧
    (avlSearchB192C (I := I) cap tblE keyE).pureEval? ρ = none := by
  constructor
  · have hD : DispatchesToS (avlSearchB192C (I := I) cap tblE keyE) ρ _ _ _ :=
      DispatchesToS.bind_pure rfl (DispatchesToS.refl _ _)
    rw [costAtS_eq_of_dispatchesToS hD]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
    have h2 : 1108 * bits cap = avlHeightCap cap * 554 := by
      dsimp only [avlHeightCap]; omega
    rw [h2]
    refine iter_costAtS_ge_mul (avlHeightCap cap) 554 _ _ _ ?_
    have hb0 : bits 0 = 1 := rfl
    have h192 : (192 : ℕ+).val = 192 := rfl
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
      pqAtomicOps, atomicPureOps, AtomicPureOp.cost, hb0, h192]
    norm_num [Nat.max_def]
  · rfl

private theorem avlInsertAtPathC_cost_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V))
    (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) :
    3312 * bits cap ≤ (avlInsertAtPathC (I := I) cap tblE pathE keyE valE).cost := by
  have hb0 : bits 0 = 1 := rfl
  have hb1 : bits 1 = 1 := rfl
  simp only [avlInsertAtPathC, avlHeightCap, avlRebalanceStepE,
    avlCountE, avlKvE, avlShapeE, avlMkE,
    maxNatE, nodeHeightE, mkShapeNodeE, joinHeightE,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    hb0, hb1]
  norm_num [Nat.max_def]
  omega

private theorem add_1108_3312_le (bc a b : ℕ) (ha : 1108 * bc ≤ a) (hb : 3312 * bc ≤ b) :
    4420 * bc ≤ a + b + 1 := by
  omega

private theorem roShadowStepC_costAtS_ge (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB 192)) (ρ : Env Γ) :
    4420 * bits cap ≤ costAtS (roShadowStepC aiAuthPrim cap roListE tblE secE) ρ := by
  have hD : DispatchesToS (roShadowStepC aiAuthPrim cap roListE tblE secE) ρ _ _ _ :=
    DispatchesToS.bind_pure rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD]
  refine le_trans ?_ (Nat.le_add_right _ _)
  obtain ⟨hSrch, hNone⟩ := avlSearchB192C_costAtS_ge (I := aiAuthPrim.toIface) cap
    (.fst (.snd .v0)) (.snd (.snd (.snd .v0))) _
  rw [costAtS_bind_none_eq _ _ _ hNone]
  refine add_1108_3312_le (bits cap) _ _ hSrch ?_
  dsimp only [Comp.cost]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_max_left _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  exact le_trans (avlInsertAtPathC_cost_ge cap _ _ _ _) (Nat.le_add_right _ _)

private theorem roFixedShadowArmC_costAtS_ge (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authFixedShadowStTy)
    (secE : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB 192)) (ρ : Env Γ)
    (hWon : (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedHasWonE
      (.fst (.fst .v0))).eval (.cons (fsE.eval ρ, secE.eval ρ) ρ) = false) :
    4420 * bits cap ≤ costAtS (roFixedShadowArmC aiAuthPrim cap fsE secE) ρ := by
  have hD : DispatchesToS (roFixedShadowArmC aiAuthPrim cap fsE secE) ρ _ _ _ :=
    DispatchesToS.bind_pure rfl <| DispatchesToS.ite_false hWon (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD]
  refine le_trans ?_ (Nat.le_add_right _ _)
  exact le_trans (roShadowStepC_costAtS_ge cap _ _ _ _) (costAtS_bind_ge_left _ _ _)

/-- **`4420 · bits F.K_cap ≤ ck.cOff`**, from `(prfCk1KeyKindProgH_splitCert S b).off_le` at
`.roQuery []` (the certificate body is not exposed, so the value is not unfolded). -/
theorem bits_K_cap_le_ck_cOff (S : Setup) (b : QueryBudget) :
    4420 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).ck.cOff := by
  let F := AuthKindFuels.ofBudget S b
  have hWon0 : ∀ {Γ : List (Ty pqAtomicSig)} {t0 : Ty pqAtomicSig}
      (x : t0.denote) (ρ : Env Γ),
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedHasWonE
        (.fst (.fst .v0))).eval
          (.cons ((ckSt0Val.1.1.2.2.2, ckSt0Val.1.2), x) ρ) = false := ckSt0Val_hasWon_false
  generalize ckSt0Val = st₀ at hWon0
  let ρ₀ : Env [(prfCk1KeyKindProgH S b).σ, (authCodec S).Q] :=
    Env.cons st₀ (Env.cons ((authCodec S).qenc (.roQuery [])) Env.nil)
  have hCert := (prfCk1KeyKindProgH_splitCert S b).off_le st₀ (.roQuery []) rfl
  have hSp : (canonAuthSplitNums S b).ck.cOff = (prfCk1KeyKindProgH_splitCert S b).cOff := rfl
  rw [← hSp] at hCert
  refine le_trans ?_ hCert
  have hD1 : DispatchesToS (prfCk1KeyKindProgH S b).handle ρ₀ _ _ _ :=
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD1]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (le_of_eq (compRename_costAtS_local
    (Γ := [_root_.ReductionDsl.PB 192, (prfCk1KeyKindProgH S b).σ, (authCodec S).Q]) _
    (shadowArmC (sh := shA)
      (.bind (roFixedShadowArmC aiAuthPrim F.K_cap
          (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))))
    (Env.cons ([] : (_root_.ReductionDsl.PB 192).denote) ρ₀) _ ?_).symm)
  · refine le_trans ?_ (shadowArmC_costAtS_ge _ _ st₀ (.cons ((authCodec S).qenc (.roQuery [])) .nil))
    refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
    exact roFixedShadowArmC_costAtS_ge F.K_cap _ _ _ (hWon0 _ _)
  · intro a v
    cases v with
    | zero => rfl
    | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v

/-! ## §4. Offline per-step bound against `ck.cOff` -/

/-- **Offline (`kind ≠ 0`) handle `exactX` bound** in the transparent `xStep` shape, for
`Lq ≤ 116508` (`= 2^20 / 9`). -/
theorem canonAuCk_handle_exactX_off_le_cOff (S : Setup) (b : QueryBudget) (n : ℕ) {w : ℕ}
    (hw : 64 ≤ w) (hw2 : w ≤ 192) {Lq : ℕ} {s : CkStTy.denote} (t : AuthQuery S)
    (hk : (authGame S).kind t ≠ 0) (hs : CkDynStInv Lq s)
    (hq : ((authGame S).encQ t).length / 9 ≤ Lq) (hL : Lq ≤ 116508) :
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10800 * (canonAuthSplitNums S b).ck.cOff + 30 * (n + 1) + 400000000) := by
  have h := canonAuCk_handle_exactX_off_le S b hw hw2 t hk hs hq
  have hHL : avlHeightCap (AuthKindFuels.ofBudget S b).K_cap * Lq ≤
      avlHeightCap (AuthKindFuels.ofBudget S b).K_cap * 116508 := Nat.mul_le_mul_left _ hL
  have hH : avlHeightCap (AuthKindFuels.ofBudget S b).K_cap =
      2 * bits (AuthKindFuels.ofBudget S b).K_cap := rfl
  generalize avlHeightCap (AuthKindFuels.ofBudget S b).K_cap * Lq = p at h hHL
  rw [hH] at h hHL
  have hKcap : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    dsimp only [AuthKindFuels.ofBudget]
    have h1 : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
    have h2 : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
    omega
  have hbits : bits (AuthKindFuels.ofBudget S b).K_cap ≤ (AuthKindFuels.ofBudget S b).K_cap + 1 := by
    unfold bits
    exact Nat.succ_le_succ (Nat.log_le_self 2 _)
  have hc := bits_K_cap_le_ck_cOff S b
  generalize exactX _ _ _ _ _ = X at h ⊢
  generalize bits (AuthKindFuels.ofBudget S b).K_cap = bk at h hHL hbits hc
  generalize (AuthKindFuels.ofBudget S b).K_cap = kc at hKcap hbits
  generalize (canonAuthSplitNums S b).ck.cOff = cOff at hc ⊢
  refine le_min ?_ ?_ <;> omega

/-! ## §5. Offline `costAtS` bound (`1×`: the RO arms issue no oracle queries) -/

/-- **`35 · costAtS ≤ 35 · ck.cOff` on offline (`authQueryKind t = 1`) queries.** -/
theorem canonAuCkR_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuCkR S b w hw0).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonAuCkR S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (canonAuthSplitNums S b).ck.cOff := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfCk1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert := (prfCk1KeyKindProgH_splitCert S b).off_le st t h1
  have hSp : (canonAuthSplitNums S b).ck.cOff = (prfCk1KeyKindProgH_splitCert S b).cOff := rfl
  rw [← hSp] at hCert
  have hRe : costAtS (canonAuCkR S b w hw0).handle ρ =
      costAtS (canonAuthPrimC tightWidths (prfCkKindHandleC S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (prfCkKindHandleC S F)) ρ
  refine Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans ?_)) hCert)
  change costAtS (canonAuthPrimC tightWidths (prfCkKindHandleC S F)) ρ =
    costAtS (prfCkKindHandleC S F) ρ
  cases t with
  | roQuery sec =>
      have hDc : DispatchesToS (canonAuthPrimC tightWidths (prfCkKindHandleC S F)) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS (prfCkKindHandleC S F) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1
  | roRootQuery rk dh =>
      have hDc : DispatchesToS (canonAuthPrimC tightWidths (prfCkKindHandleC S F)) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS (prfCkKindHandleC S F) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1
  | _ => cases h1

/-! ## §6. Online per-step bound against `ck.cOn` -/

private theorem eight_succ_le_pow (k : ℕ) : 8 * (k + 1) ≤ 2 ^ k + 56 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · rcases k with _ | _ | _ | k
      · decide
      · decide
      · decide
      · omega
    · have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [Nat.pow_succ]
      omega

private theorem eight_bits_le (x : ℕ) : 8 * bits x ≤ x + 56 := by
  unfold bits
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [Nat.log_zero_right]
  · have h1 := Nat.pow_log_le_self 2 hx.ne'
    have h2 := eight_succ_le_pow (Nat.log 2 x)
    omega

private theorem isOnAuthQ_of_kind0 {S : Setup} (t : AuthQuery S)
    (hk : (authGame S).kind t = 0) : IsOnAuthQ t := by
  cases t <;> first
    | exact Or.inl trivial
    | exact Or.inr trivial
    | exact absurd hk (fun h => Nat.one_ne_zero h)

/-- **Online (`kind = 0`) handle `exactX` bound** in the transparent `xStep` shape, for
`Lq ≤ 116508` (`= 2^20 / 9`). -/
theorem canonAuCk_handle_exactX_on_le_cOn (S : Setup) (b : QueryBudget) (n : ℕ) {w : ℕ}
    (hw : 64 ≤ w) (hw2 : w ≤ 192) {Lq : ℕ} {s : CkStTy.denote} (t : AuthQuery S)
    (hk : (authGame S).kind t = 0) (hs : CkDynStInv Lq s)
    (hq : ((authGame S).encQ t).length / 9 ≤ Lq) (hL : Lq ≤ 116508) :
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
        (8800 * (canonAuthSplitNums S b).ck.cOn + 4000000000 * (authKindCounts b 0 + 1) +
          5800000000 + 150 * (n + 1)) := by
  have h := canonAuCk_handle_exactX_on_le S b hw hw2 t (isOnAuthQ_of_kind0 t hk) hs hq
  simp only [FuelPoly.eval, ckBasePoly, ckSendPoly, ckRecvPoly, ckRecvPolyT, FuelPoly.zero,
    Nat.zero_mul, Nat.add_zero] at h
  have hSp : (canonAuthSplitNums S b).ck.cOn = (prfCk1KeyKindProgH_splitCert S b).cOn := rfl
  rw [hSp, prfCk1KeyKindProgH_splitCert_cOn]
  have hK : authKindCounts b 0 = (AuthKindFuels.ofBudget S b).K_on := by
    rw [AuthKindFuels.K_on_eq_M_on]; rfl
  rw [hK]
  have hH : avlHeightCap (AuthKindFuels.ofBudget S b).K_cap =
      2 * bits (AuthKindFuels.ofBudget S b).K_cap := rfl
  rw [hH] at h
  have hKon := AuthKindFuels.K_on_le_q_total S b
  have hKro := AuthKindFuels.K_ro_le_q_total S b
  have hKcap3 : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    dsimp only [AuthKindFuels.ofBudget]
    have h1 : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
    have h2 : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
    omega
  have hKcap : (AuthKindFuels.ofBudget S b).K_cap ≤
      (AuthKindFuels.ofBudget S b).K_ro + 2 * (AuthKindFuels.ofBudget S b).K_on + 1 := by
    dsimp only [AuthKindFuels.ofBudget]
    omega
  have hbits : bits (AuthKindFuels.ofBudget S b).K_cap ≤ (AuthKindFuels.ofBudget S b).K_cap + 1 := by
    unfold bits
    exact Nat.succ_le_succ (Nat.log_le_self 2 _)
  have h8 := eight_bits_le (AuthKindFuels.ofBudget S b).K_cap
  have hHL : 2 * bits (AuthKindFuels.ofBudget S b).K_cap * Lq ≤
      2 * bits (AuthKindFuels.ofBudget S b).K_cap * 116508 := Nat.mul_le_mul_left _ hL
  have hOnL : (AuthKindFuels.ofBudget S b).K_on * Lq ≤
      (AuthKindFuels.ofBudget S b).K_on * 116508 := Nat.mul_le_mul_left _ hL
  generalize exactX _ _ _ _ _ = X at h ⊢
  generalize 2 * bits (AuthKindFuels.ofBudget S b).K_cap * Lq = p1 at h hHL
  generalize (AuthKindFuels.ofBudget S b).K_on * Lq = p2 at h hOnL
  generalize bits (AuthKindFuels.ofBudget S b).K_cap = bk at h hHL hbits h8
  generalize (AuthKindFuels.ofBudget S b).K_cap = kc at hKcap3 hKcap hbits h8
  generalize (AuthKindFuels.ofBudget S b).K_on = a at h hOnL hKon hKcap ⊢
  generalize (AuthKindFuels.ofBudget S b).K_ro = r at h hKro hKcap ⊢
  generalize min a S.N_dh = md
  refine le_min ?_ ?_ <;> refine le_trans h (max_le ?_ (max_le ?_ ?_)) <;> omega

/-! ## §7. Online `costAtS` bound (`55×`: every ck query tag is `auPTagHmExactB`) -/

/-- The `55×`-exact `Auth` primitive tags (`auPTagHmExactB`), as a decidable predicate. -/
@[expose] def CkExactTag (t : AuthPTag) : Prop := auPTagHmExactB t = true

instance (t : AuthPTag) : Decidable (CkExactTag t) :=
  inferInstanceAs (Decidable (auPTagHmExactB t = true))

macro "qin_ckx0" : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
  all_goals decide))

syntax "qin_ckx" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| qin_ckx [$ls,*]) => `(tactic| (
    qin_tac [$ls,*, Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
    all_goals decide))

section CkExact

open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthPrim)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext recvQTy authHybridStateTy idealShadowTy
  recvFinishTagTy recvFinishResTy preKeyMsgTy preparedAuthRecvTy drKeyTy prepareAuthHybridRecvHC
  recvFinishTagRunC finishAuthRecvCkC)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH (ckRecvArm ckSendArm)

private abbrev PAuExact : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag → Prop := fun g =>
  ∀ (Γ' : List (Ty pqAtomicSig)) e,
    QueriesIn CkExactTag (tlAuthPrim.mapQuery (Γ := Γ') g e)

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}

private theorem ckx_prep (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn PAuExact (prepareAuthHybridRecvHC (Δ := Δ) S K opk hst x sh) := by
  qin_ckx [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem ckx_rft (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    QueriesIn PAuExact (recvFinishTagRunC S K tag res?) := by
  qin_ckx [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem ckx_finCk (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rc' : Expr pqxdhOps Δ .nat)
    (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    QueriesIn PAuExact (finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p) := by
  qin_ckx [ckx_rft]

private theorem ckx_send (F : AuthKindFuels) (opk : Bool) :
    QueriesIn CkExactTag (ckSendArm S F opk) := by
  qin_ckx0

private theorem ckx_recv (F : AuthKindFuels) (opk : Bool) :
    QueriesIn CkExactTag (ckRecvArm S F opk) := by
  qin_ckx [ckx_prep, ckx_rft, ckx_finCk]

private theorem ckx_handle (F : AuthKindFuels) :
    QueriesIn CkExactTag (prfCkKindHandleC S F) := by
  unfold prfCkKindHandleC
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (ckx_send S F true) (ckx_send S F false)
    (ckx_recv S F true) (ckx_recv S F false) ?_ ?_ ?_ ?_ <;> qin_ckx0

end CkExact

private theorem auPTagHmExactB_imp {t : AuthPTag} (h : auPTagHmExactB t = true) :
    AuthPTagInRange tightWidths t := by
  rcases t with t | t <;> cases t <;> simp_all [auPTagHmExactB, AuthPTagInRange]

private theorem cost_canonAuthPTagQuery_hm55 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht0 : auPTagHmExactB t = true) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 55 * (e.cost + t.qCost) := by
  have ht := auPTagHmExactB_imp ht0
  have hTW :
      tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  rcases t with t | t
  · cases t with
    | sigSign m | sigVerify m =>
        dsimp only [AuthPTagInRange] at ht
        dsimp only [AuthPTag.dom, PTag.dom] at e
        dsimp only [canonAuthPTagQuery]; rw [hinj]
        by_cases h : m = tightWidths.sig
        · subst h; simp only [widenSigDom, ↓reduceDIte]; omega
        · have hw := cost_widenPBE_le_succ ht (.fst (.snd (.var .zero)) :
            Expr pqAtomicOps ((.prod (PBT 32) (.prod (PBT m) (PBT 64))) :: Γ) (PBT m))
          have hm1 : 1 ≤ m.val := m.pos
          simp only [widenSigDom, h, ↓reduceDIte, Expr.cost, AuthPTag.qCost, PTag.qCost] at hw ⊢
          omega
    | hkdfDerive96 m =>
        dsimp only [AuthPTagInRange] at ht
        dsimp only [AuthPTag.dom, PTag.dom] at e
        dsimp only [canonAuthPTagQuery]; rw [hinj]
        have hw := cost_widenPBE_le_succ ht e
        have hm1 : 1 ≤ m.val := m.pos
        simp only [AuthPTag.qCost, PTag.qCost] at hw ⊢; omega
    | _ =>
        simp only [canonAuthPTagQuery, hinj]
        exact Nat.le_mul_of_pos_left _ (by decide)
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
        simp only [canonAuthPTagQuery, hinj]
        exact Nat.le_mul_of_pos_left _ (by decide)
    | deriveMsgKeys s =>
        dsimp only [AuthPTagInRange] at ht
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        dsimp only [canonAuthPTagQuery]; rw [hinj]
        by_cases h : s = tightWidths.dmk
        · subst h; simp only [widenDmkDom, ↓reduceDIte]; omega
        · have hw := cost_widenPBE_le_succ ht (.var .zero :
            Expr pqAtomicOps (PBT s :: (.prod (PBT 32) (.opt (PBT s))) :: Γ) (PBT s))
          have hs1 : 1 ≤ s.val := s.pos
          simp only [widenDmkDom, h, ↓reduceDIte, Expr.cost, AuthPTag.qCost,
            FirstMsgPTag.qCost] at hw ⊢
          omega
    | spqrInitSend p c =>
        dsimp only [AuthPTagInRange] at ht
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        by_cases h : p = tightWidths.spqrP ∧ c = tightWidths.spqrC
        · obtain ⟨rfl, rfl⟩ := h
          simp only [canonAuthPTagQuery, and_self, ↓reduceDIte, hinj]; omega
        · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.var .zero) :
            Expr pqAtomicOps
              ((.prod (PBT tightWidths.spqrP) (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC))) ::
               (.opt (.prod (PBT tightWidths.spqrP)
                 (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC)))) :: Γ)
              (PBT tightWidths.spqrP))
          have h2 := cost_widenPBE_le_succ ht.2 (.snd (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod (PBT tightWidths.spqrP) (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC))) ::
               (.opt (.prod (PBT tightWidths.spqrP)
                 (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC)))) :: Γ)
              (PBT tightWidths.spqrC))
          simp only [canonAuthPTagQuery, h, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
            AuthPTag.qCost, FirstMsgPTag.qCost] at h1 h2 ⊢
          omega
    | spqrInitRecv p c =>
        dsimp only [auPTagHmExactB] at ht0
        rw [decide_eq_true_eq] at ht0
        have hc1000 : 1000 ≤ c.val := ht0.2.1
        dsimp only [AuthPTagInRange] at ht
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        have hd : (widenSpqrRecvDom c tightWidths.spqrRecvC e).cost ≤ e.cost + 8210 := by
          by_cases h : c = tightWidths.spqrRecvC
          · subst h; simp only [widenSpqrRecvDom, ↓reduceDIte]; omega
          · have hw := cost_widenPBE_le_succ ht.2 (.snd (.var .zero) :
              Expr pqAtomicOps ((.prod (PBT 32) (PBT c)) :: Γ) (PBT c))
            simp only [widenSpqrRecvDom, h, ↓reduceDIte, Expr.cost] at hw ⊢; omega
        by_cases hp : p = tightWidths.spqrP
        · subst hp
          simp only [canonAuthPTagQuery, ↓reduceDIte, hinj, AuthPTag.qCost, FirstMsgPTag.qCost]
          omega
        · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.var .zero) :
            Expr pqAtomicOps
              ((.prod (PBT tightWidths.spqrP) (.opt (PBT 32))) ::
               (.opt (.prod (PBT tightWidths.spqrP) (.opt (PBT 32)))) :: Γ)
              (PBT tightWidths.spqrP))
          simp only [canonAuthPTagQuery, hp, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
            AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢
          omega
    | aeadEnc a m c =>
        dsimp only [AuthPTagInRange] at ht
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        have ha1 : 1 ≤ a.val := a.pos
        have hm1 : 1 ≤ m.val := m.pos
        have hd : (widenAeadDom a m tightWidths.encA tightWidths.encM e).cost ≤
            e.cost + 12440 := by
          by_cases h : a = tightWidths.encA ∧ m = tightWidths.encM
          · obtain ⟨rfl, rfl⟩ := h; simp only [widenAeadDom, and_self, ↓reduceDIte]; omega
          · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.snd (.var .zero)) :
              Expr pqAtomicOps
                ((.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT m))) :: Γ) (PBT a))
            have h2 := cost_widenPBE_le_succ ht.2.1 (.snd (.snd (.var .zero)) :
              Expr pqAtomicOps
                ((.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT m))) :: Γ) (PBT m))
            simp only [widenAeadDom, h, ↓reduceDIte, Expr.cost] at h1 h2 ⊢; omega
        by_cases hc : c = tightWidths.encC
        · subst hc
          simp only [canonAuthPTagQuery, ↓reduceDIte, hinj, AuthPTag.qCost, FirstMsgPTag.qCost]
          omega
        · have h1 := cost_widenPBE_le_succ ht.2.2 (.var .zero :
            Expr pqAtomicOps (PBT tightWidths.encC :: Γ) (PBT tightWidths.encC))
          simp only [canonAuthPTagQuery, hc, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
            AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢
          omega
    | aeadDec a c m =>
        dsimp only [auPTagHmExactB] at ht0
        rw [decide_eq_true_eq] at ht0
        have hc1000 : 1000 ≤ c.val := ht0.2.1
        dsimp only [AuthPTagInRange] at ht
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        have ha1 : 1 ≤ a.val := a.pos
        have hd : (widenAeadDom a c tightWidths.decA tightWidths.decC e).cost ≤
            e.cost + 16540 := by
          by_cases h : a = tightWidths.decA ∧ c = tightWidths.decC
          · obtain ⟨rfl, rfl⟩ := h; simp only [widenAeadDom, and_self, ↓reduceDIte]; omega
          · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.snd (.var .zero)) :
              Expr pqAtomicOps
                ((.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT c))) :: Γ) (PBT a))
            have h2 := cost_widenPBE_le_succ ht.2.1 (.snd (.snd (.var .zero)) :
              Expr pqAtomicOps
                ((.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT c))) :: Γ) (PBT c))
            simp only [widenAeadDom, h, ↓reduceDIte, Expr.cost] at h1 h2 ⊢; omega
        by_cases hm : m = tightWidths.decM
        · subst hm
          simp only [canonAuthPTagQuery, ↓reduceDIte, hinj, AuthPTag.qCost, FirstMsgPTag.qCost]
          omega
        · have h1 := cost_widenPBE_le_succ ht.2.2 (.var .zero :
            Expr pqAtomicOps (PBT tightWidths.decM :: (.opt (PBT tightWidths.decM)) :: Γ)
              (PBT tightWidths.decM))
          simp only [canonAuthPTagQuery, hm, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
            AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢
          omega

/-- **`35 · costAtS ≤ 1925 · ck.cOn` on online (`authQueryKind t = 0`) queries** (tight `55×`
widening: every ck query tag satisfies `auPTagHmExactB`). -/
theorem canonAuCkR_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuCkR S b w hw0).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonAuCkR S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (canonAuthSplitNums S b).ck.cOn := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfCk1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert := (prfCk1KeyKindProgH_splitCert S b).on_le st t h0
  have hSp : (canonAuthSplitNums S b).ck.cOn = (prfCk1KeyKindProgH_splitCert S b).cOn := rfl
  rw [← hSp] at hCert
  have hRe : costAtS (canonAuCkR S b w hw0).handle ρ =
      costAtS (canonAuthPrimC tightWidths (prfCkKindHandleC S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (prfCkKindHandleC S F)) ρ
  have h55 : costAtS (canonAuthPrimC tightWidths (prfCkKindHandleC S F)) ρ ≤
      55 * costAtS (prfCkKindHandleC S F) ρ := by
    have h := mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
      (fun g hg e => cost_canonAuthPTagQuery_hm55
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
      (prfCkKindHandleC S F) (ckx_handle S F) ρ
    simpa [canonAuthPrimC] using h
  have h1 : costAtS (canonAuCkR S b w hw0).handle ρ ≤ 55 * (canonAuthSplitNums S b).ck.cOn :=
    le_trans (le_of_eq hRe) (le_trans h55 (Nat.mul_le_mul_left 55 hCert))
  have h35 : 35 * costAtS (canonAuCkR S b w hw0).handle ρ ≤
      35 * (55 * (canonAuthSplitNums S b).ck.cOn) := Nat.mul_le_mul_left 35 h1
  exact le_trans h35 (le_of_eq (by omega))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimDynClose
