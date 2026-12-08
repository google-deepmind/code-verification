/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV

/-!
# Shared Audit-M5 `compSum` Transfer Lemmas & `Auth.int` Symbolic Skeleton Certificates (`AuthM5WIntExactXSkel`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Exports:
- Shared `compSum` transfer lemmas for `liftM5Comp1`, `liftM5PrimChal1`, `roM5ShadowArmC`,
  `roRootM5ShadowArmC`, and `syncM5ShadowRespC` (reused verbatim by `AuthM5WCpaExactX`);
- Symbolic `SymSkel` definitions and `kernel_rfl` proofs for the 5 shared Audit-M5 base handlers
  (`m5Base1..4, 12`) and all `prfHmacM5_1KeyKindProgH` subroutines (`init`, `fin`, `send`, `recv`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactXSkel

open _root_.ReductionDsl (AtomicPureOp B Comp Expr Iface Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT ahsBase ahsUpd asRoCache asRootRoCache
  letV liftPrimComp stUpd)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac aop embedTy mapComp mapSamp tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap avlInsertAtPathC avlMkE avlPathItemTy avlRebalanceStepE avlSearchB192C
  avlSearchPair32C avlShapeTy avlTy joinHeightE mkShapeNodeE nodeHeightE orBoolE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aRootKdfAtomicE emptyRoBothAvlE liftExpr1 liftExpr2 roAvlTy roBothAvlTy
  roListAtomicTy roRootAvlTy roRootListAtomicTy roRootShadowStepC roShadowStepC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  RSM5 authM5AtomicTy authM5ShadowStTy authM5StateTy liftM5Comp1 liftM5PrimChal1
  m5CorruptB m5GenOpkB m5GenSpkB m5Hyb m5InitPrin1KeyB m5RegisterB m5RoCacheE m5RootRoCacheE
  m5SetRoCacheE m5SetRootRoCacheE m5Upd roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  addNonB2IfSBAtomicE addNonB2IfSBE intArmStateTy m5IntFinishLegC m5IntInitLegC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (
  m5IntRecvHC m5IntSendHC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase (
  B0_fin B0_worst Bad_worst Bpend_arg_max CostPoly F_tag FuelTag LegSkel LegSym S_tag b_tag
  checkFinPolyP checkInitPolyP checkOfflineArmPolyP checkOnlineArmPolyP compSum_compRename
  compSum_mapComp_tlPrfHmac compSum_syncRoBothC_le cwFin cwStep evalLegSym evalRawNat
  legSampWt5 legSkelC legSkelC_liftPrimComp mapOpAtom noOpsLegE opCharge_exprRename
  opCharge_liftExpr1_zero opCharge_mapExpr_zero_of_noOpsLegE pArm9 pArm10 pArm11 pSyncAvl
  primSkelC psampTo5 qWt tagOf tlPrfHmacTag)

/-! ## §1. Shared Audit-M5 `compSum` & `opCharge` Helpers -/

theorem opCharge_liftExpr2_zero {cw : AtomicPureOp → Nat} {a b c : Ty pqSig}
    (body : Expr pqxdhOps [a, b] c) (hb : noOpsLegE body = true)
    {Γ : List (Ty pqAtomicSig)} (e1 : Expr pqAtomicOps Γ (embedTy a))
    (e2 : Expr pqAtomicOps Γ (embedTy b))
    (h1 : opCharge cw e1 = 0) (h2 : opCharge cw e2 = 0) :
    opCharge cw (liftExpr2 body e1 e2) = 0 := by
  dsimp only [liftExpr2, opCharge]
  rw [h2, opCharge_exprRename, h1, opCharge_exprRename,
      opCharge_mapExpr_zero_of_noOpsLegE cw body hb]

theorem opCharge_m5RoCacheE_zero (cw : AtomicPureOp → Nat) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ authM5AtomicTy) (he : opCharge cw e = 0) :
    opCharge cw (m5RoCacheE e) = 0 :=
  opCharge_liftExpr1_zero (asRoCache (ahsBase (m5Hyb (.var .zero)))) rfl e he

theorem opCharge_m5RootRoCacheE_zero (cw : AtomicPureOp → Nat) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ authM5AtomicTy) (he : opCharge cw e = 0) :
    opCharge cw (m5RootRoCacheE e) = 0 :=
  opCharge_liftExpr1_zero (asRootRoCache (ahsBase (m5Hyb (.var .zero)))) rfl e he

theorem opCharge_m5SetRoCacheE_zero (cw : AtomicPureOp → Nat) {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy)
    (hm : opCharge cw mstE = 0) (hr : opCharge cw roE = 0) :
    opCharge cw (m5SetRoCacheE mstE roE) = 0 :=
  opCharge_liftExpr2_zero
    (m5Upd (.var (.succ .zero))
      (hyb := ahsUpd (m5Hyb (.var (.succ .zero)))
        (base := stUpd (ahsBase (m5Hyb (.var (.succ .zero)))) (ro := .var .zero))))
    rfl roE mstE hr hm

theorem opCharge_m5SetRootRoCacheE_zero (cw : AtomicPureOp → Nat) {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (hm : opCharge cw mstE = 0) (hr : opCharge cw rootE = 0) :
    opCharge cw (m5SetRootRoCacheE mstE rootE) = 0 :=
  opCharge_liftExpr2_zero
    (m5Upd (.var (.succ .zero))
      (hyb := ahsUpd (m5Hyb (.var (.succ .zero)))
        (base := stUpd (ahsBase (m5Hyb (.var (.succ .zero)))) (root := .var .zero))))
    rfl rootE mstE hr hm

theorem opCharge_addNonB2IfSBAtomicE_zero (cw : AtomicPureOp → Nat) {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ (embedTy intArmStateTy))
    (rkE : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB 32))
    (ha : opCharge cw armE = 0) (hr : opCharge cw rkE = 0) :
    opCharge cw (addNonB2IfSBAtomicE armE rkE) = 0 :=
  opCharge_liftExpr2_zero
    (addNonB2IfSBE (Γ := [intArmStateTy, _root_.SignalPqxdh.LegacyCosted.B 32])
      (.var .zero) (.var (.succ .zero)))
    rfl armE rkE ha hr

theorem compSum_liftM5Comp1_tlPrfHmac {cw : AtomicPureOp → Nat}
    {swQ : pqPrfHmacIface.Tag → Nat} {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (he : opCharge cw e = 0) :
    compSum ⟨opCharge cw, fun _ => 6, swQ⟩ (liftM5Comp1 tlPrfHmac c e) =
      evalRawNat (fun o => cw (mapOpAtom o)) (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g))
        (legSkelC c) := by
  dsimp only [liftM5Comp1, compSum]
  rw [he, Nat.zero_add]
  exact (compSum_compRename _ _).trans (compSum_mapComp_tlPrfHmac cw swQ c)

theorem compSum_liftM5PrimChal1_tlPrfHmac {cw : AtomicPureOp → Nat}
    {swQ : pqPrfHmacIface.Tag → Nat} {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (he : opCharge cw e = 0) :
    compSum ⟨opCharge cw, fun _ => 6, swQ⟩ (liftM5PrimChal1 tlPrfHmac c e) =
      evalRawNat (fun o => cw (mapOpAtom o)) (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g))
        (primSkelC c) := by
  dsimp only [liftM5PrimChal1]
  rw [compSum_liftM5Comp1_tlPrfHmac _ e he, legSkelC_liftPrimComp]

private theorem opCharge_avlRebalanceStepE_zero' (cw : AtomicPureOp → Nat)
    {Γ : List (Ty pqAtomicSig)} :
    opCharge cw (avlRebalanceStepE (Γ := avlPathItemTy :: .prod .nat (.tbl avlShapeTy) :: Γ) .v0 .v1) = 0 := by
  have hj : ∀ {Δ} (a b : Expr pqAtomicOps Δ .nat),
      opCharge cw (joinHeightE a b) =
        ((opCharge cw a + opCharge cw b) + Nat.max (opCharge cw b) (opCharge cw a)) + 0 :=
    fun _ _ => rfl
  have hn : ∀ {Δ} (s : Expr pqAtomicOps Δ _) (i : Expr pqAtomicOps Δ .nat),
      opCharge cw (nodeHeightE s i) = opCharge cw s + opCharge cw i :=
    fun _ _ => rfl
  have hm : ∀ {Δ} (l r h : Expr pqAtomicOps Δ .nat),
      opCharge cw (mkShapeNodeE l r h) = opCharge cw l + (opCharge cw r + opCharge cw h) :=
    fun _ _ _ => rfl
  simp only [avlRebalanceStepE, hj, hn, hm, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    opCharge, Nat.add_zero, Nat.max_self]

private theorem compSum_avlInsertAtPathC_zero' (cw : AtomicPureOp → Nat)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {swS : I.smp.Samp → Nat} {swQ : I.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V)
    (ht : opCharge cw tblE = 0) (hp : opCharge cw pathE = 0)
    (hk : opCharge cw keyE = 0) (hv : opCharge cw valE = 0) :
    compSum (I := I) ⟨opCharge cw, swS, swQ⟩
      (avlInsertAtPathC cap tblE pathE keyE valE) = 0 := by
  dsimp only [avlInsertAtPathC, avlMkE, mkShapeNodeE, compSum, opCharge]
  rw [ht, hp, hk, hv, opCharge_avlRebalanceStepE_zero']
  dsimp only [Expr.v0, Expr.v1, Expr.v2, opCharge]
  omega

private theorem compSum_avlSearchB192C_le' (cw : AtomicPureOp → Nat)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {swS : I.smp.Samp → Nat} {swQ : I.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (B 192) V)) (keyE : Expr pqAtomicOps Γ (B 192)) :
    compSum (I := I) ⟨opCharge cw, swS, swQ⟩ (avlSearchB192C cap tblE keyE) ≤
      opCharge cw tblE + opCharge cw keyE +
        cw (.bytesEq 192 192) + cw (.bytesLtOp 192 192) * avlHeightCap cap := by
  dsimp only [avlSearchB192C, compSum, opCharge, aop]
  simp only [Expr.v0, Expr.v1, Expr.v2, opCharge,
    Nat.add_zero, Nat.zero_add, Nat.max_self, Nat.zero_max]
  ring_nf; omega

private theorem compSum_avlSearchPair32C_le' (cw : AtomicPureOp → Nat)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {swS : I.smp.Samp → Nat} {swQ : I.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (B 32) (B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (B 32) (B 32))) :
    compSum (I := I) ⟨opCharge cw, swS, swQ⟩ (avlSearchPair32C cap tblE keyE) ≤
      opCharge cw tblE + opCharge cw keyE +
        2 * cw (.bytesEq 32 32) +
        (2 * cw (.bytesLtOp 32 32) + cw (.bytesEq 32 32)) * avlHeightCap cap := by
  dsimp only [avlSearchPair32C, orBoolE, compSum, opCharge, aop]
  simp only [Expr.v0, Expr.v1, Expr.v2, opCharge,
    Nat.add_zero, Nat.zero_add, Nat.max_self, Nat.zero_max]
  ring_nf; omega

private theorem compSum_mapSamp_ai' (cw : AtomicPureOp → Nat) (swQ : pqPrfHmacIface.Tag → Nat)
    {Γ : List (Ty pqAtomicSig)} (s : PSamp) :
    compSum (I := aiPrfHmac.toIface) ⟨opCharge cw, fun _ => 6, swQ⟩
      (mapSamp aiPrfHmac (Γ := Γ) s) = legSampWt5 cw (psampTo5 s) := by
  cases s <;>
    dsimp only [mapSamp, compSum, opCharge, psampTo5, legSampWt5, aop, Expr.v0, Expr.v1, Expr.v2] <;>
    omega

theorem compSum_syncM5ShadowRespC_le (cw : AtomicPureOp → Nat)
    {swS : pqPrfHmacIface.smp.Samp → Nat} {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod _ authM5AtomicTy))
    (roB : Expr pqAtomicOps Γ roBothAvlTy)
    (h1 : opCharge cw rsmE = 0) (h2 : opCharge cw roB = 0) :
    compSum (I := pqPrfHmacIface) ⟨opCharge cw, swS, swQ⟩ (syncM5ShadowRespC cap rsmE roB) ≤
      (cw (.pbytesToBytes 192) + cw (.bytesEq 192 192) +
       2 * cw (.pbytesToBytes 32) + 2 * cw (.bytesEq 32 32)) +
      (cw (.bytesLtOp 192 192) + 2 * cw (.bytesLtOp 32 32) + cw (.bytesEq 32 32)) *
        avlHeightCap cap := by
  dsimp only [syncM5ShadowRespC, compSum, opCharge]
  rw [h1, h2]
  simp only [Expr.v0, Expr.v1, opCharge, Nat.zero_add, Nat.add_zero]
  exact compSum_syncRoBothC_le cw cap _ _ _
    (opCharge_m5RoCacheE_zero cw _ rfl)
    (opCharge_m5RootRoCacheE_zero cw _ rfl)
    rfl

theorem compSum_roM5ShadowArmC_le (cw : AtomicPureOp → Nat)
    {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (secE : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB 192))
    (hm : opCharge cw msE = 0) (hs : opCharge cw secE = 0) :
    compSum (I := aiPrfHmac.toIface) ⟨opCharge cw, fun _ => 6, swQ⟩
      (roM5ShadowArmC aiPrfHmac false cap msE secE) ≤
      (cw (.pbytesToBytes 192) + cw (.bytesEq 192 192) + legSampWt5 cw .drKey96) +
      cw (.bytesLtOp 192 192) * avlHeightCap cap := by
  have hDk : ∀ {Δ} (x : Expr pqAtomicOps Δ _), opCharge cw x = 0 → opCharge cw (aDrKeyAtomicE x) = 0 :=
    fun _ hx => opCharge_liftExpr1_zero _ rfl _ hx
  simp only [roM5ShadowArmC, roShadowStepC, Bool.false_eq_true, ↓reduceIte, compSum, opCharge]
  rw [hm, hs,
      opCharge_m5RoCacheE_zero cw _ (by simp only [Expr.v0, opCharge]),
      compSum_avlInsertAtPathC_zero' cw cap _ _ _ _
        (by simp only [Expr.v2, opCharge]) (by simp only [Expr.v1, opCharge])
        (by simp only [Expr.v2, opCharge]) (by simp only [Expr.v0, opCharge]),
      compSum_mapSamp_ai' cw swQ .drKey96,
      hDk _ (by simp only [Expr.v0, opCharge]),
      opCharge_m5SetRoCacheE_zero cw _ _
        (by simp only [Expr.v1, opCharge]) (by simp only [Expr.v0, opCharge])]
  have hS := compSum_avlSearchB192C_le' cw (I := aiPrfHmac.toIface) (swS := fun _ => 6) (swQ := swQ)
    cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0)) : Expr pqAtomicOps
      (roListAtomicTy.prod (roAvlTy.prod ((_root_.ReductionDsl.PB 192).prod (B 192))) ::
        authM5ShadowStTy.prod (_root_.ReductionDsl.PB 192) :: Γ) _)
  dsimp only [psampTo5, Expr.v0, Expr.v1, Expr.v2, Expr.v3, opCharge] at hS ⊢
  omega

theorem compSum_roRootM5ShadowArmC_le (cw : AtomicPureOp → Nat)
    {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)))
    (hm : opCharge cw msE = 0) (hi : opCharge cw inpE = 0) :
    compSum (I := aiPrfHmac.toIface) ⟨opCharge cw, fun _ => 6, swQ⟩
      (roRootM5ShadowArmC aiPrfHmac false cap msE inpE) ≤
      (2 * cw (.pbytesToBytes 32) + 2 * cw (.bytesEq 32 32) + 2 * legSampWt5 cw .bytes32) +
      (2 * cw (.bytesLtOp 32 32) + cw (.bytesEq 32 32)) * avlHeightCap cap := by
  have hRk : ∀ {Δ} (x : Expr pqAtomicOps Δ _), opCharge cw x = 0 → opCharge cw (aRootKdfAtomicE x) = 0 :=
    fun _ hx => opCharge_liftExpr1_zero _ rfl _ hx
  simp only [roRootM5ShadowArmC, roRootShadowStepC, Bool.false_eq_true, ↓reduceIte, compSum, opCharge]
  rw [hm, hi,
      opCharge_m5RootRoCacheE_zero cw _ (by simp only [Expr.v0, opCharge]),
      compSum_avlInsertAtPathC_zero' cw cap _ _ _ _
        (by simp only [Expr.v2, opCharge]) (by simp only [Expr.v1, opCharge])
        (by simp only [Expr.v2, opCharge]) (by simp only [Expr.v0, opCharge]),
      compSum_mapSamp_ai' cw swQ .bytes32, compSum_mapSamp_ai' cw swQ .bytes32,
      hRk _ (by simp only [Expr.v0, opCharge]),
      opCharge_m5SetRootRoCacheE_zero cw _ _
        (by simp only [Expr.v1, opCharge]) (by simp only [Expr.v0, opCharge])]
  have hS := compSum_avlSearchPair32C_le' cw (I := aiPrfHmac.toIface) (swS := fun _ => 6) (swQ := swQ)
    cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0)) : Expr pqAtomicOps
      (roRootListAtomicTy.prod (roRootAvlTy.prod (((_root_.ReductionDsl.PB 32).prod
        (_root_.ReductionDsl.PB 32)).prod ((B 32).prod (B 32)))) ::
        authM5ShadowStTy.prod ((_root_.ReductionDsl.PB 32).prod (_root_.ReductionDsl.PB 32)) :: Γ) _)
  dsimp only [psampTo5, Expr.v0, Expr.v1, Expr.v2, Expr.v3, opCharge] at hS ⊢
  omega

/-! ## §2. Shared Audit-M5 Base Wrapper & Symbolic Skeletons -/

@[expose] def m5BaseWrap {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
  letV (.fst (.var .zero)) fun mst =>
  letV (.snd (.var (.succ .zero))) fun x =>
  step mst x

@[expose] noncomputable def symM5Base1 : LegSym :=
  (primSkelC (m5BaseWrap (fun mst u => m5InitPrin1KeyB false F_tag.K_on mst u))).tagLoops tagOf
@[expose] noncomputable def symM5Base2 : LegSym :=
  (primSkelC (m5BaseWrap (fun mst u => m5CorruptB false F_tag.K_on mst u))).tagLoops tagOf
@[expose] noncomputable def symM5Base3 : LegSym :=
  (primSkelC (m5BaseWrap (fun mst x => m5GenSpkB false F_tag.K_on mst x))).tagLoops tagOf
@[expose] noncomputable def symM5Base4 : LegSym :=
  (primSkelC (m5BaseWrap (fun mst x => m5GenOpkB false F_tag.K_on mst x))).tagLoops tagOf
@[expose] noncomputable def symM5Base12 : LegSym :=
  (primSkelC (m5BaseWrap (fun mst sk => m5RegisterB false mst sk))).tagLoops tagOf

@[expose] noncomputable def symM5IntInit : LegSym :=
  (legSkelC (m5IntInitLegC S_tag b_tag)).tagLoops tagOf
@[expose] noncomputable def symM5IntFin : LegSym :=
  (legSkelC (m5IntFinishLegC F_tag.K_on)).tagLoops tagOf
@[expose] noncomputable def symM5IntSendT : LegSym :=
  (legSkelC (m5IntSendHC S_tag F_tag true)).tagLoops tagOf
@[expose] noncomputable def symM5IntSendF : LegSym :=
  (legSkelC (m5IntSendHC S_tag F_tag false)).tagLoops tagOf
@[expose] noncomputable def symM5IntRecvT : LegSym :=
  (legSkelC (m5IntRecvHC S_tag F_tag true)).tagLoops tagOf
@[expose] noncomputable def symM5IntRecvF : LegSym :=
  (legSkelC (m5IntRecvHC S_tag F_tag false)).tagLoops tagOf

theorem skel_m5Base1 (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5BaseWrap (fun mst u => m5InitPrin1KeyB false kOn mst u)) =
      symM5Base1.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5Base2 (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5BaseWrap (fun mst u => m5CorruptB false kOn mst u)) =
      symM5Base2.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5Base3 (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5BaseWrap (fun mst x => m5GenSpkB false kOn mst x)) =
      symM5Base3.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5Base4 (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5BaseWrap (fun mst x => m5GenOpkB false kOn mst x)) =
      symM5Base4.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5Base12 (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5BaseWrap (fun mst sk => m5RegisterB false mst sk)) =
      symM5Base12.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5IntInit (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    legSkelC (m5IntInitLegC S b) = symM5IntInit.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5IntFin (S : Setup) (kOn kRo : Nat) :
    legSkelC (m5IntFinishLegC kOn) = symM5IntFin.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5IntSendT (S : Setup) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    legSkelC (m5IntSendHC S ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ true) =
      symM5IntSendT.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5IntSendF (S : Setup) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    legSkelC (m5IntSendHC S ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ false) =
      symM5IntSendF.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5IntRecvT (S : Setup) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    legSkelC (m5IntRecvHC S ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ true) =
      symM5IntRecvT.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5IntRecvF (S : Setup) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    legSkelC (m5IntRecvHC S ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ false) =
      symM5IntRecvF.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

/-! ## §3. Concrete `CostPoly` Bounds & Kernel Certificates for `Auth.int` (Audit M5) -/

@[expose] noncomputable def rM5Base1  := evalLegSym cwStep B0_worst Bad_worst symM5Base1
@[expose] noncomputable def rM5Base2  := evalLegSym cwStep B0_worst Bad_worst symM5Base2
@[expose] noncomputable def rM5Base3  := evalLegSym cwStep B0_worst Bad_worst symM5Base3
@[expose] noncomputable def rM5Base4  := evalLegSym cwStep B0_worst Bad_worst symM5Base4
@[expose] noncomputable def rM5Base12 := evalLegSym cwStep B0_worst Bad_worst symM5Base12

@[expose] noncomputable def rM5IntInit  := evalLegSym cwStep B0_worst B0_worst symM5IntInit
@[expose] noncomputable def rM5IntFin   := evalLegSym cwFin Bpend_arg_max B0_fin symM5IntFin
@[expose] noncomputable def rM5IntSendT := evalLegSym cwStep B0_worst Bad_worst symM5IntSendT
@[expose] noncomputable def rM5IntSendF := evalLegSym cwStep B0_worst Bad_worst symM5IntSendF
@[expose] noncomputable def rM5IntRecvT := evalLegSym cwStep B0_worst Bad_worst symM5IntRecvT
@[expose] noncomputable def rM5IntRecvF := evalLegSym cwStep B0_worst Bad_worst symM5IntRecvF

@[expose] def pM5Base1  : CostPoly := ⟨73611500, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pM5Base2  : CostPoly := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pM5Base3  : CostPoly := ⟨789547920, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pM5Base4  : CostPoly := ⟨73611500, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pM5Base12 : CostPoly := ⟨147220129, 0, 0, 0, 0, 0, 0, 0⟩

@[expose] def pM5IntInit : CostPoly := ⟨616908, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pM5IntFin  : CostPoly := ⟨0, 67436058, 0, 0, 0, 0, 0, 50529925⟩
@[expose] def pM5IntArm5 : CostPoly := ⟨6566789103, 61176769, 665346972, 0, 1041527, 30495915, 0, 0⟩
@[expose] def pM5IntArm6 : CostPoly := ⟨6566789103, 61176769, 665346972, 0, 1041527, 30495915, 0, 0⟩
@[expose] def pM5IntArm7 : CostPoly := ⟨5465783439, 1733870, 1720736814, 0, 1327172, 30495915, 0, 0⟩
@[expose] def pM5IntArm8 : CostPoly := ⟨5392163381, 1733870, 1720736814, 0, 1327172, 30495915, 0, 0⟩

@[expose] def costPolyEqB (a b : CostPoly) : Bool :=
  a.c0 == b.c0 && a.cOn == b.cOn && a.cDh == b.cDh && a.cSess == b.cSess &&
  a.cRo == b.cRo && a.cAvl == b.cAvl && a.cInit == b.cInit && a.cOn2 == b.cOn2

theorem costPolyEqB_sound {a b : CostPoly} (h : costPolyEqB a b = true) : a = b := by
  cases a; cases b
  simp only [costPolyEqB, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  subst h1 h2 h3 h4 h5 h6 h7 h8; rfl

theorem m5Base_legSym_ok :
    (symM5Base1.usesOnlyEvalK && rM5Base1.1 && costPolyEqB rM5Base1.2 pM5Base1) = true ∧
    (symM5Base2.usesOnlyEvalK && rM5Base2.1 && costPolyEqB rM5Base2.2 pM5Base2) = true ∧
    (symM5Base3.usesOnlyEvalK && rM5Base3.1 && costPolyEqB rM5Base3.2 pM5Base3) = true ∧
    (symM5Base4.usesOnlyEvalK && rM5Base4.1 && costPolyEqB rM5Base4.2 pM5Base4) = true ∧
    (symM5Base12.usesOnlyEvalK && rM5Base12.1 && costPolyEqB rM5Base12.2 pM5Base12) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

theorem m5Int_legSym_ok :
    (symM5IntInit.usesOnlyEvalK && rM5IntInit.1 &&
      costPolyEqB (rM5IntInit.2.add (CostPoly.const
        (opCharge cwStep (emptyRoBothAvlE (Γ := [.prod .unit (.prod authM5AtomicTy (embedTy intArmStateTy)), .unit]))))) pM5IntInit) = true ∧
    (symM5IntFin.usesOnlyEvalK && rM5IntFin.1 && costPolyEqB rM5IntFin.2 pM5IntFin) = true ∧
    (symM5IntSendT.usesOnlyEvalK && rM5IntSendT.1 && costPolyEqB (rM5IntSendT.2.add pSyncAvl) pM5IntArm5) = true ∧
    (symM5IntSendF.usesOnlyEvalK && rM5IntSendF.1 && costPolyEqB (rM5IntSendF.2.add pSyncAvl) pM5IntArm6) = true ∧
    (symM5IntRecvT.usesOnlyEvalK && rM5IntRecvT.1 && costPolyEqB (rM5IntRecvT.2.add pSyncAvl) pM5IntArm7) = true ∧
    (symM5IntRecvF.usesOnlyEvalK && rM5IntRecvF.1 && costPolyEqB (rM5IntRecvF.2.add pSyncAvl) pM5IntArm8) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

theorem m5Int_poly_certs_ok :
    checkInitPolyP pM5IntInit = true ∧
    checkFinPolyP pM5IntFin = true ∧
    checkOnlineArmPolyP pM5Base1 = true ∧
    checkOnlineArmPolyP pM5Base2 = true ∧
    checkOnlineArmPolyP pM5Base3 = true ∧
    checkOnlineArmPolyP pM5Base4 = true ∧
    checkOnlineArmPolyP pM5IntArm5 = true ∧
    checkOnlineArmPolyP pM5IntArm6 = true ∧
    checkOnlineArmPolyP pM5IntArm7 = true ∧
    checkOnlineArmPolyP pM5IntArm8 = true ∧
    checkOfflineArmPolyP pArm9 = true ∧
    checkOfflineArmPolyP pArm10 = true ∧
    checkOnlineArmPolyP pArm11 = true ∧
    checkOnlineArmPolyP pM5Base12 = true := by
  decide

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactXSkel
