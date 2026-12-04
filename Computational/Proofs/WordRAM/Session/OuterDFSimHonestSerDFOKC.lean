/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGTac  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost  -- proof-setup: allow-public-import

/-!
# `G`-invariant certificate for the #52 (`simDeliverForge`) step (`OuterDFSimHonestSerDFOKC`, #22)

Untrusted, proofs only. Instantiates the `OuterDFSimHonestSerGInv` engine at
`H22 = B 32 × fig8CtT`, `P22 wc := |wc.2.2.2.1.1| ≤ |wc.1|` (so `G` on a `dfHaltedT` state is
`HonestSerLeDF`), and proves the checker certificate `dfStepHaltedC_okc`.
-/

public section

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerDFOKC

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp Env Expr Ops Sig Ty smQT fig8SmIfaceDF atomicSig atomicSessionOps)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT
  dfStepHaltedC)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLe HonestSerLeBase
  HonestSerLeDF)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGInv (G G_of_noH OKC OKE hAt_of_ne
  suppE_G)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGTac (ne_of_tyEqB noHB noH_of_noHB
  okc_bind' okc_caseSum' okc_renameM)

set_option autoImplicit false

variable {ℓ : ℕ} {Pt : Type}

/-- Distinguished type: the honest list `list (B 32 × fig8CtT)`. Element pairs are unconstrained,
so tuples that merely end in `(B 32, fig8CtT)` are not false positives. -/
abbrev H22 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .list (.prod (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) (ReductionDsl.fig8CtT (ℓ := ℓ) (Pt := Pt)))

/-- Honest-list predicate. -/
def P22 : (H22 ℓ Pt).denote → Prop := fun l => HonestSerLe l

theorem G_of_noHB' {t : Ty (atomicSig ℓ Pt)} (v : t.denote) (hn : noHB (H22 ℓ Pt) t = true) :
    G (H22 ℓ Pt) P22 t v :=
  G_of_noH v (noH_of_noHB _ t hn)

theorem G_honest_of {l : (H22 ℓ Pt).denote} (hl : HonestSerLe l) : G (H22 ℓ Pt) P22 (H22 ℓ Pt) l :=
  ⟨fun _ => hl, fun x _ => G_of_noHB' x (by rfl)⟩

theorem honest_of_G {l : (H22 ℓ Pt).denote} (hl : G (H22 ℓ Pt) P22 (H22 ℓ Pt) l) : HonestSerLe l := hl.1 rfl

theorem G_simBase_of {b : (simBaseT ℓ Pt).denote} (h : HonestSerLeBase b) : G (H22 ℓ Pt) P22 (simBaseT ℓ Pt) b :=
  ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_of_noHB' _ (by rfl),
    hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_of_noHB' _ (by rfl),
    hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_of_noHB' _ (by rfl),
    hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_of_noHB' _ (by rfl),
    hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_honest_of h, G_of_noHB' _ (by rfl)⟩

theorem honestBase_of_G {b : (simBaseT ℓ Pt).denote}
    (h : G (H22 ℓ Pt) P22 (simBaseT ℓ Pt) b) : HonestSerLeBase b :=
  honest_of_G h.2.2.2.2.2.2.2.2.2.1

theorem G_dfHalted_of {s : (dfHaltedT ℓ Pt).denote} (h : HonestSerLeDF s) : G (H22 ℓ Pt) P22 (dfHaltedT ℓ Pt) s :=
  ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)), ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)),
      ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_simBase_of h, G_of_noHB' _ (by rfl)⟩,
      G_of_noHB' _ (by rfl)⟩,
    G_of_noHB' _ (by rfl)⟩

theorem honestDF_of_G {s : (dfHaltedT ℓ Pt).denote} (h : G (H22 ℓ Pt) P22 (dfHaltedT ℓ Pt) s) : HonestSerLeDF s :=
  honestBase_of_G h.2.1.2.1.2.1

section Step

open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE SuppC suppE_eq_eval_of_qFree
  suppE_eval_of_qFree)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
  (dfPostSendStateE)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (honestSerLe_cons)

variable {Pt' : Type} [DecidableEq Pt'] [Zero Pt'] {ιW : Type} {W : OracleSpec ιW}

/-- Semantic escape for the honest-list prepend `(toWire c, c) :: honest` of the send step. -/
theorem oke_dfPostSendStateE (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt') (encPt : Pt' → Bytes) (encT : Pt' → PublicKey)
    (decT : PublicKey → Option Pt') (lam : Pt') {Γ : List (Ty (atomicSig ℓ Pt'))}
    (stE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ _)
    (s1E : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ _)
    (qE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ .bool)
    (m0E : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ _)
    (isChallE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ .bool)
    (pq'E : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ _)
    (pnE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ _)
    (cE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ _)
    (htup : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam)
      (.pair stE (.pair s1E (.pair qE (.pair m0E (.pair isChallE (.pair pq'E (.pair pnE cE)))))))) :
    OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam)
      (dfPostSendStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB stE s1E qE m0E isChallE pq'E pnE cE) := by
  dsimp only [dfPostSendStateE, Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet]
  refine Or.inr ⟨htup, Or.inl ?_⟩
  intro ρ1 v hρ1 hv
  obtain ⟨va, ha, hb⟩ := hv
  have hva := suppE_eq_eval_of_qFree _ _ ρ1 rfl ha
  subst hva
  obtain ⟨vX, vR, -, hR, rfl⟩ := hb
  obtain ⟨vS, vL, hS, -, rfl⟩ := hR
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.scMk] at hS
  obtain ⟨vB, vK, hB, -, rfl⟩ := hS
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.ssMk] at hB
  obtain ⟨m, r1, -, hB1, rfl⟩ := hB
  obtain ⟨pq, r2, -, hB2, rfl⟩ := hB1
  obtain ⟨pn, r3, -, hB3, rfl⟩ := hB2
  obtain ⟨ua, r4, -, hB4, rfl⟩ := hB3
  obtain ⟨hon, r5, hH, -, rfl⟩ := hB4
  have hH' := suppE_eq_eval_of_qFree _ _ _ rfl hH
  subst hH'
  refine ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_of_noHB' _ (by rfl), hAt_of_ne _ (ne_of_tyEqB (by rfl)),
    ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_simBase_of ?_, G_of_noHB' _ (by rfl)⟩,
    G_of_noHB' _ (by rfl)⟩
  apply honestSerLe_cons
  · simp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.toWireAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eval_eLet, Expr.eval,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eval_sOpPure,
      _root_.ReductionDsl.AtomicPureOp.eval, Expr.v0, Expr.v1, Env.get]
    exact (List.prefix_append _ _).length_le
  · refine honest_of_G (suppE_G (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) _ _ _ ?_ ?_
      (suppE_eval_of_qFree _ _ _ rfl))
    · gok
    · exact ⟨G_of_noHB' _ (by rfl), hρ1⟩

attribute [local irreducible] OKE OKC

/-- Local structural descent: `gok_step`, the send escape, zeta/beta, and hypotheses. -/
local macro "gokd" : tactic =>
  `(tactic| repeat' (first | assumption | apply oke_dfPostSendStateE | gok_step | (dsimp only)))

open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (fwdEvictC
  dfStepT) in
open _root_.ReductionDsl (B PK fig8CtT) in
theorem okc_fwdEvictC (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt') (encPt : Pt' → Bytes) (encT : Pt' → PublicKey)
    (decT : PublicKey → Option Pt') (lam : Pt') (qep q : ℕ) [SampleableType Pt'] {Γ : List (Ty (atomicSig ℓ Pt'))}
    (stE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (dfStepT ℓ Pt'))
    (qBE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ .bool)
    (wE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (B 32))
    (isDelE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ .bool)
    (pkE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ PK)
    (pq'E : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (B 32))
    (c'E : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt')))
    (hst : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) stE)
    (_hqB : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) qBE)
    (_hw : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) wE)
    (_hisDel : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) isDelE)
    (_hpk : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) pkE)
    (_hpq : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) pq'E)
    (_hc : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) c'E) :
    OKC (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam)
      (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E) := by
  unfold fwdEvictC
  gokd

open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (fwdHookC
  dfStepT) in
open _root_.ReductionDsl (B PK fig8CtT) in
theorem okc_fwdHookC (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt') (encPt : Pt' → Bytes) (encT : Pt' → PublicKey)
    (decT : PublicKey → Option Pt') (lam : Pt') (qep q : ℕ) [SampleableType Pt'] {Γ : List (Ty (atomicSig ℓ Pt'))}
    (stE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (dfStepT ℓ Pt'))
    (qBE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ .bool)
    (wE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (B 32))
    (isDelE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ .bool)
    (ci?E : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (.opt .nat))
    (pkE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ PK)
    (pq'E : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (B 32))
    (honestCE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt'))))
    (c'E : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt')))
    (hst : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) stE)
    (_hqB : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) qBE)
    (_hw : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) wE)
    (_hisDel : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) isDelE)
    (_hci : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) ci?E)
    (_hpk : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) pkE)
    (_hpq : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) pq'E)
    (_hhc : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) honestCE)
    (_hc : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) c'E) :
    OKC (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam)
      (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E
        honestCE c'E) := by
  unfold fwdHookC
  gokd

attribute [local irreducible]
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdEvictC
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdHookC

/-- `gokd` plus the split `fwdEvictC`/`fwdHookC` frames. -/
local macro "gokdF" : tactic =>
  `(tactic| repeat' (first | assumption | apply okc_fwdEvictC | apply okc_fwdHookC | gok_step |
    (dsimp only)))

open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (fwdRecvNewC
  fwdRecvSameC fwdRecvDispatchC) in
theorem okc_fwdRecvNewC (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt') (encPt : Pt' → Bytes) (encT : Pt' → PublicKey)
    (decT : PublicKey → Option Pt') (lam : Pt') (qep q : ℕ) [SampleableType Pt'] :
    OKC (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam)
      (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q) := by
  unfold fwdRecvNewC
  gokdF

open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (fwdRecvNewC
  fwdRecvSameC fwdRecvDispatchC) in
theorem okc_fwdRecvSameC (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt') (encPt : Pt' → Bytes) (encT : Pt' → PublicKey)
    (decT : PublicKey → Option Pt') (lam : Pt') (qep q : ℕ) [SampleableType Pt'] :
    OKC (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam)
      (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q) := by
  unfold fwdRecvSameC
  gokdF

open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfSendCorrStateT) in
theorem okc_dfCorrStepC (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt') (encPt : Pt' → Bytes) (encT : Pt' → PublicKey)
    (decT : PublicKey → Option Pt') (lam : Pt') (q : ℕ) [SampleableType Pt'] {Γ : List (Ty (atomicSig ℓ Pt'))}
    (stE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ (dfSendCorrStateT ℓ Pt'))
    (qE : Expr (atomicSessionOps ℓ Pt' C K Dh encPt encT decT lam) Γ .bool)
    (hst : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) stE)
    (hq : OKE (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam) qE) :
    OKC (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam)
      (dfCorrStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) idA idB q stE qE) := by
  unfold dfCorrStepC
  gokd

attribute [local irreducible]
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRecvNewC
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRecvSameC

section RenCompBridge

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr)

private theorem liftRen_eta' {S : Sig} {a : Ty S} {Γ Δ : List (Ty S)}
    (ξ : ∀ {u}, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Δ u) :
    (fun ⦃u⦄ (v : _root_.ReductionDsl.Var (a :: Γ) u) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen ξ v) =
    _root_.ReductionDsl.liftRen (fun ⦃_⦄ w => ξ w) := by
  funext u v; rcases v with _ | w' <;> rfl

private theorem renExpr_eq_renameM' {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Δ u) (e : Expr O Γ t) :
    renExpr ξ e = e.renameM (fun ⦃_⦄ v => ξ v) := by
  induction e generalizing Δ <;>
    simp only [renExpr, Expr.renameM, liftRen_eta', *]

private theorem renComp_eq_renameM' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {u}, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Δ u)
    (c : Comp O I Γ t) : renComp ξ c = c.renameM (fun ⦃_⦄ v => ξ v) := by
  induction c generalizing Δ <;>
    simp only [renComp, Comp.renameM, renExpr_eq_renameM', liftRen_eta', *]

end RenCompBridge

open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC) in
theorem okc_dfRecvHookC (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt') (encPt : Pt' → Bytes) (encT : Pt' → PublicKey)
    (decT : PublicKey → Option Pt') (lam : Pt') (qep q : ℕ) [SampleableType Pt'] :
    OKC (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam)
      (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q) := by
  have hN := okc_fwdRecvNewC (ℓ := ℓ) (W := W) C K idA idB Dh encPt encT decT lam qep q
  have hS := okc_fwdRecvSameC (ℓ := ℓ) (W := W) C K idA idB Dh encPt encT decT lam qep q
  unfold dfRecvHookC
  unfold Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRecvDispatchC
  simp only [renComp_eq_renameM']; repeat' (first | assumption | apply oke_dfPostSendStateE | gok_step)

attribute [local irreducible]
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd.dfRecvHookC

/-- The `G`-certificate for the lifted #52 step. -/
theorem dfStepHaltedC_okc (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt') (encPt : Pt' → Bytes)
    (encT : Pt' → PublicKey) (decT : PublicKey → Option Pt') (lam : Pt') (qep q : ℕ) [SampleableType Pt'] :
    OKC (H22 ℓ Pt') P22 (sessTblL ℓ Pt' W C K Dh encPt encT decT lam)
      (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q) := by
  have hR := okc_dfRecvHookC (ℓ := ℓ) (W := W) C K idA idB Dh encPt encT decT lam qep q
  unfold dfStepHaltedC
  dsimp only
  apply okc_caseSum'
  · gok
  · gokd
  · apply okc_caseSum'
    · gok
    · apply okc_bind'
      · gok
      · apply okc_bind'
        · apply okc_bind'
          · gok
          · unfold Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.wkTop1CompH
            exact okc_renameM _ _ hR
        · gok
    · apply okc_bind'
      · dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr.simDeliverForgeSendCorrSpec]
        exact okc_dfCorrStepC C K idA idB Dh encPt encT decT lam q _ _ (by gok) (by gok)
      · gok

end Step

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerDFOKC
