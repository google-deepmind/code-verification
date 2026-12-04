/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr  -- proof-setup: allow-public-import simFig8StepCorrC appears in public signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew  -- proof-setup: allow-public-import simFig8RecvNewSpec_of_fwd, recvHookOfBranchesC, and recvArmC appear in public signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame  -- proof-setup: allow-public-import simFig8FwdHookSpec and simFig8RecvSameSpec appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import sessTblL appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGInv  -- proof-setup: allow-public-import OKC appears in public signatures
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename

/-!
# `HonestSerLe` `OKC` Preservation for `#51` (`simFig8`) Corrupt & Receive Arms
(`Session/OuterDFSimHonestSerLeF8Recv`, #22 Fix B)

Untrusted, proofs only (`Computational/Proofs/`). Proves that the `#51` (`simFig8`) corrupt arm
(`simFig8StepCorrC`) and receive arms (`simFig8FwdHookSpec`, `simFig8RecvSameSpec`,
`simFig8RecvNewSpec_of_fwd`, `recvHookOfBranchesC`, and `recvArmC`) leave the `ssHonest` field
(`sC.1.2.2.2.2.1`) syntactically equal in `SuppC`, and therefore satisfy
`OuterDFSimHonestSerGInv.OKC (honT ℓ Pt) P₀ tbl` for **every** predicate `P₀` and operator table
`tbl` (including `honP` and `sessTblL`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLeF8Recv

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (B Comp Env Expr GhostStT Iface Ops Sig Ty Var atomicSessionOps atomicSig
  fig8CtT fig8SmIface get_liftRen recvResultT smQT smRT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet scBase scMk scSetBase ssHonest
  ssMk ssSetAmb ssSetMirWin)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrSomeOutE simFig8StepCorrBody
  simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C fwdHookInpT
  noneOutE recvArmC recvHookInpT recvHookOfBranchesC recvNewInpT recvNewOfFwdC recvNewSCAmbE
  recvOutT recvSameInpT rejOutE wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (fwaSC fwdAnsInpT fwhSC
  fwhToAnsInp
  onAccBase onAcceptInpT onAcceptPureAtomicC onAnsBase onAnswerInpT onAnswerPureAtomicC
  recvSameBranchAtomicC resyncInpT rsmSC rsySC semFwdAnswerAtomicC semFwdHookAtomicC
  semResyncAtomicC ssAcceptUpdate)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGInv (G GEnv G_of_noH NoH OKC
  hAt_of_ne okc_of_sem)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC SuppE)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename (suppE_renameM)

/-- Distinguished honest-entry type `(B 32 × fig8CtT)` (definitionally equal to `H22 ℓ Pt`). -/
abbrev honT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))

/-- Honest-entry wire-length predicate `|c.ser| ≤ |w|`. -/
@[expose] def honP {ℓ : ℕ} {Pt : Type} (wc : (honT ℓ Pt).denote) : Prop := wc.2.2.2.1.1.length ≤ wc.1.length

local macro "noH_tac" : tactic =>
  `(tactic| simp +decide only [NoH, honT, ne_eq, reduceCtorEq, Ty.prod.injEq, Ty.opt.injEq,
      Ty.list.injEq, Ty.sum.injEq, Ty.tbl.injEq, Ty.base.injEq, not_false_eq_true, and_true,
      true_and, false_and, and_false, not_and])

/-! ## 1. `renameM` & `callSub1C` transport for `SuppE` / `SuppC` -/

section RenameSupp

private theorem suppC_renameM {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      ∀ {v : t.denote},
      SuppC tbl (Comp.renameM ξ c) ρ₂ v → SuppC tbl c ρ₁ v := by
  intro Γ Δ ξ t c
  induction c generalizing Δ with
  | ret e =>
      intro _ _ hξ _ hv
      exact suppE_renameM tbl e hξ hv
  | bind c k ihc ihk =>
      intro _ _ hξ _ hv
      obtain ⟨vc, hc, hk⟩ := hv
      exact ⟨vc, ihc hξ hc, ihk (get_liftRen hξ vc) hk⟩
  | ite b c d ihc ihd =>
      intro _ _ hξ _ hv
      obtain ⟨vb, hb, hbr⟩ := hv
      refine ⟨vb, suppE_renameM tbl b hξ hb, ?_⟩
      cases vb
      · exact ihd hξ hbr
      · exact ihc hξ hbr
  | caseOpt e n s ihn ihs =>
      intro _ _ hξ _ hv
      obtain ⟨ve, he, hbr⟩ := hv
      refine ⟨ve, suppE_renameM tbl e hξ he, ?_⟩
      cases ve with
      | none => exact ihn hξ hbr
      | some x => exact ihs (get_liftRen hξ x) hbr
  | caseSum e l r ihl ihr =>
      intro _ _ hξ _ hv
      obtain ⟨ve, he, hbr⟩ := hv
      refine ⟨ve, suppE_renameM tbl e hξ he, ?_⟩
      cases ve with
      | inl x => exact ihl (get_liftRen hξ x) hbr
      | inr y => exact ihr (get_liftRen hξ y) hbr
  | sample _ _ | query _ _ | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
      intro _ _ _ _ _
      trivial

private theorem suppC_callSub1C {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (tbl : OpQTbl O T')
    {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I [a] t) (argE : Expr O Γ a) {ρ : Env Γ} {v : t.denote}
    (hv : SuppC tbl (callSub1C c argE) ρ v) :
    ∃ va : a.denote, SuppE tbl argE ρ va ∧ SuppC tbl c (.cons va .nil) v := by
  obtain ⟨va, hva, hwk⟩ := hv
  refine ⟨va, hva, suppC_renameM tbl c ?_ hwk⟩
  intro _ w
  cases w with
  | zero => rfl
  | succ w' => nomatch w'

end RenameSupp

/-! ## 2. `G (honT ℓ Pt)` equivalences on `simBaseT`, `simFullT`, `recvOutT`, & corrupt output -/

section GEquiv

variable {ℓ : ℕ} {Pt : Type} {P₀ : (honT ℓ Pt).denote → Prop}

private theorem G_simBaseT_iff (b : (simBaseT ℓ Pt).denote) :
    G (honT ℓ Pt) P₀ (simBaseT ℓ Pt) b ↔ G (honT ℓ Pt) P₀ (.list (honT ℓ Pt)) b.2.2.2.2.1 := by
  constructor
  · intro h
    exact h.2.2.2.2.2.2.2.2.2.1
  · intro h
    obtain ⟨mir, pq, pn, ua, hon, ch, am, st⟩ := b
    exact ⟨hAt_of_ne _ (by noH_tac), G_of_noH _ (by noH_tac), ⟨hAt_of_ne _ (by noH_tac), G_of_noH _ (by noH_tac),
        ⟨hAt_of_ne _ (by noH_tac), G_of_noH _ (by noH_tac), ⟨hAt_of_ne _ (by noH_tac), G_of_noH _ (by noH_tac),
            ⟨hAt_of_ne _ (by noH_tac), h, G_of_noH _ (by noH_tac)⟩⟩⟩⟩⟩

private theorem G_simFullT_iff (sC : (simFullT ℓ Pt).denote) : G (honT ℓ Pt) P₀ (simFullT ℓ Pt) sC ↔
      G (honT ℓ Pt) P₀ (.list (honT ℓ Pt)) sC.1.2.2.2.2.1 := by
  constructor
  · intro h
    exact (G_simBaseT_iff sC.1).1 h.2.1
  · intro h
    exact ⟨hAt_of_ne _ (by noH_tac), (G_simBaseT_iff sC.1).2 h, G_of_noH _ (by noH_tac)⟩

private theorem G_recvOutT_of_honest (out : (recvOutT ℓ Pt).denote)
    (h : G (honT ℓ Pt) P₀ (.list (honT ℓ Pt)) out.2.1.2.2.2.2.1) : G (honT ℓ Pt) P₀ (recvOutT ℓ Pt) out :=
  ⟨hAt_of_ne _ (by noH_tac), G_of_noH out.1 (by noH_tac), (G_simFullT_iff out.2).2 h⟩

private theorem G_corrOutT_of_honest (out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)).denote)
    (h : G (honT ℓ Pt) P₀ (.list (honT ℓ Pt)) out.2.1.2.2.2.2.1) :
    G (honT ℓ Pt) P₀ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) out :=
  ⟨hAt_of_ne _ (by noH_tac), G_of_noH out.1 (by noH_tac), (G_simFullT_iff out.2).2 h⟩

end GEquiv

/-! ## 3. Pure state-record `SuppE` `ssHonest` extraction helpers -/

section StatePlumbing

variable {ℓ : ℕ} {Pt : Type} {O' : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}

local notation "sSig" => atomicSig ℓ Pt

private theorem suppE_ssMk_honest (tbl : OpQTbl O' T') {Γ : List (Ty (sSig))}
    {mir pq pn ua hon ch am st} {ρ : Env Γ} {b : (simBaseT ℓ Pt).denote}
    (hv : SuppE tbl (ssMk mir pq pn ua hon ch am st) ρ b) : SuppE tbl hon ρ b.2.2.2.2.1 := by
  obtain ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨vhon, _, hhon, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
  exact hhon

private theorem suppE_scMk_base (tbl : OpQTbl O' T') {Γ : List (Ty (sSig))}
    {base kept sent snaps} {ρ : Env Γ} {sC : (simFullT ℓ Pt).denote}
    (hv : SuppE tbl (scMk base kept sent snaps) ρ sC) : SuppE tbl base ρ sC.1 := by
  obtain ⟨vb, _, hb, _, rfl⟩ := hv
  exact hb

private theorem suppE_ssHonest (tbl : OpQTbl O' T') {Γ : List (Ty (sSig))}
    {bE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ} {hon : (Ty.list (honT ℓ Pt)).denote}
    (hv : SuppE tbl (ssHonest bE) ρ hon) : ∃ b : (simBaseT ℓ Pt).denote, SuppE tbl bE ρ b ∧ hon = b.2.2.2.2.1 := by
  obtain ⟨v1, ⟨v2, ⟨v3, ⟨v4, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
  exact ⟨b, hb, rfl⟩

private theorem suppE_ssAcceptUpdate (tbl : OpQTbl O' T') {Γ : List (Ty (sSig))}
    {sE : Expr O' Γ (simBaseT ℓ Pt)} {qE mirE csE pq'E} {ρ : Env Γ} {b : (simBaseT ℓ Pt).denote}
    (hv : SuppE tbl (ssAcceptUpdate sE qE mirE csE pq'E) ρ b) :
    ∃ s : (simBaseT ℓ Pt).denote, SuppE tbl sE ρ s ∧ b.2.2.2.2.1 = s.2.2.2.2.1 :=
  suppE_ssHonest tbl (suppE_ssMk_honest tbl hv)

private theorem suppE_ssSetMirWin [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (sSig))} {sE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ} {b : (simBaseT ℓ Pt).denote}
    (hv : SuppE tbl (ssSetMirWin sE) ρ b) :
    ∃ s : (simBaseT ℓ Pt).denote, SuppE tbl sE ρ s ∧ b.2.2.2.2.1 = s.2.2.2.2.1 := by
  obtain ⟨s, hs, hbody⟩ := hv
  obtain ⟨s', hs', heq⟩ := suppE_ssHonest tbl (suppE_ssMk_honest tbl hbody)
  cases hs'
  exact ⟨s, hs, heq⟩

private theorem suppE_ssSetAmb [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (sSig))} {sE : Expr O' Γ (simBaseT ℓ Pt)} {aE : Expr O' Γ .nat}
    {ρ : Env Γ} {b : (simBaseT ℓ Pt).denote} (hv : SuppE tbl (ssSetAmb sE aE) ρ b) :
    ∃ s : (simBaseT ℓ Pt).denote, SuppE tbl sE ρ s ∧ b.2.2.2.2.1 = s.2.2.2.2.1 := by
  obtain ⟨_, ⟨s, _, hs, _, rfl⟩, hbody⟩ := hv
  obtain ⟨s', ⟨p, hp, rfl⟩, heq⟩ := suppE_ssHonest tbl (suppE_ssMk_honest tbl hbody)
  cases hp
  exact ⟨s, hs, heq⟩

private theorem suppE_scSetBase [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (sSig))} {sCE : Expr O' Γ (simFullT ℓ Pt)}
    {bE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ} {sC : (simFullT ℓ Pt).denote}
    (hv : SuppE tbl (scSetBase sCE bE) ρ sC) : ∃ b : (simBaseT ℓ Pt).denote, SuppE tbl bE ρ b ∧ sC.1 = b := by
  obtain ⟨_, ⟨_, b, _, hb, rfl⟩, hbody⟩ := hv
  obtain ⟨p, hp, heq⟩ := suppE_scMk_base tbl hbody
  cases hp
  exact ⟨b, hb, heq⟩

private theorem suppE_recvNewSCAmbE [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (sSig))} {sCE : Expr O' Γ (simFullT ℓ Pt)}
    {qBE : Expr O' Γ .bool} {ρ : Env Γ} {sC : (simFullT ℓ Pt).denote}
    (hv : SuppE tbl (recvNewSCAmbE sCE qBE) ρ sC) :
    ∃ s₀ : (simFullT ℓ Pt).denote, SuppE tbl sCE ρ s₀ ∧ sC.1.2.2.2.2.1 = s₀.1.2.2.2.2.1 := by
  obtain ⟨_, ⟨s₀, _, hs₀, _, rfl⟩, vc, _, hbr⟩ := hv
  cases vc
  · obtain ⟨p, hp, rfl⟩ := hbr
    cases hp
    exact ⟨s₀, hs₀, rfl⟩
  · obtain ⟨b, hb, hbEq⟩ := suppE_scSetBase tbl hbr
    obtain ⟨b₀, ⟨s', ⟨p, hp, rfl⟩, rfl⟩, hhon⟩ := suppE_ssSetAmb tbl hb
    cases hp
    exact ⟨s₀, hs₀, by rw [hbEq, hhon]; rfl⟩

end StatePlumbing

/-! ## 4. Corrupt arm: `simFig8StepCorrC` `SuppC` equality & `OKC` -/

section CorruptArm

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ι' : Type} {T' : OracleSpec ι'}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

omit [SampleableType Pt] in
private theorem suppE_corrSomeOutE (tbl : OpQTbl AOps T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (idA idB : IdentityKey) (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (ReductionDsl.fig8StT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)).denote}
    (hv : SuppE tbl (corrSomeOutE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB q sE qE stE) ρ out) :
    ∃ s₀ : (simFullT ℓ Pt).denote, SuppE tbl sE ρ s₀ ∧ out.2.1.2.2.2.2.1 = s₀.1.2.2.2.2.1 := by
  obtain ⟨_, ⟨s₀, _, hs₀, _, rfl⟩, vch, _, vgh, _, hret⟩ := hv
  obtain ⟨_, sC', _, hsC', rfl⟩ := hret
  have hbase := suppE_scMk_base tbl hsC'
  obtain ⟨b2, ⟨s2, ⟨p2, hp2, rfl⟩, rfl⟩, hhon⟩ := suppE_ssHonest tbl (suppE_ssMk_honest tbl hbase)
  cases hp2
  exact ⟨s₀, hs₀, hhon⟩

private theorem suppC_simFig8StepCorrBody (tbl : OpQTbl AOps T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (idA idB : IdentityKey) (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    {ρ : Env Γ} {out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)).denote}
    (hv : SuppC tbl (simFig8StepCorrBody (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q sE qE) ρ out) :
    ∃ s₀ : (simFullT ℓ Pt).denote, SuppE tbl sE ρ s₀ ∧ out.2.1.2.2.2.2.1 = s₀.1.2.2.2.2.1 := by
  obtain ⟨_, ⟨s₀, vq, hs₀, _, rfl⟩, vb, _, hbr⟩ := hv
  cases vb
  · dsimp only at hbr
    obtain ⟨vst?, _, ve, hve, hopt⟩ := hbr
    cases hve
    cases vst? with
    | none =>
        obtain ⟨_, sC', _, ⟨p, hp, rfl⟩, rfl⟩ := hopt
        cases hp
        exact ⟨s₀, hs₀, rfl⟩
    | some _ =>
        obtain ⟨s', ⟨p, hp, rfl⟩, hhon⟩ := suppE_corrSomeOutE tbl idA idB q _ _ _ hopt
        cases hp
        exact ⟨s₀, hs₀, hhon⟩
  · dsimp only at hbr
    obtain ⟨_, sC', _, ⟨p, hp, rfl⟩, rfl⟩ := hbr
    cases hp
    exact ⟨s₀, hs₀, rfl⟩

/-- Every `SuppC` output of `simFig8StepCorrC` preserves `ssHonest` (`out.2.1.2.2.2.2.1`)
identically. -/
theorem simFig8StepCorrC_suppC_honest (tbl : OpQTbl AOps T') (idA idB : IdentityKey) (q : ℕ)
    (ρ : Env [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
    (out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)).denote)
    (hv : SuppC tbl (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q) ρ out) :
    out.2.1.2.2.2.2.1 = (ρ.get .zero).1.2.2.2.2.1 := by
  obtain ⟨v1, _, h1⟩ := hv
  cases v1 with
  | inl _ =>
      obtain ⟨_, _, _, h, rfl⟩ := h1
      rw [show _ = _ from h]; rfl
  | inr r1 =>
      obtain ⟨v2, _, h2⟩ := h1
      cases v2 with
      | inl _ =>
          obtain ⟨_, _, _, h, rfl⟩ := h2
          rw [show _ = _ from h]; rfl
      | inr r2 =>
          obtain ⟨v3, _, h3⟩ := h2
          cases v3 with
          | inl _ =>
              obtain ⟨_, _, _, h, rfl⟩ := h3
              rw [show _ = _ from h]; rfl
          | inr r3 =>
              obtain ⟨v4, _, h4⟩ := h3
              cases v4 with
              | inl _ =>
                  obtain ⟨_, _, _, h, rfl⟩ := h4
                  rw [show _ = _ from h]; rfl
              | inr _ =>
                  obtain ⟨s₀, hs₀, hhon⟩ := suppC_simFig8StepCorrBody tbl idA idB q _ _ h4
                  have hget : s₀ = ρ.get .zero := hs₀
                  rw [hhon, hget]

/-- **`OKC` preservation for `simFig8StepCorrC`** (polymorphic in `P₀` and `tbl`). -/
theorem simFig8StepCorrC_okc (P₀ : (honT ℓ Pt).denote → Prop) (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (q : ℕ) : OKC (honT ℓ Pt) P₀ tbl
      (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q) := by
  refine okc_of_sem tbl _ fun ρ out hρ hv => ?_
  have hhon := simFig8StepCorrC_suppC_honest tbl idA idB q ρ out hv
  have hG0 : G (honT ℓ Pt) P₀ (.list (honT ℓ Pt)) (ρ.get .zero).1.2.2.2.2.1 := by
    rcases ρ with _ | ⟨s₀, _⟩
    exact (G_simFullT_iff s₀).1 hρ.1
  exact G_corrOutT_of_honest out (hhon ▸ hG0)

end CorruptArm

/-! ## 5. Receive arms: `onAcceptPure`, `onAnswerPure`, `semResync`, `semFwdAnswer`, `semFwdHook`,
`recvSame`, `recvNew`, `recvHookOfBranchesC`, and `recvArmC` -/

section ReceiveArms

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ι' : Type} {T' : OracleSpec ι'}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem suppC_onAcceptPureAtomicC (tbl : OpQTbl AOps T') {Γ : List (Ty (atomicSig ℓ Pt))} (L qep : ℕ)
    (inpE : Expr AOps Γ (onAcceptInpT ℓ Pt)) {ρ : Env Γ}
    {out : (Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)).denote}
    (hv : SuppC tbl (onAcceptPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) L qep inpE) ρ out) :
    ∃ x : (onAcceptInpT ℓ Pt).denote, SuppE tbl inpE ρ x ∧ out.2.2.2.2.2.1 = x.1.2.2.2.2.1 := by
  obtain ⟨x, hx, vcs, _, vc_del, _, hdel⟩ := hv
  cases vc_del
  · obtain ⟨vc_lt, _, hlt⟩ := hdel
    cases vc_lt
    · obtain ⟨vc_triv, _, htriv⟩ := hlt
      cases vc_triv
      · obtain ⟨_, bOut, _, hbOut, rfl⟩ := htriv
        obtain ⟨s, ⟨p, hp, rfl⟩, hhon⟩ := suppE_ssSetMirWin tbl hbOut
        cases hp
        exact ⟨x, hx, hhon⟩
      · obtain ⟨_, bOut, _, hbOut, rfl⟩ := htriv
        obtain ⟨s, ⟨p, hp, rfl⟩, hhon⟩ := suppE_ssAcceptUpdate tbl hbOut
        cases hp
        exact ⟨x, hx, hhon⟩
    · obtain ⟨_, bOut, _, ⟨p, hp, rfl⟩, rfl⟩ := hlt
      cases hp
      exact ⟨x, hx, rfl⟩
  · obtain ⟨vtr, _, hopt⟩ := hdel
    cases vtr with
    | none =>
        obtain ⟨_, bOut, _, ⟨p, hp, rfl⟩, rfl⟩ := hopt
        cases hp
        exact ⟨x, hx, rfl⟩
    | some _ =>
        obtain ⟨_, bOut, _, hbOut, rfl⟩ := hopt
        obtain ⟨s, ⟨p, hp, rfl⟩, hhon⟩ := suppE_ssAcceptUpdate tbl hbOut
        cases hp
        exact ⟨x, hx, hhon⟩

private theorem suppC_onAnswerPureAtomicC (tbl : OpQTbl AOps T') {Γ : List (Ty (atomicSig ℓ Pt))} (L qep : ℕ)
    (inpE : Expr AOps Γ (onAnswerInpT ℓ Pt)) {ρ : Env Γ}
    {out : (Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)).denote}
    (hv : SuppC tbl (onAnswerPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) L qep inpE) ρ out) :
    ∃ x : (onAnswerInpT ℓ Pt).denote, SuppE tbl inpE ρ x ∧ out.2.2.2.2.2.1 = x.1.2.2.2.2.1 := by
  obtain ⟨x, hx, vres?, _, hopt⟩ := hv
  cases vres? with
  | none =>
      obtain ⟨_, bOut, _, ⟨p, hp, rfl⟩, rfl⟩ := hopt
      cases hp
      exact ⟨x, hx, rfl⟩
  | some r =>
      obtain ⟨vsum, _, hsum⟩ := hopt
      cases vsum with
      | inl _ =>
          obtain ⟨_, bOut, _, ⟨p, hp, rfl⟩, rfl⟩ := hsum
          cases hp
          exact ⟨x, hx, rfl⟩
      | inr _ =>
          obtain ⟨y, ⟨b, _, ⟨p, hp, rfl⟩, _, rfl⟩, hhon⟩ := suppC_onAcceptPureAtomicC tbl L qep _ hsum
          cases hp
          exact ⟨x, hx, hhon⟩

private theorem suppC_semResyncAtomicC (tbl : OpQTbl AOps T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (idA idB : IdentityKey) (L qep T : ℕ)
    (inpE : Expr AOps Γ (resyncInpT ℓ Pt)) {ρ : Env Γ} {out : (recvOutT ℓ Pt).denote}
    (hv : SuppC tbl (semResyncAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L qep T inpE) ρ out) :
    ∃ x : (resyncInpT ℓ Pt).denote, SuppE tbl inpE ρ x ∧ out.2.1.2.2.2.2.1 = x.1.1.2.2.2.2.1 := by
  obtain ⟨x, hx, vr?, _, hopt⟩ := hv
  cases vr? with
  | none =>
      obtain ⟨_, _, _, ⟨p, hp, rfl⟩, rfl⟩ := hopt
      cases hp
      exact ⟨x, hx, rfl⟩
  | some _ =>
      obtain ⟨vq, _, vdl?, _, hdl⟩ := hopt
      cases vdl? with
      | none =>
          obtain ⟨_, _, _, ⟨p, hp, rfl⟩, rfl⟩ := hdl
          cases hp
          exact ⟨x, hx, rfl⟩
      | some _ =>
          obtain ⟨vsum, _, hsum⟩ := hdl
          cases vsum with
          | inl _ =>
              obtain ⟨_, _, _, ⟨p, hp, rfl⟩, rfl⟩ := hsum
              cases hp
              exact ⟨x, hx, rfl⟩
          | inr _ =>
              obtain ⟨accOut, hacc, hret⟩ := hsum
              obtain ⟨y, ⟨b, _, ⟨sC, ⟨p, hp, rfl⟩, rfl⟩, _, rfl⟩, hhon⟩ :=
                suppC_onAcceptPureAtomicC tbl L qep _ hacc
              cases hp
              obtain ⟨_, sC', _, hsC', rfl⟩ := hret
              obtain ⟨pAcc, hpAcc, hsC1⟩ := suppE_scMk_base tbl hsC'
              cases hpAcc
              exact ⟨x, hx, by rw [hsC1]; exact hhon⟩

private theorem suppC_semFwdAnswerAtomicC (tbl : OpQTbl AOps T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (idA idB : IdentityKey) (L qep T : ℕ)
    (inpE : Expr AOps Γ (fwdAnsInpT ℓ Pt)) {ρ : Env Γ} {out : (recvOutT ℓ Pt).denote}
    (hv : SuppC tbl (semFwdAnswerAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L qep T inpE) ρ out) :
    ∃ x : (fwdAnsInpT ℓ Pt).denote, SuppE tbl inpE ρ x ∧ out.2.1.2.2.2.2.1 = x.1.1.2.2.2.2.1 := by
  obtain ⟨x, hx, vq, _, ansOut, hans, hret⟩ := hv
  obtain ⟨y, ⟨b, _, ⟨sC, ⟨p, hp, rfl⟩, rfl⟩, _, rfl⟩, hhon⟩ := suppC_onAnswerPureAtomicC tbl L qep _ hans
  cases hp
  obtain ⟨_, sC', _, hsC', rfl⟩ := hret
  obtain ⟨pAns, hpAns, hsC1⟩ := suppE_scMk_base tbl hsC'
  cases hpAns
  exact ⟨x, hx, by rw [hsC1]; exact hhon⟩

private theorem suppC_semFwdHookAtomicC (tbl : OpQTbl AOps T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    (inpE : Expr AOps Γ (fwdHookInpT ℓ Pt)) {ρ : Env Γ} {out : (recvOutT ℓ Pt).denote}
    (hv : SuppC tbl (semFwdHookAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L qep B_cap T Kc inpE) ρ out) :
    ∃ x : (fwdHookInpT ℓ Pt).denote, SuppE tbl inpE ρ x ∧ out.2.1.2.2.2.2.1 = x.1.1.2.2.2.2.1 := by
  obtain ⟨x, hx, vhon?, _, hopt⟩ := hv
  cases vhon? with
  | none =>
      obtain ⟨y, ⟨sC, _, ⟨p, hp, rfl⟩, _, rfl⟩, hhon⟩ := suppC_semFwdAnswerAtomicC tbl idA idB L qep T _ hopt
      cases hp
      exact ⟨x, hx, hhon⟩
  | some _ =>
      obtain ⟨vc, _, hbr⟩ := hopt
      cases vc
      · obtain ⟨y, ⟨sC, _, ⟨p, hp, rfl⟩, _, rfl⟩, hhon⟩ :=
          suppC_semFwdAnswerAtomicC tbl idA idB L qep T _ hbr
        cases hp
        exact ⟨x, hx, hhon⟩
      · obtain ⟨vcks, _, vcks?, _, hcks⟩ := hbr
        cases vcks? with
        | none =>
            obtain ⟨_, _, _, ⟨p, hp, rfl⟩, rfl⟩ := hcks
            cases hp
            exact ⟨x, hx, rfl⟩
        | some _ =>
            obtain ⟨y, ⟨sC, _, ⟨p, hp, rfl⟩, _, rfl⟩, hhon⟩ := suppC_semResyncAtomicC tbl idA idB L qep T _ hcks
            cases hp
            exact ⟨x, hx, hhon⟩

private theorem suppC_recvSameBranchAtomicC (tbl : OpQTbl AOps T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    (inpE : Expr AOps Γ (recvSameInpT ℓ Pt)) {ρ : Env Γ} {out : (recvOutT ℓ Pt).denote}
    (hv : SuppC tbl (recvSameBranchAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L qep B_cap T Kc inpE) ρ out) :
    ∃ x : (recvSameInpT ℓ Pt).denote, SuppE tbl inpE ρ x ∧ out.2.1.2.2.2.2.1 = x.1.1.2.2.2.2.1 := by
  obtain ⟨x, hx, vrej, _, hbr⟩ := hv
  cases vrej
  · obtain ⟨y, ⟨sC, _, ⟨p, hp, rfl⟩, _, rfl⟩, hhon⟩ :=
      suppC_semFwdHookAtomicC tbl idA idB L qep B_cap T Kc _ hbr
    cases hp
    exact ⟨x, hx, hhon⟩
  · obtain ⟨_, _, _, ⟨p, hp, rfl⟩, rfl⟩ := hbr
    cases hp
    exact ⟨x, hx, rfl⟩

private theorem suppC_recvNewOfFwdC (tbl : OpQTbl AOps T')
    (fwdHookC : Comp AOps (fig8SmIface ℓ Pt) [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt))
    (hfwd : ∀ (y : (fwdHookInpT ℓ Pt).denote) (out : (recvOutT ℓ Pt).denote),
      SuppC tbl fwdHookC (.cons y .nil) out → out.2.1.2.2.2.2.1 = y.1.1.2.2.2.2.1)
    (inp : (recvNewInpT ℓ Pt).denote) (out : (recvOutT ℓ Pt).denote)
    (hv : SuppC tbl (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) fwdHookC) (.cons inp .nil) out) :
    out.2.1.2.2.2.2.1 = inp.1.1.2.2.2.2.1 := by
  obtain ⟨ver, _, her⟩ := hv
  cases ver
  · obtain ⟨sCAmb, hsCAmb, vrng, _, hrng⟩ := her
    obtain ⟨s₀, ⟨p₀, hp₀, rfl⟩, hambHon⟩ := suppE_recvNewSCAmbE tbl hsCAmb
    cases hp₀
    cases vrng
    · obtain ⟨vt?, _, ht?⟩ := hrng
      cases vt? with
      | none =>
          obtain ⟨_, sOut, _, hsOut, rfl⟩ := ht?
          cases hsOut
          exact hambHon
      | some _ =>
          obtain ⟨vep, _, hep⟩ := ht?
          cases vep
          · obtain ⟨y, ⟨sOut, _, hsOut, _, rfl⟩, hcall⟩ := suppC_callSub1C tbl fwdHookC _ hep
            cases hsOut
            exact (hfwd _ out hcall).trans hambHon
          · obtain ⟨_, sOut, _, hsOut, rfl⟩ := hep
            cases hsOut
            exact hambHon
    · obtain ⟨_, sOut, _, hsOut, rfl⟩ := hrng
      cases hsOut
      exact hambHon
  · obtain ⟨_, _, _, ⟨p₀, hp₀, rfl⟩, rfl⟩ := her
    cases hp₀
    rfl

/-- **`OKC` preservation for `simFig8RecvSameSpec.comp`** (polymorphic in `P₀` and `tbl`). -/
theorem simFig8RecvSameSpec_okc (P₀ : (honT ℓ Pt).denote → Prop) (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (qep q : ℕ) : OKC (honT ℓ Pt) P₀ tbl
      (simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp := by
  refine okc_of_sem tbl _ fun ρ out hρ hv => ?_
  rcases ρ with _ | ⟨inp, _⟩
  obtain ⟨x, hx, hhon⟩ :=
    suppC_recvSameBranchAtomicC tbl idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0 hv
  cases hx
  exact G_recvOutT_of_honest out (hhon ▸ (G_simFullT_iff inp.1).1 hρ.1.2.1)

/-- **`OKC` preservation for `recvNewOfFwdC`** from `ssHonest`-preservation of `fwdHookC`. -/
theorem recvNewOfFwdC_okc (P₀ : (honT ℓ Pt).denote → Prop) (tbl : OpQTbl AOps T')
    (fwdHookC : Comp AOps (fig8SmIface ℓ Pt) [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt))
    (hfwd : ∀ (y : (fwdHookInpT ℓ Pt).denote) (out : (recvOutT ℓ Pt).denote),
      SuppC tbl fwdHookC (.cons y .nil) out → out.2.1.2.2.2.2.1 = y.1.1.2.2.2.2.1) :
    OKC (honT ℓ Pt) P₀ tbl
      (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) fwdHookC) := by
  refine okc_of_sem tbl _ fun ρ out hρ hv => ?_
  rcases ρ with _ | ⟨inp, _ | _⟩
  have hhon := suppC_recvNewOfFwdC tbl fwdHookC hfwd inp out hv
  exact G_recvOutT_of_honest out (hhon ▸ (G_simFullT_iff inp.1).1 hρ.1.2.1)

/-- **`OKC` preservation for `recvNewOfFwdC` on `simFig8FwdHookSpec.comp`**. -/
theorem simFig8RecvNewSpec_okc (P₀ : (honT ℓ Pt).denote → Prop) (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (qep q : ℕ) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
      idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    OKC (honT ℓ Pt) P₀ tbl newSpec.comp :=
  recvNewOfFwdC_okc P₀ tbl
    (semFwdHookAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0)
    fun _ _ hy => by
      obtain ⟨_, hx, hh⟩ :=
        suppC_semFwdHookAtomicC tbl idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0 hy
      cases hx
      exact hh

/-- **`OKC` preservation for `recvHookOfBranchesC`** from `OKC` on `sameBranchC` and `newBranchC`
(via `SuppC` + `callSub1C`). -/
theorem recvHookOfBranchesC_okc (P₀ : (honT ℓ Pt).denote → Prop) (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (Lq : ℕ)
    (sameBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt))
    (hsame : OKC (honT ℓ Pt) P₀ tbl sameBranchC) (hnew : OKC (honT ℓ Pt) P₀ tbl newBranchC) :
    OKC (honT ℓ Pt) P₀ tbl
      (recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) idA idB Lq sameBranchC newBranchC) := by
  refine okc_of_sem tbl _ fun ρ out hρ hv => ?_
  rcases ρ with _ | ⟨inp, _⟩
  have hGinp : G (honT ℓ Pt) P₀ (simFullT ℓ Pt) inp.1 := hρ.1.2.1
  obtain ⟨vref, _, href⟩ := hv
  cases vref
  · obtain ⟨vp?, _, vp0, hvp0, hparse⟩ := href
    cases hvp0
    cases vp? with
    | none =>
        obtain ⟨_, _, _, ⟨p, hp, rfl⟩, rfl⟩ := hparse
        cases hp
        exact G_recvOutT_of_honest _ ((G_simFullT_iff inp.1).1 hGinp)
    | some _ =>
        obtain ⟨vhon?, _, vci?, _, hci⟩ := hparse
        cases vci? with
        | none =>
            obtain ⟨y, ⟨sC, tail, ⟨p, hp, rfl⟩, _, rfl⟩, hcall⟩ := suppC_callSub1C tbl newBranchC _ hci
            cases hp
            have hGy : G (honT ℓ Pt) P₀ (recvNewInpT ℓ Pt) (inp.1, tail) :=
              ⟨hAt_of_ne _ (by noH_tac), hGinp, G_of_noH tail (by noH_tac)⟩
            exact OuterDFSimHonestSerGInv.suppC_G tbl newBranchC (.cons (inp.1, tail) .nil) out
              hnew ⟨hGy, trivial⟩ hcall
        | some _ =>
            obtain ⟨y, ⟨sC, tail, ⟨p, hp, rfl⟩, _, rfl⟩, hcall⟩ := suppC_callSub1C tbl sameBranchC _ hci
            cases hp
            have hGy : G (honT ℓ Pt) P₀ (recvSameInpT ℓ Pt) (inp.1, tail) :=
              ⟨hAt_of_ne _ (by noH_tac), hGinp, G_of_noH tail (by noH_tac)⟩
            exact OuterDFSimHonestSerGInv.suppC_G tbl sameBranchC (.cons (inp.1, tail) .nil) out
              hsame ⟨hGy, trivial⟩ hcall
  · obtain ⟨_, _, _, ⟨p, hp, rfl⟩, rfl⟩ := href
    cases hp
    exact G_recvOutT_of_honest _ ((G_simFullT_iff inp.1).1 hGinp)

/-- **Assembled `OKC` preservation for the `#51` `simFig8HaltedRawStepC` `recvHookC`**. -/
theorem simFig8RecvHookC_okc (P₀ : (honT ℓ Pt).denote → Prop) (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (qep q : ℕ) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
      idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    OKC (honT ℓ Pt) P₀ tbl
      (recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) idA idB q sameSpec.comp newSpec.comp) := by
  intro fwdSpec sameSpec newSpec
  exact recvHookOfBranchesC_okc P₀ tbl idA idB q sameSpec.comp newSpec.comp
    (simFig8RecvSameSpec_okc P₀ tbl idA idB qep q) (simFig8RecvNewSpec_okc P₀ tbl idA idB qep q)

end ReceiveArms

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLeF8Recv
