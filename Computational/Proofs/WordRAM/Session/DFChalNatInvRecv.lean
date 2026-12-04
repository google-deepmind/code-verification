/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT, dfStepHaltedC, dfRecvHookC, dfRecvInT, dfRecvOutT, dfStepT, kDecOutT appear in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef -- proof-setup: allow-public-import CtNatLt60, DFChalNatInv, F8ChalNatBase, HonestCtNatLt60 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA -- proof-setup: allow-public-import SuppCA, SuppE, OpQTbl appear in exported signatures
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Session.DFChalNatInvSendCorr
import Computational.Proofs.WordRAM.Session.F8ChalNatInvRecv
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename

/-!
# `DFChalNatInv` preservation for the `#52` (`simDeliverForge`) receive hook (`#22`, `#52`)

**Not trusted** (`Computational/Proofs/` only). Proves `dfChalNat_recvHook`: full `SuppCA`
preservation of `F8ChalNatBase qep` on `vr.2.1.1` and `∀ c ∈ vr.2.2, CtNatLt60 c` across
`dfRecvHookC`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq pGet posSender)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicPureOp B Comp Env Expr Iface Ops PK PlainT PtT Sig Ty Var
  atomicSessionOps atomicSig fig8CtT fig8SmIfaceDF lctT smQT smRrT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp sessPureOp)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT dfStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (kDecOutT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simBaseT simFullT
  simRecT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet mEpoch mInTransitE mTrans
  modifyChainAcceptC sOpPure scBase srecCt srecPos ssHonest ssMir)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfRecvInT
  dfRecvNewInT dfRecvOutT dfRecvSameInT dfStepT fwdAnswerC fwdEvalCKSC fwdEvictC fwdEvictedE
  fwdHonestCE fwdHookC fwdMkCE fwdOnAcceptC fwdOnAcceptFinishE fwdProbeC fwdRecvDispatchC
  fwdRecvNewC fwdRecvSameC fwdResyncC fwdScAcceptUpdateE fwdScAmbE singletonWk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Session.DFChalNatInvSendCorr (dfChalNatInv_step_of_recv)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE suppE_eq_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename (suppCA_renameM)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 DFChalNatInv F8ChalNatBase
  HonestCtNatLt60)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvRecv (ghostAcceptC_suppCA_epoch
  suppCA_knownSeedDecryptAtomicFastC_epoch_le suppE_getChainDE_epoch_lt60
  suppE_keptEvalAtomicE_epoch_le suppE_listGetDConstE suppE_listSetAtConstE suppE_pGet
  suppE_pushChainE suppE_scSetBase suppE_sentEvalAtomicE_epoch_le suppE_ssAcceptUpdate_f8ChalNat
  suppE_ssChains suppE_ssSetAmb suppE_ssSetMirWin_f8ChalNat)

namespace Computational.Proofs.WordRAM.Session.DFChalNatInvRecv

section RecvHookProof

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ι' : Type} {T' : OracleSpec ι'}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem suppCA_renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (tbl : OpQTbl O T')
    (Qa : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → Prop)
    {Γ Δ : List (Ty S₀)} (f : ∀ {u}, Var Γ u → Var Δ u) {t : Ty S₀} (c : Comp O I Γ t)
    {ρ₁ : Env Γ} {ρ₂ : Env Δ} (hf : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (f v) = ρ₁.get v) {v : t.denote}
    (hv : SuppCA tbl Qa (renComp f c) ρ₂ v) : SuppCA tbl Qa c ρ₁ v := by
  rw [renComp_eq_renameM] at hv; exact suppCA_renameM tbl Qa c hf hv

omit [SampleableType Pt] in
private theorem suppE_fwdScAmbE_f8ChalNat (tbl : OpQTbl AOps T') {Γ : List (Ty ASig)} {qep : ℕ}
    {sCE : Expr AOps Γ (simFullT ℓ Pt)} {qBE : Expr AOps Γ .bool} {ρ : Env Γ} {sC : (simFullT ℓ Pt).denote}
    (hv : SuppE tbl (fwdScAmbE C K Dh encPt encT decT lam sCE qBE) ρ sC)
    (hInp : ∀ s0, SuppE tbl sCE ρ s0 → F8ChalNatBase qep s0.1) : F8ChalNatBase qep sC.1 := by
  obtain ⟨_, ⟨s0, _, hs0, _, rfl⟩, vc, _, hbr⟩ := hv
  obtain ⟨hEp, hTr, hCA, hCB, hHon⟩ := hInp s0 hs0
  cases vc
  · obtain ⟨_, hp, rfl⟩ := hbr; cases hp; exact ⟨hEp, hTr, hCA, hCB, hHon⟩
  · obtain ⟨b, hb, hbEq⟩ := suppE_scSetBase tbl hbr
    obtain ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, hm, hh, hc⟩ := suppE_ssSetAmb tbl hb; cases hp; rw [hbEq]
    exact ⟨hm ▸ hEp, hm ▸ hTr, hc ▸ hCA, hc ▸ hCB, hh ▸ hHon⟩

omit [SampleableType Pt] in
private theorem suppE_fwdScAcceptUpdateE_base (tbl : OpQTbl AOps T') {Γ : List (Ty ASig)}
    (idA idB : IdentityKey) (T : ℕ) {sCE : Expr AOps Γ (simFullT ℓ Pt)} {base'E : Expr AOps Γ (simBaseT ℓ Pt)}
    {qBE : Expr AOps Γ .bool} {cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))} {ρ : Env Γ} {sCOut : (simFullT ℓ Pt).denote}
    (hv : SuppE tbl (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T sCE base'E qBE cE) ρ sCOut) :
    ∃ b' : (simBaseT ℓ Pt).denote, SuppE tbl base'E ρ b' ∧ sCOut.1 = b' := by
  obtain ⟨_, ⟨_, _, _, ⟨b', _, hb', _, rfl⟩, rfl⟩, _, _, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, _, rfl⟩ := hv; cases hp; exact ⟨b', hb', rfl⟩

omit [SampleableType Pt] in
private theorem suppE_fwdHonestCE_lt60 (tbl : OpQTbl AOps T') {Γ : List (Ty ASig)} (Lq : ℕ)
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    {ρ : Env Γ} {c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hv : SuppE tbl (fwdHonestCE C K Dh encPt encT decT lam Lq sE qBE wE) ρ (some c))
    (hHon : ∀ s, SuppE tbl sE ρ s → HonestCtNatLt60 (ℓ := ℓ) (Pt := Pt) s.2.2.2.2.1)
    (hPure : ∀ o : AtomicPureOp, tbl (.inl (.inl (.inl (.inl o)))) = none) : CtNatLt60 c := by
  obtain ⟨_, ⟨vs, _, hvs, ⟨vq, vw, _, _, rfl⟩, rfl⟩, vfind, hfind, hopt⟩ := hv
  cases vfind with | none => cases hopt | some wc => ?_
  obtain ⟨_, ⟨_, hwc0, rfl⟩, hsome⟩ := hopt; cases hwc0; injection hsome with hcEq; subst hcEq
  let findE : Expr AOps (.prod (simBaseT ℓ Pt) (.prod .bool (B 32)) :: Γ) (.opt (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))) :=
    .findB Lq (ssHonest (.fst .v0)) (.and (sOpPure (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v1))))
      (boolEq (.eqN (.modK 2 (.fst (.fst (.snd .v0)))) (.nat 0)) (.not (.fst (.snd .v1)))))
  have hqf : qFree tbl findE = true := by
    dsimp only [findE, ssHonest, sOpPure, sessPureOp, boolEq, eLet, Expr.v0, Expr.v1, qFree]; rw [hPure]; rfl
  have hfindEq := suppE_eq_eval_of_qFree tbl findE (.cons (vs, (vq, vw)) ρ) hqf hfind
  exact hHon vs hvs wc (List.mem_of_mem_take (List.mem_of_find?_eq_some hfindEq.symm))

omit [SampleableType Pt] in
private theorem suppE_fwdMkCE_epoch_lt60 (tbl : OpQTbl AOps T') {Γ : List (Ty ASig)}
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))) (tE : Expr AOps Γ .nat)
    (T?E : Expr AOps Γ (.opt (PtT (ℓ := ℓ) (Pt := Pt)))) (lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {c' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hv : SuppE tbl (fwdMkCE C K Dh encPt encT decT lam honestCE tE T?E lctE) ρ c')
    (hhon : ∀ vhon?, SuppE tbl honestCE ρ vhon? → ∀ hc, vhon? = some hc → hc.1.1 < 2 ^ 60)
    (ht : ∀ vt, SuppE tbl tE ρ vt → vt < 2 ^ 60) : c'.1.1 < 2 ^ 60 := by
  obtain ⟨_, ⟨vhon?, _, hvhon, ⟨vt, _, hvt, _, rfl⟩, rfl⟩, _, ⟨_, hp0, rfl⟩, hcase⟩ := hv
  cases hp0; cases vhon? with
  | none => obtain ⟨_, _, ⟨_, _, ⟨_, ⟨_, hp1, rfl⟩, rfl⟩, _, rfl⟩, _, rfl⟩ := hcase; cases hp1; exact ht vt hvt
  | some hc =>
      obtain ⟨vb, _, hbr⟩ := hcase; cases vb
      · obtain ⟨_, _, ⟨_, _, ⟨_, ⟨_, hp1, rfl⟩, rfl⟩, _, rfl⟩, _, rfl⟩ := hbr; cases hp1; exact ht vt hvt
      · dsimp only [SuppE, Expr.v0, Env.get_cons_zero] at hbr; rw [hbr]; exact hhon (some hc) hvhon hc rfl

private theorem suppCA_fwdProbeC_eq (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) → ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    {Γ : List (Ty ASig)} (Lq : ℕ) (qBE : Expr AOps Γ .bool) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr AOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))) {ρ : Env Γ} {exOut : List (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hv : SuppCA tbl Qa (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE) ρ exOut) :
    ∃ vex, SuppE tbl exE ρ vex ∧ exOut = vex := by
  obtain ⟨_, ⟨_, _, _, ⟨_, vex, _, hvex, rfl⟩, rfl⟩, vfind?, _, hopt⟩ := hv
  cases vfind? with
  | none => obtain ⟨_, ⟨_, hp, rfl⟩, rfl⟩ := hopt; cases hp; exact ⟨vex, hvex, rfl⟩
  | some _ => obtain ⟨_, _, ⟨_, ⟨_, hp, rfl⟩, rfl⟩⟩ := hopt; cases hp; exact ⟨vex, hvex, rfl⟩

private theorem suppCA_fwdOnAcceptC_f8ChalNat (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) → ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    {Γ : List (Ty ASig)} (qep Lq : ℕ) (sE : Expr AOps Γ (simBaseT ℓ Pt)) (ci?E : Expr AOps Γ (.opt .nat))
    (pkE : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (tE iE : Expr AOps Γ .nat) (mE : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) {ρ : Env Γ}
    {out : (Ty.prod (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (PlainT (ℓ := ℓ) (Pt := Pt)))) (simBaseT ℓ Pt)).denote}
    (hv : SuppCA tbl Qa (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E) ρ out)
    (hBase : ∀ s, SuppE tbl sE ρ s → F8ChalNatBase qep s) (ht60 : ∀ vt, SuppE tbl tE ρ vt → vt < 2 ^ 60)
    (hPure : ∀ o : AtomicPureOp, tbl (.inl (.inl (.inl (.inl o)))) = none) : F8ChalNatBase qep out.2 := by
  obtain ⟨_, ⟨vs, _, hvs, ⟨vci?, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨vt, _, hvt, ⟨_, _, _, ⟨_, _, _, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, vcs, hcs, hfin⟩ := hv
  have hBaseS := hBase vs hvs; have hvt60 := ht60 vt hvt
  have hOldCs : ∀ cs : List (ghostChainT ℓ Pt).denote, (cs = vs.2.2.2.2.2.1.1 ∨ cs = vs.2.2.2.2.2.1.2) → ∀ g ∈ cs, g.2.1 < 2 ^ 60 := by
    rintro cs (rfl | rfl) <;> [exact hBaseS.2.2.1; exact hBaseS.2.2.2.1]
  have hcs60 : ∀ g ∈ vcs, g.2.1 < 2 ^ 60 := by
    obtain ⟨_, ⟨_, ⟨_, hpCi, rfl⟩, rfl⟩, hciBr⟩ := hcs; cases hpCi
    cases vci? with
    | none =>
        obtain ⟨g', hg', hpush⟩ := hciBr
        obtain ⟨_, ⟨_, _, _, ⟨_, _, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hpT, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _, rfl⟩, rfl⟩, hg'Ep⟩ :=
          ghostAcceptC_suppCA_epoch tbl Qa _ _ hg'
        cases hpT; have hg'60 : g'.2.1 < 2 ^ 60 := hg'Ep ▸ hvt60
        obtain ⟨cs, _, hcsGet, hgPush, hmemPush⟩ := suppE_pushChainE tbl _ _ hpush; cases hgPush
        obtain ⟨_, hvch, hchSide⟩ := suppE_pGet tbl hcsGet
        obtain ⟨_, ⟨_, hpS, rfl⟩, hvchEq⟩ := suppE_ssChains tbl hvch; cases hpS; rw [hvchEq] at hchSide
        exact fun z hz => (hmemPush z hz).elim (hOldCs cs hchSide z) (fun h => h ▸ hg'60)
    | some _ =>
        obtain ⟨_, ⟨cs, _, hcsGet, ⟨_, _, _, _, rfl⟩, rfl⟩, g', hg', hset⟩ := hciBr
        obtain ⟨_, hvch, hchSide⟩ := suppE_pGet tbl hcsGet
        obtain ⟨_, ⟨_, hpS, rfl⟩, hvchEq⟩ := suppE_ssChains tbl hvch; cases hpS; rw [hvchEq] at hchSide
        obtain ⟨vg, hvg, hg'Ep⟩ := ghostAcceptC_suppCA_epoch tbl Qa _ _ hg'
        have hg'60 : g'.2.1 < 2 ^ 60 := by
          rw [hg'Ep]
          rcases suppE_listGetDConstE tbl 5 (.fst .v0) (.fst (.snd .v0)) (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))) hvg
            with ⟨_, ⟨_, hp, rfl⟩, hmem⟩ | ⟨_, _, _, ⟨_, _, hep0, _, rfl⟩, rfl⟩
          · cases hp; exact hOldCs cs hchSide vg hmem
          · rw [suppE_eq_eval_of_qFree tbl (.nat 0) _ rfl hep0]; exact Nat.two_pow_pos 60
        exact fun z hz => (suppE_listSetAtConstE tbl 5 (.fst .v1) (.fst (.snd .v1)) .v0 rfl rfl rfl hset z hz).elim
          (hOldCs cs hchSide z) (fun h => h ▸ hg'60)
  obtain ⟨_, ⟨vs', _, ⟨_, hpS', rfl⟩, ⟨vcs', _, hvcs', ⟨vq', _, _, ⟨vw', _, _, ⟨visDel', _, _, ⟨vt', _, _, ⟨vi', _, _, ⟨vm', vpq', _, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, vdel, _, hdel⟩ := hfin
  cases hpS'; cases hvcs'
  cases vdel
  · obtain ⟨vlt, hvlt, hlt⟩ := hdel
    have hvltEq := suppE_eq_eval_of_qFree tbl _ _ rfl hvlt
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, Env.get_cons_succ] at hvltEq
    cases vlt
    · have htLe : vt' ≤ qep + 1 := Nat.not_lt.mp (of_decide_eq_false hvltEq.symm)
      obtain ⟨vtriv, _, htriv⟩ := hlt; cases vtriv
      · obtain ⟨_, _, _, hbOut, rfl⟩ := htriv
        exact suppE_ssSetMirWin_f8ChalNat tbl hbOut fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact hBaseS
      · obtain ⟨_, _, _, hbOut, rfl⟩ := htriv
        refine suppE_ssAcceptUpdate_f8ChalNat tbl Lq qep hbOut
          (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact hBaseS) (fun _ hvp => ?_)
          (fun _ h => by obtain ⟨_, ⟨_, hp, rfl⟩, rfl⟩ := h; cases hp; exact hcs60)
        obtain ⟨_, _, _, ⟨_, _, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _, rfl⟩, rfl⟩ := hvp
        cases hp; exact htLe
    · obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hlt; cases hp; exact hBaseS
  · obtain ⟨vtr, hvtr, hopt⟩ := hdel
    have hvtrEq := suppE_eq_eval_of_qFree tbl _ _
      (by dsimp only [mInTransitE, eLet, sOpPure, sessPureOp, ssMir, mTrans, boolEq, posSender, srecPos, srecCt, Expr.v0, Expr.v1, qFree]
          rw [hPure]; rfl) hvtr
    cases vtr with
    | none => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hopt; cases hp; exact hBaseS
    | some r0 =>
        have hr0Mem : r0 ∈ vs.1.2.2.2.2.2.1 := by
          dsimp only [mInTransitE, eLet, ssMir, mTrans, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hvtrEq
          exact List.mem_of_mem_take (List.mem_of_find?_eq_some hvtrEq.symm)
        obtain ⟨_, _, _, hbOut, rfl⟩ := hopt
        exact suppE_ssAcceptUpdate_f8ChalNat tbl Lq qep hbOut
          (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact hBaseS)
          (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact Nat.le_trans (hBaseS.2.1 r0 hr0Mem) (Nat.le_succ qep))
          (fun _ h => by obtain ⟨_, ⟨_, hp, rfl⟩, rfl⟩ := h; cases hp; exact hcs60)

private theorem suppCA_fwdEvalCKSC_epoch_le (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) → ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (idA idB : IdentityKey) (Lq T Kc B_cap : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppCA tbl Qa (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E) ρ (some (some r))) :
    ∃ vc' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl c'E ρ vc' ∧ r.1 ≤ vc'.1.1 := by
  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, vc', _, hvc', rfl⟩, rfl⟩, rfl⟩, rfl⟩, vpred?, hpred, hcase⟩ := hv
  cases vpred? with
  | none =>
      obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hle⟩ :=
        suppCA_knownSeedDecryptAtomicFastC_epoch_le tbl (fig8SmIfaceDF ℓ Pt) Qa idA idB Lq Kc B_cap _ _ _ _ _ hcase
      cases hp0; exact ⟨vc', hvc', hle⟩
  | some _ =>
      obtain ⟨_, hv0, hsomeOuter⟩ := hcase; cases hv0; injection hsomeOuter with hinnerEq; subst hinnerEq
      obtain ⟨_, ⟨vk?, _, hkept, hsent, rfl⟩, _, ⟨_, hpOpt, rfl⟩, hor⟩ := hpred; cases hpOpt
      cases vk? with
      | none =>
          obtain ⟨_, hp1, hEq⟩ := hor; cases hp1; dsimp only [Env.get_cons_zero] at hEq; rw [← hEq] at hsent
          obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hle⟩ := suppE_sentEvalAtomicE_epoch_le tbl idA idB Lq B_cap _ _ _ hsent
          cases hp0; exact ⟨vc', hvc', hle⟩
      | some _ =>
          obtain ⟨_, hvk0, hsomeKept⟩ := hor; cases hvk0; injection hsomeKept with hvkEq; subst hvkEq
          obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hle⟩ := suppE_keptEvalAtomicE_epoch_le tbl idA idB T B_cap _ _ hkept
          cases hp0; exact ⟨vc', hvc', hle⟩

private theorem suppCA_fwdAnswerC_nat (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) → ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (hQaDl : ∀ x t i pm, Qa .dl x (some (.inr (t, (i, pm)))) → t < 2 ^ 60)
    (hQaIj : ∀ x t i pm, Qa .ij x (some (.inr (t, (i, pm)))) → t < 2 ^ 60)
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) (qep Lq T : ℕ)
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ} {out : (dfRecvOutT ℓ Pt).denote}
    (hv : SuppCA tbl Qa (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E) ρ out)
    (hst : ∀ vst, SuppE tbl stE ρ vst → F8ChalNatBase qep vst.1.1 ∧ ∀ c ∈ vst.2, CtNatLt60 c)
    (hPure : ∀ o : AtomicPureOp, tbl (.inl (.inl (.inl (.inl o)))) = none) :
    F8ChalNatBase qep out.2.1.1 ∧ (∀ c ∈ out.2.2, CtNatLt60 c) := by
  obtain ⟨_, ⟨vst, _, hvst, _, rfl⟩, vans?, hq, _, hvopt, hcaseOpt⟩ := hv
  obtain ⟨hBase, hEx⟩ := hst vst hvst; cases hvopt
  cases vans? with
  | none => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hcaseOpt; cases hp; exact ⟨hBase, hEx⟩
  | some vrr =>
      obtain ⟨_, hvsum, hcaseSum⟩ := hcaseOpt; cases hvsum
      cases vrr with
      | inl _ => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hcaseSum; cases hp; exact ⟨hBase, hEx⟩
      | inr acc =>
          have hAcc60 : acc.1 < 2 ^ 60 := by
            rcases acc with ⟨t, i, pm⟩; obtain ⟨vb, _, hbr⟩ := hq
            cases vb <;> · obtain ⟨x, _, hQa⟩ := hbr; first | exact hQaIj x t i pm hQa | exact hQaDl x t i pm hQa
          obtain ⟨accOut, hacc, hret⟩ := hcaseSum
          have hBaseAcc := suppCA_fwdOnAcceptC_f8ChalNat tbl Qa qep Lq _ _ _ _ _ _ _ _ _ _ hacc
            (fun _ h => by obtain ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, rfl⟩ := h; cases hp; exact hBase)
            (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact hAcc60) hPure
          obtain ⟨_, _, _, ⟨_, _, hsCOut, ⟨_, ⟨_, hpEx, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hret; cases hpEx
          obtain ⟨_, ⟨_, hpB, rfl⟩, hb'Eq⟩ := suppE_fwdScAcceptUpdateE_base tbl idA idB T hsCOut
          cases hpB; exact ⟨hb'Eq ▸ hBaseAcc, hEx⟩

private theorem suppCA_fwdHookC_nat (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) → ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (hQaDl : ∀ x t i pm, Qa .dl x (some (.inr (t, (i, pm)))) → t < 2 ^ 60)
    (hQaIj : ∀ x t i pm, Qa .ij x (some (.inr (t, (i, pm)))) → t < 2 ^ 60)
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) (qep q : ℕ)
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ} {out : (dfRecvOutT ℓ Pt).denote}
    (hv : SuppCA tbl Qa (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E) ρ out)
    (hst : ∀ vst, SuppE tbl stE ρ vst → F8ChalNatBase qep vst.1.1 ∧ ∀ c ∈ vst.2, CtNatLt60 c)
    (hc' : ∀ vhc vc', SuppE tbl honestCE ρ (some vhc) → SuppE tbl c'E ρ vc' → vc'.1.1 < 2 ^ 60)
    (hPure : ∀ o : AtomicPureOp, tbl (.inl (.inl (.inl (.inl o)))) = none) :
    F8ChalNatBase qep out.2.1.1 ∧ (∀ c ∈ out.2.2, CtNatLt60 c) := by
  obtain ⟨_, ⟨vst, _, hvst, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨vhc?, vc', hvhc?, hvc', rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hpHc, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcaseHc⟩ := hv
  cases hpHc; obtain ⟨hBase, hEx⟩ := hst vst hvst
  cases vhc? with
  | none =>
      exact suppCA_fwdAnswerC_nat tbl Qa hQaDl hQaIj idA idB qep q (50000 * q) _ _ _ _ _ _ _ _ hcaseHc
        (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact ⟨hBase, hEx⟩) hPure
  | some vhc =>
      have hvc'60 := hc' vhc vc' hvhc? hvc'
      obtain ⟨vb, _, hbr⟩ := hcaseHc; cases vb
      · exact suppCA_fwdAnswerC_nat tbl Qa hQaDl hQaIj idA idB qep q (50000 * q) _ _ _ _ _ _ _ _ hbr
          (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact ⟨hBase, hEx⟩) hPure
      · obtain ⟨vcks?, hcks, _, hvcksOpt, hcaseCks⟩ := hbr; cases hvcksOpt
        cases vcks? with
        | none =>
            obtain ⟨_, hprobe, hret⟩ := hcaseCks
            obtain ⟨_, ⟨_, ⟨_, hpEx0, rfl⟩, rfl⟩, rfl⟩ := suppCA_fwdProbeC_eq tbl Qa q _ _ _ hprobe; cases hpEx0
            obtain ⟨_, _, _, ⟨_, _, ⟨_, ⟨_, hpSC, rfl⟩, rfl⟩, hexOut', rfl⟩, rfl⟩ := hret
            cases hpSC; cases hexOut'; exact ⟨hBase, hEx⟩
        | some r? =>
            obtain ⟨_, ⟨_, _, ⟨_, hpSt, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, vr?, _, hvr?, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hpR, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcaseR⟩ := hcaseCks
            cases hpSt; cases hpR; cases hvr?
            cases r? with
            | none => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hcaseR; cases hp; exact ⟨hBase, hEx⟩
            | some r_kdec =>
                have hrLt : r_kdec.1 < 2 ^ 60 := by
                  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hpC', rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hle⟩ :=
                    suppCA_fwdEvalCKSC_epoch_le tbl Qa idA idB q (50000 * q) (25001 * q + 25000) (2 ^ 32) _ _ _ _ _ hcks
                  cases hpC'; exact Nat.lt_of_le_of_lt hle hvc'60
                obtain ⟨vdl?, _, _, hvdlOpt, hcaseDl⟩ := hcaseR; cases hvdlOpt
                cases vdl? with
                | none => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hcaseDl; cases hp; exact ⟨hBase, hEx⟩
                | some vrr =>
                    obtain ⟨_, hvsum, hcaseSum⟩ := hcaseDl; cases hvsum
                    cases vrr with
                    | inl _ => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hcaseSum; cases hp; exact ⟨hBase, hEx⟩
                    | inr _ =>
                        obtain ⟨accOut, hacc, hret⟩ := hcaseSum
                        have hBaseAcc := suppCA_fwdOnAcceptC_f8ChalNat tbl Qa qep q _ _ _ _ _ _ _ _ _ _ hacc
                          (fun _ h => by obtain ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, rfl⟩ := h; cases hp; exact hBase)
                          (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact hrLt) hPure
                        obtain ⟨_, _, _, ⟨_, _, hsCOut, ⟨_, ⟨_, hpEx, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hret; cases hpEx
                        obtain ⟨_, ⟨_, hpB, rfl⟩, hb'Eq⟩ := suppE_fwdScAcceptUpdateE_base tbl idA idB (50000 * q) hsCOut
                        cases hpB; exact ⟨hb'Eq ▸ hBaseAcc, hEx⟩

/-- **Main `#52 (b2)` receive-hook preservation (`dfRecvHookC`).** -/
theorem dfChalNat_recvHook (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) →
      ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (hQaDl : ∀ x t i pm, Qa .dl x (some (.inr (t, (i, pm)))) → t < 2 ^ 60)
    (hQaIj : ∀ x t i pm, Qa .ij x (some (.inr (t, (i, pm)))) → t < 2 ^ 60)
    (idA idB : IdentityKey) (qep q : ℕ)
    (inp : (dfRecvInT ℓ Pt).denote) (vr : (dfRecvOutT ℓ Pt).denote)
    (hBase : F8ChalNatBase qep inp.1.1.1)
    (hEx : ∀ c ∈ inp.1.2, CtNatLt60 c)
    (hv : SuppCA tbl Qa (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q) (.cons inp .nil) vr)
    (hPure : ∀ o : AtomicPureOp, tbl (.inl (.inl (.inl (.inl o)))) = none := by intro; rfl) :
    F8ChalNatBase qep vr.2.1.1 ∧ (∀ c ∈ vr.2.2, CtNatLt60 c) := by
  obtain ⟨vref, _, href⟩ := hv; cases vref
  · obtain ⟨vp?, _, _, hvp0, hparse⟩ := href; cases hvp0
    cases vp? with
    | none => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hparse; cases hp; exact ⟨hBase, hEx⟩
    | some _ =>
        obtain ⟨vci?, _, hci⟩ := hparse
        cases vci? with
        | none =>
            obtain ⟨y, hy, hwk⟩ := hci
            have hcall := suppCA_renComp tbl Qa singletonWk _ (ρ₁ := .cons y .nil) (fun _ v => by cases v with | zero => rfl | succ v' => nomatch v') hwk
            obtain ⟨_, _, ⟨_, hpSt, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, yhc?, _, hyhc?, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
            cases hpSt
            have hHon : ∀ hc, yhc? = some hc → hc.1.1 < 2 ^ 60 := by
              rintro hc rfl
              exact (suppE_fwdHonestCE_lt60 tbl q _ _ _ hyhc? (fun _ h => by obtain ⟨_, ⟨_, ⟨_, hpB, rfl⟩, rfl⟩, rfl⟩ := h; cases hpB; exact hBase.2.2.2.2) hPure).1
            obtain ⟨vb1, _, hbr1⟩ := hcall; cases vb1
            · obtain ⟨vb2, _, hbr2⟩ := hbr1; cases vb2
              · obtain ⟨vb3, _, hbr3⟩ := hbr2; cases vb3
                · obtain ⟨vT?, _, hcaseT⟩ := hbr3
                  have hAmb : ∀ {Γ' : List (Ty ASig)} {ρ' : Env Γ'} {sCOut : (simFullT ℓ Pt).denote} {sCE qBE},
                      SuppE tbl (fwdScAmbE C K Dh encPt encT decT lam sCE qBE) ρ' sCOut →
                      (∀ s0, SuppE tbl sCE ρ' s0 → s0 = inp.1.1) → F8ChalNatBase qep sCOut.1 :=
                    fun h hs => suppE_fwdScAmbE_f8ChalNat tbl h fun _ h0 => hs _ h0 ▸ hBase
                  cases vT? with
                  | none =>
                      obtain ⟨_, _, _, ⟨_, _, hsCOut, ⟨_, ⟨_, hpEx, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcaseT; cases hpEx
                      exact ⟨hAmb hsCOut fun _ h => by obtain ⟨_, ⟨_, hpSC, rfl⟩, rfl⟩ := h; cases hpSC; rfl, hEx⟩
                  | some T0 =>
                      obtain ⟨vev, hvev, hbrEv⟩ := hcaseT; cases vev
                      · refine suppCA_fwdHookC_nat tbl Qa hQaDl hQaIj idA idB qep q _ _ _ _ _ _ _ _ _ hbrEv
                          (fun _ h => by
                            obtain ⟨_, _, hsCOut, ⟨_, ⟨_, hpEx, rfl⟩, rfl⟩, rfl⟩ := h
                            cases hpEx; exact ⟨hAmb hsCOut fun _ h => by obtain ⟨_, ⟨_, hpSC, rfl⟩, rfl⟩ := h; cases hpSC; rfl, hEx⟩)
                          (fun vhc vc' hvhc hvc' => ?_) hPure
                        obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hpHc0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEqHc⟩ := hvhc; cases hpHc0
                        have hvhc60 : vhc.1.1 < 2 ^ 60 := hHon vhc hEqHc.symm
                        have hvevEq := suppE_eq_eval_of_qFree tbl _ _ rfl hvev
                        exact suppE_fwdMkCE_epoch_lt60 tbl _ _ _ _ hvc'
                          (fun _ h hc hhc => by obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hpH, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; cases hpH; exact hHon hc hhc)
                          (fun _ hvt => by
                            rw [suppE_eq_eval_of_qFree tbl _ _ rfl hvt]
                            subst hEqHc
                            dsimp only [fwdEvictedE, eLet, pGet, mEpoch, ssMir, scBase,
                              Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hvevEq ⊢
                            have notDec : ∀ {p : Prop} [Decidable p], false = !decide p → p := fun {p} _ h => by
                              cases hp : decide p <;> [rw [hp] at h; exact of_decide_eq_true hp]; cases h
                            exact (notDec hvevEq) ▸ hvhc60)
                      · obtain ⟨_, ⟨vst, _, ⟨_, _, hsCOut, ⟨_, ⟨_, hpEx, rfl⟩, rfl⟩, rfl⟩, _, rfl⟩, vb, _, hbr⟩ := hbrEv
                        cases hpEx
                        have hBaseAmb := hAmb hsCOut fun _ h => by obtain ⟨_, ⟨_, hpSC, rfl⟩, rfl⟩ := h; cases hpSC; rfl
                        cases vb
                        · exact suppCA_fwdAnswerC_nat tbl Qa hQaDl hQaIj idA idB qep q (50000 * q) _ _ _ _ _ _ _ _ hbr
                            (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact ⟨hBaseAmb, hEx⟩) hPure
                        · obtain ⟨_, hprobe, hret⟩ := hbr
                          obtain ⟨_, ⟨_, ⟨_, hpEx0, rfl⟩, rfl⟩, rfl⟩ := suppCA_fwdProbeC_eq tbl Qa q _ _ _ hprobe; cases hpEx0
                          obtain ⟨_, _, _, ⟨_, _, ⟨_, ⟨_, hpSC, rfl⟩, rfl⟩, hexOut', rfl⟩, rfl⟩ := hret
                          cases hpSC; cases hexOut'; exact ⟨hBaseAmb, hEx⟩
                · obtain ⟨_, _, _, ⟨_, _, hsCOut, ⟨_, ⟨_, hpEx, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hbr3; cases hpEx
                  exact ⟨suppE_fwdScAmbE_f8ChalNat tbl hsCOut fun _ h => by obtain ⟨_, ⟨_, hpSC, rfl⟩, rfl⟩ := h; cases hpSC; exact hBase, hEx⟩
              · obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hbr2; cases hp; exact ⟨hBase, hEx⟩
            · obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hbr1; cases hp; exact ⟨hBase, hEx⟩
        | some _ =>
            obtain ⟨y, hy, hwk⟩ := hci
            have hcall := suppCA_renComp tbl Qa singletonWk _ (ρ₁ := .cons y .nil) (fun _ v => by cases v with | zero => rfl | succ v' => nomatch v') hwk
            obtain ⟨_, _, ⟨_, hpSt, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨yhc?, _, hyhc?, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
            cases hpSt
            have hHon : ∀ hc, yhc? = some hc → hc.1.1 < 2 ^ 60 := by
              rintro hc rfl
              exact (suppE_fwdHonestCE_lt60 tbl q _ _ _ hyhc? (fun _ h => by obtain ⟨_, ⟨_, ⟨_, hpB, rfl⟩, rfl⟩, rfl⟩ := h; cases hpB; exact hBase.2.2.2.2) hPure).1
            obtain ⟨vrej, _, hbr⟩ := hcall; cases vrej
            · exact suppCA_fwdHookC_nat tbl Qa hQaDl hQaIj idA idB qep q _ _ _ _ _ _ _ _ _ hbr
                (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact ⟨hBase, hEx⟩)
                (fun _ _ _ hvc' => suppE_fwdMkCE_epoch_lt60 tbl _ _ _ _ hvc'
                  (fun _ h hc hhc => by obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hpH, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; cases hpH; exact hHon hc hhc)
                  (fun _ h => by obtain ⟨_, ⟨_, hg, rfl⟩, rfl⟩ := h; exact suppE_getChainDE_epoch_lt60 tbl (qep := qep) _ _ _ (fun _ h' => by obtain ⟨_, ⟨_, ⟨_, hpB, rfl⟩, rfl⟩, rfl⟩ := h'; cases hpB; exact hBase) hg))
                hPure
            · obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hbr; cases hp; exact ⟨hBase, hEx⟩
  · obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := href; cases hp; exact ⟨hBase, hEx⟩

/-- **Full `#52` `dfStepHaltedC` `DFChalNatInv` preservation (`SuppCA` level).** -/
theorem dfChalNatInv_step (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) →
      ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (hQaTr : ∀ x c, Qa .tr x (some c) → CtNatLt60 c)
    (hQaCh : ∀ x c, Qa .ch x (some c) → CtNatLt60 c)
    (hQaDl : ∀ x t i pm, Qa .dl x (some (.inr (t, (i, pm)))) → t < 2 ^ 60)
    (hQaIj : ∀ x t i pm, Qa .ij x (some (.inr (t, (i, pm)))) → t < 2 ^ 60)
    (idA idB : IdentityKey) (qep q : ℕ)
    (s : (dfHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hInv : DFChalNatInv qep s)
    (hPure : ∀ o : AtomicPureOp, tbl (.inl (.inl (.inl (.inl o)))) = none := by intro; rfl) :
    ∀ v, SuppCA tbl Qa (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q)
        (.cons s (.cons qv .nil)) v → DFChalNatInv qep v.2 :=
  dfChalNatInv_step_of_recv tbl Qa hQaTr hQaCh idA idB qep q s qv hInv
    (fun inp vr hinp hv =>
      dfChalNat_recvHook tbl Qa hQaDl hQaIj idA idB qep q inp vr
        (hinp ▸ hInv.1) (hinp ▸ hInv.2) hv hPure)

end RecvHookProof

end Computational.Proofs.WordRAM.Session.DFChalNatInvRecv
