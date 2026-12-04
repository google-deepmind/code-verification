/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT, dfSendCorrStateT, dfSendStepHaltedC, dfCorrStepC, dfStepHaltedC, dfRecvHookC, simDeliverForgeInitHaltedC, and simDeliverForgeSendCorrSpec appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA -- proof-setup: allow-public-import SuppCA, SuppC, SuppE, and OpQTbl appear in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef -- proof-setup: allow-public-import CtNatLt60, F8ChalNatBase, and DFChalNatInv appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename

/-!
# `DFChalNatInv` preservation for the `#52` (`simDeliverForge`) send and corrupt arms (#22, #52)

Untrusted, proofs only. Discharges `#52 (b1)`:
* **Corrupt arm (`dfCorrStepC` / `simDeliverForgeSendCorrSpec.corrC`)**: every `SuppC` output
  (for **any** operator table `tbl`) preserves `F8ChalNatBase qep` on `st.1.1` and leaves the
  sent-ciphertext list `st.2` unchanged (hence preserves `∀ c ∈ st.2, CtNatLt60 c`).
* **Send arm (`dfSendStepHaltedC`)**: every `SuppCA tbl Qa` output (for **any** operator table `tbl`
  and any query-answer guard `Qa` implying `CtNatLt60` on `.tr` and `.ch` answers `some c`)
  preserves `DFChalNatInv qep` across all early exits and the post-send state update (including
  both `(w, c) :: ssHonest` in `F8ChalNatBase` and `c :: ex` in `s.1.2`).
* **Init (`simDeliverForgeInitHaltedC`)**: every `SuppC` output satisfies `DFChalNatInv qep`.
* **Step combinator (`dfChalNatInv_step_of_recv`)**: reduces `SuppCA tbl Qa (dfStepHaltedC …)` to
  the receive hook `dfRecvHookC` alone.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (pGet pSet sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (B BV512 Comp Env Expr GhostStT Ops PK PlainT Ty U32 atomicSessionOps atomicSig
  fig8CtT fig8SmIfaceDF fig8StT smQT smRT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simMirT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet eval_eLet mAfterCorrFastE mB
  mChall mComp mCorrs mEpMgmtE mEpoch mIdx mLeakE mLeaks mMaxAcc mMk mSafeChE mTL mTrans
  mWin revealSpkChainsE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (dfSendCorrStateT simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
  (dfCorrStepC dfPostCorrStateE dfPostSendStateE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
  (dfHaltedT dfSendArgTH dfSendStepHaltedC dfStepHaltedC simDeliverForgeInitHaltedC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC SuppE suppE_eq_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA suppC_of_suppCA)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename (suppCA_renameM)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef
  (CtNatLt60 DFChalNatInv F8ChalNatBase honestCtNatLt60_cons)

namespace Computational.Proofs.WordRAM.Session.DFChalNatInvSendCorr

section Arms

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ι' : Type} {T' : OracleSpec ι'}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-! ## §1. Corrupt arm (`dfCorrStepC` / `simDeliverForgeSendCorrSpec.corrC`) -/

omit [SampleableType Pt] in
/-- `revealSpkChainsE` only updates the optional public-key slot of each chain, keeping `.2.1`
(`epoch`) `< 2 ^ 60`. -/
private theorem suppE_revealSpkChainsE_nat (tbl : OpQTbl AOps T') {Γ : List (Ty ASig)}
    {csE : Expr AOps Γ (.list (ghostChainT ℓ Pt))}
    {pkE : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))} {ρ : Env Γ}
    {c1 : (Ty.list (ghostChainT ℓ Pt)).denote}
    (h1 : SuppE tbl (revealSpkChainsE csE pkE) ρ c1)
    (hqf : qFree tbl csE = true)
    (hA : ∀ g ∈ csE.eval ρ, g.2.1 < 2 ^ 60) :
    ∀ g ∈ c1, g.2.1 < 2 ^ 60 := by
  obtain ⟨_, ⟨vcs, _, hcs, _, rfl⟩, hmap⟩ := h1
  have hcs' := suppE_eq_eval_of_qFree tbl _ _ hqf hcs
  subst hcs'
  have hmap' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hmap
  subst hmap'
  intro g hg
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  have hx' := hA x (List.mem_of_mem_take hx)
  rcases x with ⟨k, rest⟩
  cases k <;> exact hx'

omit [SampleableType Pt] in
/-- `mAfterCorrFastE` copies `mEpoch` (`.2.2.1`) and `mTrans` (`.2.2.2.2.2.1`) from its input
mirror without evaluating the `compTblOfListE` fold. -/
private theorem suppE_mAfterCorrFastE_nat (tbl : OpQTbl AOps T') {Γ : List (Ty ASig)}
    {Lq : ℕ} {sE : Expr AOps Γ (simMirT ℓ Pt)} {pE : Expr AOps Γ .bool}
    {ρ : Env Γ} {vm : (simMirT ℓ Pt).denote}
    (hv : SuppE tbl (mAfterCorrFastE Lq sE pE) ρ vm)
    (hqf : qFree tbl sE = true) :
    vm.2.2.1 = (sE.eval ρ).2.2.1 ∧ vm.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.1 := by
  obtain ⟨_, ⟨m₀, _, hm₀, _, rfl⟩, _, _, hmk⟩ := hv
  have hm₀' := suppE_eq_eval_of_qFree tbl _ _ hqf hm₀
  subst hm₀'
  obtain ⟨_, _, _, ⟨_, _, _, ⟨vep, _, hep, ⟨_, _, _, ⟨_, _, _, ⟨vtr, _, htr, _, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmk
  exact ⟨suppE_eq_eval_of_qFree tbl _ _ (by rfl) hep,
    suppE_eq_eval_of_qFree tbl _ _ (by rfl) htr⟩

omit [SampleableType Pt] in
/-- `dfPostCorrStateE` preserves `F8ChalNatBase qep` on `.1.1` and copies `ex` on `.2`. -/
private theorem suppE_dfPostCorrStateE_nat (tbl : OpQTbl AOps T')
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) (qep q : ℕ)
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt))
    (qE : Expr AOps Γ .bool)
    (fig8stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ}
    {out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (dfSendCorrStateT ℓ Pt)).denote}
    (hv : SuppE tbl (dfPostCorrStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q stE qE fig8stE) ρ out) :
    ∃ st₀ : (dfSendCorrStateT ℓ Pt).denote, SuppE tbl stE ρ st₀ ∧
      (F8ChalNatBase qep st₀.1.1 → (∀ c ∈ st₀.2, CtNatLt60 c) →
        F8ChalNatBase qep out.2.1.1 ∧ (∀ c ∈ out.2.2, CtNatLt60 c)) := by
  obtain ⟨_, ⟨vst, _, hst, ⟨vq, vfig, _, _, rfl⟩, rfl⟩, vch, hch, _, _, hpair⟩ := hv
  refine ⟨vst, hst, fun hBase hEx => ?_⟩
  obtain ⟨⟨hEA, hEB⟩, hTr, hCA, hCB, hHon⟩ := hBase
  have ⟨hchA, hchB⟩ : (∀ g ∈ vch.1, g.2.1 < 2 ^ 60) ∧ (∀ g ∈ vch.2, g.2.1 < 2 ^ 60) := by
    obtain ⟨vc, _, hite⟩ := hch
    cases vc
    · have h := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hite
      subst h
      exact ⟨hCA, hCB⟩
    · obtain ⟨ve, _, hcs⟩ := hite
      cases ve with
      | inl _ =>
          have h := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hcs
          subst h
          exact ⟨hCA, hCB⟩
      | inr _ =>
          obtain ⟨c1, c2, h1, h2, rfl⟩ := hcs
          have h2' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) h2
          subst h2'
          exact ⟨suppE_revealSpkChainsE_nat tbl h1 (by rfl) hCA, hCB⟩
  obtain ⟨_, _, _, ⟨vsC', vex', hsC', hex', rfl⟩, rfl⟩ := hpair
  have hex_eq := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hex'
  subst hex_eq
  obtain ⟨vb, _, hb, _, rfl⟩ := hsC'
  obtain ⟨vm, _, hm, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨vhon, _, hhon, ⟨vc, _, hc, _, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
  obtain ⟨hmEp, hmTr⟩ := suppE_mAfterCorrFastE_nat tbl hm (by rfl)
  have hhon' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hhon
  have hc' : vc = vch := hc
  subst hhon' hc'
  refine ⟨⟨?_, ?_, hchA, hchB, hHon⟩, hEx⟩
  · rw [hmEp]
    exact ⟨hEA, hEB⟩
  · rw [hmTr]
    exact hTr

/-- **Corrupt arm (`dfCorrStepC`) structural extraction.** Every `SuppC` output `vc` of
`dfCorrStepC` arises from an input `st₀` in `SuppE tbl stE ρ` and preserves both
`F8ChalNatBase qep` and `CtNatLt60` on `st₀.2`. -/
theorem suppC_dfCorrStepC_nat (tbl : OpQTbl AOps T')
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) (qep q : ℕ)
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt))
    (qE : Expr AOps Γ .bool) {ρ : Env Γ}
    {vc : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (dfSendCorrStateT ℓ Pt)).denote}
    (hv : SuppC tbl (dfCorrStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q stE qE) ρ vc) :
    ∃ st₀ : (dfSendCorrStateT ℓ Pt).denote, SuppE tbl stE ρ st₀ ∧
      (F8ChalNatBase qep st₀.1.1 → (∀ c ∈ st₀.2, CtNatLt60 c) →
        F8ChalNatBase qep vc.2.1.1 ∧ (∀ c ∈ vc.2.2, CtNatLt60 c)) := by
  obtain ⟨_, ⟨st₀, q₀, hst₀, _, rfl⟩, vb, _, hbr⟩ := hv
  cases vb
  · obtain ⟨vst?, _, ve, hve, hopt⟩ := hbr
    cases hve
    cases vst? with
    | none =>
        obtain ⟨_, st', _, ⟨p, hp, rfl⟩, rfl⟩ := hopt
        cases hp
        exact ⟨st₀, hst₀, fun hB hE => ⟨hB, hE⟩⟩
    | some _ =>
        obtain ⟨st', ⟨p, hp, rfl⟩, himp⟩ := suppE_dfPostCorrStateE_nat tbl idA idB qep q _ _ _ hopt
        cases hp
        exact ⟨st₀, hst₀, himp⟩
  · obtain ⟨_, st', _, ⟨p, hp, rfl⟩, rfl⟩ := hbr
    cases hp
    exact ⟨st₀, hst₀, fun hB hE => ⟨hB, hE⟩⟩

/-- **Corrupt arm (`dfCorrStepC`) preserves `F8ChalNatBase` and `st.2` (`SuppC` level).** -/
theorem dfChalNat_corr (tbl : OpQTbl AOps T')
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) (qep q : ℕ)
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt))
    (qE : Expr AOps Γ .bool) (ρ : Env Γ)
    (hst : ∀ st₀, SuppE tbl stE ρ st₀ → F8ChalNatBase qep st₀.1.1 ∧ (∀ c ∈ st₀.2, CtNatLt60 c)) :
    ∀ vc, SuppC tbl (dfCorrStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) idA idB q stE qE) ρ vc →
      F8ChalNatBase qep vc.2.1.1 ∧ (∀ c ∈ vc.2.2, CtNatLt60 c) := by
  intro vc hv
  obtain ⟨st₀, hst₀, himp⟩ := suppC_dfCorrStepC_nat tbl idA idB qep q stE qE hv
  obtain ⟨hB, hE⟩ := hst st₀ hst₀
  exact himp hB hE

/-- **`simDeliverForgeSendCorrSpec.corrC` preserves `F8ChalNatBase` and `st.2` (`SuppCA` level).** -/
theorem dfChalNat_sendCorrSpec_corr (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) →
      ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) (qep q : ℕ)
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt))
    (qE : Expr AOps Γ .bool) (ρ : Env Γ)
    (hst : ∀ st₀, SuppE tbl stE ρ st₀ → F8ChalNatBase qep st₀.1.1 ∧ (∀ c ∈ st₀.2, CtNatLt60 c)) :
    ∀ vc, SuppCA tbl Qa
        ((simDeliverForgeSendCorrSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).corrC
          stE qE) ρ vc →
      F8ChalNatBase qep vc.2.1.1 ∧ (∀ c ∈ vc.2.2, CtNatLt60 c) :=
  fun vc hv =>
    dfChalNat_corr tbl idA idB qep q stE qE ρ hst vc (suppC_of_suppCA tbl Qa _ ρ hv)

theorem dfChalNatInv_corr_arm (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) →
      ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (idA idB : IdentityKey) (qep q : ℕ)
    {b : Ty ASig} (z : Bool) (w : (Ty.sum b .bool).denote)
    (s : (dfHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hInv : DFChalNatInv qep s) :
    let sc := simDeliverForgeSendCorrSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    ∀ v, SuppCA tbl Qa
        (.bind (sc.corrC (.fst (.var (.succ (.succ .zero)))) (.var .zero))
          (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))))
        (.cons z (.cons w (.cons s (.cons qv .nil)))) v → DFChalNatInv qep v.2 := by
  intro sc v ⟨vc, hvc, hret⟩
  have hc := dfChalNat_sendCorrSpec_corr tbl Qa idA idB qep q _ _ _ (by rintro _ ⟨_, rfl, rfl⟩; exact hInv) vc hvc
  obtain ⟨_, _, _, ⟨_, _, ⟨_, rfl, rfl⟩, _, rfl⟩, rfl⟩ := hret; exact hc

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Mirror epoch-management bound on `mEpMgmtE`: when `mEpMgmtE qep mirE pE badE` returns `some s₁`
from a mirror `mir₀` with epochs `≤ qep + 1` and transcript positions `≤ qep`, `s₁` retains
epochs `≤ qep + 1` and transcript positions `≤ qep`, and additionally `pGet s₁.epoch qv ≤ qep`. -/
private theorem eval_mEpMgmtE_bounds {O' : Ops ASig} {Γ : List (Ty ASig)} {qep : ℕ}
    {mirE : Expr O' Γ (simMirT ℓ Pt)} {pE badE : Expr O' Γ .bool} {ρ : Env Γ}
    {mir₀ s₁ : (simMirT ℓ Pt).denote} {qv : Bool}
    (hev : (mEpMgmtE qep mirE pE badE).eval ρ = some s₁)
    (hmir : mirE.eval ρ = mir₀) (hp : pE.eval ρ = qv)
    (hEA : mir₀.2.2.1.1 ≤ qep + 1) (hEB : mir₀.2.2.1.2 ≤ qep + 1)
    (hTr : ∀ r ∈ mir₀.2.2.2.2.2.1, r.1.2.1 ≤ qep) :
    (s₁.2.2.1.1 ≤ qep + 1 ∧ s₁.2.2.1.2 ≤ qep + 1) ∧
      (if qv then s₁.2.2.1.2 else s₁.2.2.1.1) ≤ qep ∧
      (∀ r ∈ s₁.2.2.2.2.2.1, r.1.2.1 ≤ qep) := by
  unfold mEpMgmtE at hev
  rw [eval_eLet] at hev
  have hpair_ev : (Expr.pair mirE (.pair pE badE)).eval ρ = (mir₀, (qv, badE.eval ρ)) := by
    simp [Expr.eval, hmir, hp]
  rw [hpair_ev] at hev
  set b := badE.eval ρ
  set ρ₁ : Env (Ty.prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ) := .cons (mir₀, (qv, b)) ρ
  let s0 : Expr O' (Ty.prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ) (simMirT ℓ Pt) := .fst .v0
  let p0 : Expr O' (Ty.prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ) .bool := .fst (.snd .v0)
  let bad0 : Expr O' (Ty.prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ) .bool := .snd (.snd .v0)
  let epNext : Expr O' (Ty.prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ) .nat :=
    .add (pGet (mEpoch s0) p0) (.nat 1)
  let leakCond := Expr.and bad0 (.not (mSafeChE s0 p0))
  let leakBr := Expr.ite leakCond (mLeakE s0 epNext) s0
  let updMir : Expr O' (simMirT ℓ Pt :: Ty.prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ)
      (.opt (simMirT ℓ Pt)) :=
    .some (mMk (mB .v0) (mWin .v0)
      (pSet (mEpoch .v0) (.fst (.snd .v1)) (.add (pGet (mEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
      (pSet (mIdx .v0) (.fst (.snd .v1)) (.nat 0))
      (mTL .v0) (mTrans .v0) (mChall .v0) (mComp .v0)
      (mMaxAcc .v0) (mLeaks .v0) (mCorrs .v0))
  change (if (sendsInE p0 epNext).eval ρ₁ = true then
      (Expr.ite (.lt (.nat qep) epNext) .none (eLet leakBr updMir)).eval ρ₁
    else
      (Expr.ite (.lt (.nat qep) (pGet (mEpoch s0) p0)) .none (.some s0)).eval ρ₁) = some s₁ at hev
  cases hsb : (sendsInE p0 epNext).eval ρ₁
  · rw [hsb] at hev
    cases qv
    · change (if decide (qep < mir₀.2.2.1.1) = true then none else some mir₀) = some s₁ at hev
      by_cases hlt : qep < mir₀.2.2.1.1
      · rw [decide_eq_true hlt] at hev
        cases hev
      · rw [decide_eq_false hlt] at hev
        injection hev with hs₁
        subst hs₁
        exact ⟨⟨hEA, hEB⟩, Nat.not_lt.mp hlt, hTr⟩
    · change (if decide (qep < mir₀.2.2.1.2) = true then none else some mir₀) = some s₁ at hev
      by_cases hlt : qep < mir₀.2.2.1.2
      · rw [decide_eq_true hlt] at hev
        cases hev
      · rw [decide_eq_false hlt] at hev
        injection hev with hs₁
        subst hs₁
        exact ⟨⟨hEA, hEB⟩, Nat.not_lt.mp hlt, hTr⟩
  · rw [hsb] at hev
    obtain ⟨sL, hsL_def⟩ : ∃ sL, leakBr.eval ρ₁ = sL := ⟨_, rfl⟩
    have hsLEp : sL.2.2.1 = mir₀.2.2.1 := by
      rw [← hsL_def]
      change (if leakCond.eval ρ₁ = true then (mLeakE s0 epNext).eval ρ₁ else mir₀).2.2.1 =
        mir₀.2.2.1
      cases leakCond.eval ρ₁ <;> rfl
    have hsLTr : sL.2.2.2.2.2.1 = mir₀.2.2.2.2.2.1 := by
      rw [← hsL_def]
      change (if leakCond.eval ρ₁ = true then (mLeakE s0 epNext).eval ρ₁ else mir₀).2.2.2.2.2.1 =
        mir₀.2.2.2.2.2.1
      cases leakCond.eval ρ₁ <;> rfl
    cases qv
    · change (if decide (qep < mir₀.2.2.1.1 + 1) = true then none else
          updMir.eval (.cons (leakBr.eval ρ₁) ρ₁)) = some s₁ at hev
      rw [hsL_def] at hev
      by_cases hlt : qep < mir₀.2.2.1.1 + 1
      · rw [decide_eq_true hlt] at hev
        cases hev
      · have hle : mir₀.2.2.1.1 + 1 ≤ qep := Nat.not_lt.mp hlt
        rw [decide_eq_false hlt] at hev
        change some _ = some s₁ at hev
        injection hev with hs₁
        have h1 : s₁.2.2.1 = (sL.2.2.1.1 + 1, sL.2.2.1.2) := by rw [← hs₁]; rfl
        have h2 : s₁.2.2.2.2.2.1 = sL.2.2.2.2.2.1 := by rw [← hs₁]; rfl
        rw [h1, hsLEp, h2, hsLTr]
        exact ⟨⟨Nat.le_trans hle (Nat.le_succ qep), hEB⟩, hle, hTr⟩
    · change (if decide (qep < mir₀.2.2.1.2 + 1) = true then none else
          updMir.eval (.cons (leakBr.eval ρ₁) ρ₁)) = some s₁ at hev
      rw [hsL_def] at hev
      by_cases hlt : qep < mir₀.2.2.1.2 + 1
      · rw [decide_eq_true hlt] at hev
        cases hev
      · have hle : mir₀.2.2.1.2 + 1 ≤ qep := Nat.not_lt.mp hlt
        rw [decide_eq_false hlt] at hev
        change some _ = some s₁ at hev
        injection hev with hs₁
        have h1 : s₁.2.2.1 = (sL.2.2.1.1, sL.2.2.1.2 + 1) := by rw [← hs₁]; rfl
        have h2 : s₁.2.2.2.2.2.1 = sL.2.2.2.2.2.1 := by rw [← hs₁]; rfl
        rw [h1, hsLEp, h2, hsLTr]
        exact ⟨⟨hEA, Nat.le_trans hle (Nat.le_succ qep)⟩, hle, hTr⟩

omit [SampleableType Pt] in
/-- `dfPostSendStateE` preserves `F8ChalNatBase qep` and extends `ex` by `c :: ex` whenever `s₁`
satisfies the `mEpMgmtE` bounds and `CtNatLt60 c` holds. -/
private theorem suppE_dfPostSendStateE_nat (tbl : OpQTbl AOps T')
    {Γ : List (Ty ASig)} {idA idB : IdentityKey} (qep : ℕ)
    {stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)}
    {s1E : Expr AOps Γ (simMirT ℓ Pt)}
    {qE : Expr AOps Γ .bool}
    {m0E : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt))}
    {isChallE : Expr AOps Γ .bool}
    {pq'E : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32)}
    {pnE : Expr AOps Γ (U32 (ℓ := ℓ) (Pt := Pt))}
    {cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    {ρ : Env Γ}
    {out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (dfSendCorrStateT ℓ Pt)).denote}
    (hv : SuppE tbl (dfPostSendStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      idA idB stE s1E qE m0E isChallE pq'E pnE cE) ρ out)
    (hqf_st : qFree tbl stE = true) (hqf_s1 : qFree tbl s1E = true)
    (hqf_q : qFree tbl qE = true) (hqf_c : qFree tbl cE = true)
    (hBase : F8ChalNatBase qep (stE.eval ρ).1.1)
    (hEx : ∀ c' ∈ (stE.eval ρ).2, CtNatLt60 c')
    (hS1Ep : (s1E.eval ρ).2.2.1.1 ≤ qep + 1 ∧ (s1E.eval ρ).2.2.1.2 ≤ qep + 1)
    (hS1Q : (if qE.eval ρ then (s1E.eval ρ).2.2.1.2 else (s1E.eval ρ).2.2.1.1) ≤ qep)
    (hS1Tr : ∀ r ∈ (s1E.eval ρ).2.2.2.2.2.1, r.1.2.1 ≤ qep)
    (hCt : CtNatLt60 (cE.eval ρ)) :
    F8ChalNatBase qep out.2.1.1 ∧ (∀ c' ∈ out.2.2, CtNatLt60 c') := by
  obtain ⟨_, ⟨vst, _, hst, ⟨vs1, _, hs1, ⟨vq, _, hq, ⟨vm0, _, _, ⟨visCh, _, _, ⟨vpq', _, _,
    ⟨vpn, vc, _, hc, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, vw, _, hpair⟩ := hv
  have hst' := suppE_eq_eval_of_qFree tbl _ _ hqf_st hst
  have hs1' := suppE_eq_eval_of_qFree tbl _ _ hqf_s1 hs1
  have hq' := suppE_eq_eval_of_qFree tbl _ _ hqf_q hq
  have hc' := suppE_eq_eval_of_qFree tbl _ _ hqf_c hc
  subst hst' hs1' hq' hc'
  obtain ⟨_, _, _, ⟨vsC', vex', hsC', hex', rfl⟩, rfl⟩ := hpair
  have hex_eq := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hex'
  subst hex_eq
  obtain ⟨vb, _, hb, _, rfl⟩ := hsC'
  obtain ⟨vm, _, hm, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨vhon, _, hhon, ⟨vc_ch, _, hc_ch, _, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
  have hm' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hm
  have hhon' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hhon
  have hc_ch' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hc_ch
  subst hhon' hc_ch'
  have hmEp : vm.2.2.1 = (s1E.eval ρ).2.2.1 := by rw [hm']; rfl
  have hmTr : vm.2.2.2.2.2.1 =
      ((qE.eval ρ, ((if qE.eval ρ then (s1E.eval ρ).2.2.1.2 else (s1E.eval ρ).2.2.1.1),
        (if qE.eval ρ then (s1E.eval ρ).2.2.2.1.2 else (s1E.eval ρ).2.2.2.1.1) + 1)),
       (vm0, vw)) :: (s1E.eval ρ).2.2.2.2.2.1 := by
    rw [hm']
    cases qE.eval ρ <;> rfl
  obtain ⟨_, _, hCA, hCB, hHon⟩ := hBase
  refine ⟨⟨?_, ?_, hCA, hCB, honestCtNatLt60_cons hCt hHon⟩, ?_⟩
  · rw [hmEp]
    exact hS1Ep
  · rw [hmTr]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hS1Q
    · exact hS1Tr r hr
  · intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hCt
    · exact hEx c' hc'

/-- **Send arm (`dfSendStepHaltedC`) structural extraction.** Every `SuppCA tbl Qa` output `v`
arises from an initial halted state `s₀` in `SuppE tbl stHaltedE ρ` and preserves
`DFChalNatInv qep`. -/
theorem suppCA_dfSendStepHaltedC_nat (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) →
      ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (hQaTr : ∀ x c, Qa .tr x (some c) → CtNatLt60 c)
    (hQaCh : ∀ x c, Qa .ch x (some c) → CtNatLt60 c)
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) (qep q : ℕ)
    (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt))
    (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chalE : Expr AOps Γ (.opt (PlainT (ℓ := ℓ) (Pt := Pt))))
    (rE : Expr AOps Γ (.opt (BV512 (ℓ := ℓ) (Pt := Pt))))
    {ρ : Env Γ}
    {v : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (dfHaltedT ℓ Pt)).denote}
    (hv : SuppCA tbl Qa (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB qep q stHaltedE qE m0E chalE rE) ρ v) :
    ∃ s₀ : (dfHaltedT ℓ Pt).denote, SuppE tbl stHaltedE ρ s₀ ∧
      (DFChalNatInv qep s₀ → DFChalNatInv qep v.2) := by
  obtain ⟨_, ⟨s₀, vrest, hs₀, _, rfl⟩, vb0, _, hbr0⟩ := hv
  refine ⟨s₀, hs₀, fun hInv => ?_⟩
  cases vb0
  · obtain ⟨veEp, hEp, hbrEp⟩ := hbr0
    have hEp_eq := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hEp
    cases veEp with
    | none =>
        obtain ⟨_, vh, _, hh, rfl⟩ := hbrEp
        have hh' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hh
        subst hh'
        exact hInv
    | some s₁ =>
        have ⟨hS1Ep, hS1Q, hS1Tr⟩ := eval_mEpMgmtE_bounds hEp_eq.symm rfl rfl
          hInv.1.1.1 hInv.1.1.2 hInv.1.2.1
        obtain ⟨vb1, _, hbr1⟩ := hbrEp
        cases vb1
        · obtain ⟨rq2, _, trPair3, _, vb2, _, hbr2⟩ := hbr1
          cases vb2
          · obtain ⟨rc4, _, pn5, _, optPub6, _, vePub, hvePub, hbrPub⟩ := hbr2
            cases hvePub
            cases optPub6 with
            | none =>
                obtain ⟨_, _, _, ⟨vdf, _, hdf, _, rfl⟩, rfl⟩ := hbrPub
                have hdf' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hdf
                subst hdf'
                exact hInv
            | some pubPair7 =>
                obtain ⟨res8, hqChal, veRes, hveRes, hbrRes⟩ := hbrPub
                cases hveRes
                cases res8 with
                | none =>
                    obtain ⟨_, _, _, ⟨vdf, _, hdf, _, rfl⟩, rfl⟩ := hbrRes
                    have hdf' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hdf
                    subst hdf'
                    exact hInv
                | some c =>
                    have hCt : CtNatLt60 c := by
                      obtain ⟨vch, _, hqBr⟩ := hqChal
                      cases vch with
                      | none =>
                          obtain ⟨x, _, hQa⟩ := hqBr
                          exact hQaTr x c hQa
                      | some _ =>
                          obtain ⟨x, _, hQa⟩ := hqBr
                          exact hQaCh x c hQa
                    obtain ⟨vp, hpost, _, _, _, ⟨_, _, ⟨_, rfl, rfl⟩, _, rfl⟩, rfl⟩ := hbrRes
                    exact suppE_dfPostSendStateE_nat tbl qep hpost
                      (by rfl) (by rfl) (by rfl) (by rfl)
                      hInv.1 hInv.2 hS1Ep hS1Q hS1Tr hCt
          · obtain ⟨_, _, _, ⟨vdf, _, hdf, _, rfl⟩, rfl⟩ := hbr2
            have hdf' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hdf
            subst hdf'
            exact hInv
        · obtain ⟨_, vh, _, hh, rfl⟩ := hbr1
          have hh' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hh
          subst hh'
          exact hInv
  · obtain ⟨_, vh, _, hh, rfl⟩ := hbr0
    have hh' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hh
    subst hh'
    exact hInv

/-- **Send arm (`dfSendStepHaltedC`) preserves `DFChalNatInv qep` (`SuppCA` level, expression-generic).** -/
theorem dfChalNatInv_send (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) →
      ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (hQaTr : ∀ x c, Qa .tr x (some c) → CtNatLt60 c)
    (hQaCh : ∀ x c, Qa .ch x (some c) → CtNatLt60 c)
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) (qep q : ℕ)
    (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt))
    (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chalE : Expr AOps Γ (.opt (PlainT (ℓ := ℓ) (Pt := Pt))))
    (rE : Expr AOps Γ (.opt (BV512 (ℓ := ℓ) (Pt := Pt))))
    (ρ : Env Γ)
    (hst : ∀ s₀, SuppE tbl stHaltedE ρ s₀ → DFChalNatInv qep s₀) :
    ∀ v, SuppCA tbl Qa (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) idA idB qep q stHaltedE qE m0E chalE rE) ρ v →
      DFChalNatInv qep v.2 := by
  intro v hv
  obtain ⟨s₀, hs₀, himp⟩ := suppCA_dfSendStepHaltedC_nat tbl Qa hQaTr hQaCh idA idB qep q
    stHaltedE qE m0E chalE rE hv
  exact himp (hst s₀ hs₀)

/-- **Full `dfStepHaltedC` send arm preserves `DFChalNatInv qep`.** -/
theorem dfChalNatInv_send_arm (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) →
      ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (hQaTr : ∀ x c, Qa .tr x (some c) → CtNatLt60 c)
    (hQaCh : ∀ x c, Qa .ch x (some c) → CtNatLt60 c)
    (idA idB : IdentityKey) (qep q : ℕ)
    (arg : (dfSendArgTH ℓ Pt).denote)
    (s : (dfHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hInv : DFChalNatInv qep s) :
    ∀ v, SuppCA tbl Qa
        (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) idA idB qep q
          (.var (.succ .zero))
          (.fst (.var .zero))
          (.fst (.snd (.var .zero)))
          (.fst (.snd (.snd (.var .zero))))
          (.snd (.snd (.snd (.var .zero)))))
        (.cons arg (.cons s (.cons qv .nil))) v →
      DFChalNatInv qep v.2 :=
  dfChalNatInv_send tbl Qa hQaTr hQaCh idA idB qep q _ _ _ _ _ _
    (by rintro _ rfl; exact hInv)

/-! ## §3. Init (`simDeliverForgeInitHaltedC`) and `dfStepHaltedC` step combinator -/

theorem dfChalNatInv_initSuppC (tbl : OpQTbl AOps T') (qep : ℕ) (ρ : Env [Ty.unit]) :
    ∀ v, SuppC tbl (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ρ v →
      DFChalNatInv qep v.2 := by
  intro v ⟨_, _, hret⟩
  obtain ⟨_, _, _, ⟨_, _, ⟨_, _, hsC, hex, rfl⟩, _, rfl⟩, rfl⟩ := hret
  have hex' := suppE_eq_eval_of_qFree tbl _ _ rfl hex; subst hex'
  obtain ⟨vb, _, hb, _, rfl⟩ := hsC
  obtain ⟨vm, _, hm, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨vh, _, hh, ⟨vch, _, hch, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
  have hm' := suppE_eq_eval_of_qFree tbl _ _ rfl hm; have hh' := suppE_eq_eval_of_qFree tbl _ _ rfl hh
  have hch' := suppE_eq_eval_of_qFree tbl _ _ rfl hch; subst hm' hh' hch'
  refine ⟨⟨⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ hr => absurd hr List.not_mem_nil, fun g hg => ?_,
    fun _ hg => absurd hg List.not_mem_nil, fun _ hw => absurd hw List.not_mem_nil⟩, fun _ hc => absurd hc List.not_mem_nil⟩
  rcases List.mem_singleton.mp hg with rfl; exact Nat.two_pow_pos 60

theorem dfChalNatInv_step_of_recv (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) →
      ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (hQaTr : ∀ x c, Qa .tr x (some c) → CtNatLt60 c)
    (hQaCh : ∀ x c, Qa .ch x (some c) → CtNatLt60 c)
    (idA idB : IdentityKey) (qep q : ℕ)
    (s : (dfHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hInv : DFChalNatInv qep s)
    (hRecv : ∀ x v, x.1 = s.1 →
      SuppCA tbl Qa (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q) (.cons x .nil) v →
      F8ChalNatBase qep v.2.1.1 ∧ (∀ c ∈ v.2.2, CtNatLt60 c)) :
    ∀ v, SuppCA tbl Qa (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q)
        (.cons s (.cons qv .nil)) v → DFChalNatInv qep v.2 := by
  intro v ⟨vc1, _, h1⟩
  cases vc1 with
  | inl arg => exact dfChalNatInv_send_arm tbl Qa hQaTr hQaCh idA idB qep q arg s qv hInv v h1
  | inr w =>
      obtain ⟨vc2, _, h2⟩ := h1
      cases vc2 with
      | inl rArg =>
          obtain ⟨_, _, vhk, ⟨_, ⟨vs1, vr, hvs1, _, rfl⟩, hwk⟩, hret⟩ := h2
          have hvs1_eq : vs1 = s.1 := by obtain ⟨_, h, rfl⟩ := hvs1; exact congrArg Prod.fst h
          obtain ⟨_, _, _, ⟨vdf, _, hvdf, _, rfl⟩, rfl⟩ := hret
          have hvdf_eq : vdf = vhk.2 := by obtain ⟨_, h, rfl⟩ := hvdf; exact congrArg Prod.snd h
          rw [hvdf_eq]
          exact hRecv (vs1, vr) vhk hvs1_eq (suppCA_renameM tbl Qa _ (ρ₁ := .cons (vs1, vr) .nil)
            (fun _ u => by cases u with | zero => rfl | succ u' => nomatch u') hwk)
      | inr z => exact dfChalNatInv_corr_arm tbl Qa idA idB qep q z w s qv hInv v h2

end Arms

end Computational.Proofs.WordRAM.Session.DFChalNatInvSendCorr
