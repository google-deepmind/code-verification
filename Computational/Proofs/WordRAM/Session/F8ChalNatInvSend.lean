/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef  -- proof-setup: allow-public-import F8ChalNatBase / F8ChalNatInv / DFChalNatInv appear in exported statements
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvChal  -- proof-setup: allow-public-import F8Qa / DFQa / SuppCA appear in exported premises
public import Computational.Specifications.LibsignalCli.CliBudgets

/-!
# `F8ChalNatInv` / `DFChalNatInv` preservation through the send arms (`#22`, `#51`, `#52`)

**Not trusted.** Port of `SessPresQueryFitProofs.simBaseInv_epMgmt` / `simBaseInv_postSend` to
the DSL send programs in answer-aware support `SuppCA`:

* `MirPostEpMgmt` / `mirPostEpMgmt_of_suppE`: shared `#51`/`#52` `mEpMgmtE` preservation.
* `f8ChalNatBase_scPostSendAtomicE` / `dfChalNat_dfPostSendStateE`: post-send state updates.
* `f8ChalNat_haltedSendHook_of` / `f8ChalNat_sendHook_of` / `f8ChalNat_sendArm`: `#51` (`simFig8`)
  send-arm preservation.
* `dfChalNat_sendStepHalted_of` / `dfChalNat_sendStep_of` / `dfChalNat_sendArm`: `#52`
  (`simDeliverForge`) send-arm preservation.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalSim (initSim)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoGames.SM (healedByE leN maxN maxOptE pGet pSet posIdx sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (cliSessPrimsA instBitCodecX25519PtAbstract
  instInhabitedX25519PtAbstract)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (B BV256 BV512 Comp Env Expr GhostStT Ops PlainT Sig SMTag SMTagDF Ty U32
  atomicSessionOps atomicSig fig8CtT fig8SmIface fig8SmIfaceDF lpubT smQT smRT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT simFullT simMirEnc
  simMirT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet mB mChall mComp mCorrs
  mEpMgmtE mEpoch mIdx mLeakE mLeaks mMaxAcc mMk mRecordE mSafeChE mTL mTrans mWin scMk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE
  simFig8SendHookC simSendQueryC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedSendHookC
  simFig8HaltedStepSendC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfPostSendStateE
  dfSendCorrStateT dfSendStepC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT
  dfSendArgTH dfSendStepHaltedC)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE suppE_eq_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvChal (DFQa F8Qa)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 DFChalNatInv F8ChalNatBase
  F8ChalNatInv honestCtNatLt60_cons)

namespace Computational.Proofs.WordRAM.Session.F8ChalNatInvSend

/-! ## Structural `SuppE` projections -/

section SuppEProj

private theorem suppE_let_elim {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S₀)} {a b : Ty S₀}
    {ea : Expr O Γ a} {eb : Expr O (a :: Γ) b} {ρ : Env Γ} {v : b.denote}
    (h : SuppE tbl (.letE ea eb) ρ v) :
    ∃ va, SuppE tbl ea ρ va ∧ SuppE tbl eb (.cons va ρ) v :=
  h

private theorem suppE_pair_fst {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S₀)} {a b : Ty S₀}
    {ea : Expr O Γ a} {eb : Expr O Γ b} {ρ : Env Γ} {v : (Ty.prod a b).denote}
    (h : SuppE tbl (.pair ea eb) ρ v) : SuppE tbl ea ρ v.1 := by
  obtain ⟨va, vb, ha, -, rfl⟩ := h
  exact ha

private theorem suppE_pair_snd {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S₀)} {a b : Ty S₀}
    {ea : Expr O Γ a} {eb : Expr O Γ b} {ρ : Env Γ} {v : (Ty.prod a b).denote}
    (h : SuppE tbl (.pair ea eb) ρ v) : SuppE tbl eb ρ v.2 := by
  obtain ⟨va, vb, -, hb, rfl⟩ := h
  exact hb

end SuppEProj

/-! ## Shared `mEpMgmtE` and post-send base preservation (`#51` and `#52`) -/

section EpMgmtAndPostSend

variable {ℓ : ℕ} {Pt : Type}

/-- Mirror-state bounds established when `mEpMgmtE qep` succeeds (`some s₁`) for party `qB`. -/
@[expose] def MirPostEpMgmt (qep : ℕ) (qB : Bool) (s₁ : (simMirT ℓ Pt).denote) : Prop :=
  (s₁.2.2.1.1 ≤ qep + 1 ∧ s₁.2.2.1.2 ≤ qep + 1) ∧
  (if qB then s₁.2.2.1.2 else s₁.2.2.1.1) ≤ qep ∧
  (∀ r ∈ s₁.2.2.2.2.2.1, r.1.2.1 ≤ qep)

private theorem mLeakE_eval_epoch {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : Expr O Γ (simMirT ℓ Pt)) (l : Expr O Γ .nat) (ρ : Env Γ) :
    ((mLeakE s l).eval ρ).2.2.1 = (s.eval ρ).2.2.1 :=
  rfl

private theorem mLeakE_eval_trans {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : Expr O Γ (simMirT ℓ Pt)) (l : Expr O Γ .nat) (ρ : Env Γ) :
    ((mLeakE s l).eval ρ).2.2.2.2.2.1 = (s.eval ρ).2.2.2.2.2.1 :=
  rfl

/-- `mEpMgmtE` contains no `.op` nodes, so it is `qFree` whenever its arguments are. -/
theorem qFree_mEpMgmtE {O : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : Expr O Γ (simMirT ℓ Pt)) (p bad : Expr O Γ .bool)
    (hs : qFree tbl s = true) (hp : qFree tbl p = true) (hbad : qFree tbl bad = true) :
    qFree tbl (mEpMgmtE qep s p bad) = true := by
  simp [mEpMgmtE, mLeakE, mSafeChE, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
    mMaxAcc, mLeaks, mCorrs, eLet, sendsInE, healedByE, maxOptE, leN, maxN, pGet, pSet, qFree,
    Expr.v0, Expr.v1, hs, hp, hbad]

/-- DSL-level counterpart of `SessPresQueryFitProofs.simBaseInv_epMgmt`. -/
theorem mirPostEpMgmt_eval {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (qep : ℕ) (s : Expr O Γ (simMirT ℓ Pt)) (p bad : Expr O Γ .bool) (ρ : Env Γ)
    {s₁ : (simMirT ℓ Pt).denote}
    (hEp : (s.eval ρ).2.2.1.1 ≤ qep + 1 ∧ (s.eval ρ).2.2.1.2 ≤ qep + 1)
    (hTr : ∀ r ∈ (s.eval ρ).2.2.2.2.2.1, r.1.2.1 ≤ qep)
    (hep : (mEpMgmtE qep s p bad).eval ρ = some s₁) :
    MirPostEpMgmt (ℓ := ℓ) (Pt := Pt) qep (p.eval ρ) s₁ := by
  let Γ0 : List (Ty (atomicSig ℓ Pt)) := .prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ
  let s0 : Expr O Γ0 (simMirT ℓ Pt) := .fst .v0
  let p0 : Expr O Γ0 .bool := .fst (.snd .v0)
  let bad0 : Expr O Γ0 .bool := .snd (.snd .v0)
  let epNext : Expr O Γ0 .nat := .add (pGet (mEpoch s0) p0) (.nat 1)
  let updMir : Expr O (simMirT ℓ Pt :: Γ0) (simMirT ℓ Pt) :=
    mMk (mB .v0) (mWin .v0)
      (pSet (mEpoch .v0) (.fst (.snd .v1))
        (.add (pGet (mEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
      (pSet (mIdx .v0) (.fst (.snd .v1)) (.nat 0))
      (mTL .v0) (mTrans .v0) (mChall .v0) (mComp .v0)
      (mMaxAcc .v0) (mLeaks .v0) (mCorrs .v0)
  change (Expr.ite (sendsInE p0 epNext)
      (.ite (.lt (.nat qep) epNext)
        .none
        (eLet (.ite (.and bad0 (.not (mSafeChE s0 p0))) (mLeakE s0 epNext) s0)
          (.some updMir)))
      (.ite (.lt (.nat qep) (pGet (mEpoch s0) p0)) .none (.some s0))).eval
      (.cons (s.eval ρ, (p.eval ρ, bad.eval ρ)) ρ) = some s₁ at hep
  generalize s.eval ρ = mir at hEp hTr hep
  generalize p.eval ρ = qB at hep ⊢
  generalize bad.eval ρ = badB at hep
  let ρ0 : Env Γ0 := .cons (mir, (qB, badB)) ρ
  change (Expr.ite (sendsInE p0 epNext)
      (.ite (.lt (.nat qep) epNext)
        .none
        (eLet (.ite (.and bad0 (.not (mSafeChE s0 p0))) (mLeakE s0 epNext) s0)
          (.some updMir)))
      (.ite (.lt (.nat qep) (pGet (mEpoch s0) p0)) .none (.some s0))).eval ρ0 = some s₁ at hep
  have hGetEp : (pGet (mEpoch s0) p0).eval ρ0 =
      (if qB = true then mir.2.2.1.2 else mir.2.2.1.1) := by
    dsimp only [ρ0, s0, p0, pGet, mEpoch, Expr.eval, Expr.v0, Env.get]
    cases qB <;> rfl
  have hs0Eval : s0.eval ρ0 = mir := rfl
  cases hSend : (sendsInE p0 epNext).eval ρ0
  · simp only [Expr.eval, hSend, Bool.false_eq_true, ↓reduceIte, hGetEp, hs0Eval] at hep
    by_cases hLt : qep < (if qB = true then mir.2.2.1.2 else mir.2.2.1.1)
    · simp only [decide_eq_true hLt, ↓reduceIte] at hep
      nomatch hep
    · simp only [decide_eq_false hLt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hep
      subst hep
      cases qB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hLt ⊢
        exact ⟨hEp, Nat.not_lt.mp hLt, hTr⟩
      · simp only [↓reduceIte] at hLt ⊢
        exact ⟨hEp, Nat.not_lt.mp hLt, hTr⟩
  · have hEpNext : epNext.eval ρ0 = (if qB = true then mir.2.2.1.2 else mir.2.2.1.1) + 1 := by
      change (pGet (mEpoch s0) p0).eval ρ0 + 1 = _
      rw [hGetEp]
    simp only [Expr.eval, eLet, hSend, ↓reduceIte, hEpNext] at hep
    by_cases hLt : qep < (if qB = true then mir.2.2.1.2 else mir.2.2.1.1) + 1
    · simp only [decide_eq_true hLt, ↓reduceIte] at hep
      nomatch hep
    · simp only [decide_eq_false hLt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hep
      let sL : (simMirT ℓ Pt).denote :=
        if (bad0.eval ρ0 && !(mSafeChE s0 p0).eval ρ0) = true then
          (mLeakE s0 epNext).eval ρ0
        else s0.eval ρ0
      have hsLEp : sL.2.2.1 = mir.2.2.1 := by
        dsimp only [sL]
        split_ifs
        · exact mLeakE_eval_epoch s0 epNext ρ0
        · rfl
      have hsLTr : sL.2.2.2.2.2.1 = mir.2.2.2.2.2.1 := by
        dsimp only [sL]
        split_ifs
        · exact mLeakE_eval_trans s0 epNext ρ0
        · rfl
      have hs1Eq : updMir.eval (.cons sL ρ0) = s₁ := hep
      rw [← hs1Eq]
      have hEpoch' : (updMir.eval (.cons sL ρ0)).2.2.1 =
          (if qB = true then (mir.2.2.1.1, mir.2.2.1.2 + 1)
           else (mir.2.2.1.1 + 1, mir.2.2.1.2)) := by
        simp only [updMir, ρ0, mMk, pSet, pGet, mEpoch, Expr.eval, Expr.v0, Expr.v1,
          Env.get_cons_zero, Env.get_cons_succ, hsLEp]
        cases qB <;> rfl
      have hTrans' : (updMir.eval (.cons sL ρ0)).2.2.2.2.2.1 = mir.2.2.2.2.2.1 := hsLTr
      dsimp only [MirPostEpMgmt]
      cases qB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hLt hEpoch' ⊢
        rw [hEpoch', hTrans']
        exact ⟨⟨Nat.le_succ_of_le (Nat.not_lt.mp hLt), hEp.2⟩, Nat.not_lt.mp hLt, hTr⟩
      · simp only [↓reduceIte] at hLt hEpoch' ⊢
        rw [hEpoch', hTrans']
        exact ⟨⟨hEp.1, Nat.le_succ_of_le (Nat.not_lt.mp hLt)⟩, Nat.not_lt.mp hLt, hTr⟩

/-- `SuppE` version of `mirPostEpMgmt_eval` (reusable across `#51` and `#52`). -/
theorem mirPostEpMgmt_of_suppE {O : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {s : Expr O Γ (simMirT ℓ Pt)} {p bad : Expr O Γ .bool} {ρ : Env Γ}
    {s₁ : (simMirT ℓ Pt).denote}
    (hsupp : SuppE tbl (mEpMgmtE qep s p bad) ρ (some s₁))
    (hs : qFree tbl s = true) (hp : qFree tbl p = true) (hbad : qFree tbl bad = true)
    (hEp : (s.eval ρ).2.2.1.1 ≤ qep + 1 ∧ (s.eval ρ).2.2.1.2 ≤ qep + 1)
    (hTr : ∀ r ∈ (s.eval ρ).2.2.2.2.2.1, r.1.2.1 ≤ qep) :
    MirPostEpMgmt (ℓ := ℓ) (Pt := Pt) qep (p.eval ρ) s₁ :=
  mirPostEpMgmt_eval qep s p bad ρ hEp hTr
    (suppE_eq_eval_of_qFree tbl _ ρ (qFree_mEpMgmtE tbl qep s p bad hs hp hbad) hsupp).symm

/-- `SuppE` preservation of `F8ChalNatBase` across `#51`'s `scPostSendAtomicE`. -/
theorem f8ChalNatBase_scPostSendAtomicE [DecidableEq Pt] [Zero Pt] {ι' : Type} {T' : OracleSpec ι'}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (qep : ℕ) (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (sCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simFullT ℓ Pt))
    (s1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simMirT ℓ Pt))
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (m0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (pq'E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B (ℓ := ℓ) (Pt := Pt) 32))
    (pnE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (U32 (ℓ := ℓ) (Pt := Pt)))
    (cVE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) {wsC : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (simFullT ℓ Pt)).denote}
    (hsC : ∀ sC, SuppE tbl sCE ρ sC → F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep sC.1)
    (hs1 : ∀ s₁ qB, SuppE tbl s1E ρ s₁ → SuppE tbl qBE ρ qB →
      MirPostEpMgmt (ℓ := ℓ) (Pt := Pt) qep qB s₁)
    (hc : ∀ c, SuppE tbl cVE ρ c → CtNatLt60 (ℓ := ℓ) (Pt := Pt) c)
    (hwsC : SuppE tbl (scPostSendAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB sCE s1E qBE m0E chBE pq'E pnE cVE)
      ρ wsC) :
    F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep wsC.2.1 := by
  obtain ⟨arg, harg, hlet1⟩ := suppE_let_elim tbl hwsC
  obtain ⟨w0, -, hlet2⟩ := suppE_let_elim tbl hlet1
  obtain ⟨ks0, -, hbody⟩ := suppE_let_elim tbl hlet2
  obtain ⟨sC, r1, hsC0, hr1, rfl⟩ := harg
  obtain ⟨s₁, r2, hs10, hr2, rfl⟩ := hr1
  obtain ⟨qB, r3, hqB0, hr3, rfl⟩ := hr2
  obtain ⟨m0, r4, -, hr4, rfl⟩ := hr3
  obtain ⟨chB, r5, -, hr5, rfl⟩ := hr4
  obtain ⟨pq', r6, -, hr6, rfl⟩ := hr5
  obtain ⟨pn, c, -, hc0, rfl⟩ := hr6
  have hbase' := suppE_pair_fst tbl (suppE_pair_snd tbl hbody)
  have hBase0 := hsC sC hsC0
  have hMir := hs1 s₁ qB hs10 hqB0
  have hCt := hc c hc0
  rw [suppE_eq_eval_of_qFree tbl _ _ rfl hbase']
  refine ⟨hMir.1, ?_, hBase0.2.2.1, hBase0.2.2.2.1,
    honestCtNatLt60_cons hCt hBase0.2.2.2.2⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · dsimp only [pGet, mEpoch, Expr.eval, Expr.v0, Expr.v2, Env.get]
    cases qB <;> exact hMir.2.1
  · exact hMir.2.2 r hr

end EpMgmtAndPostSend

/-! ## Challenger `.tr` / `.ch` answer bounds (`CtNatLt60`) -/

section ChalQueryNatLt60

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- Answer constraint sufficient for `#51` send: `.tr` and `.ch` answers satisfy `CtNatLt60`. -/
@[expose] def SendQaLt60
    (Qa : (g : (fig8SmIface ℓ Pt).Tag) →
      ((fig8SmIface ℓ Pt).dom g).denote → ((fig8SmIface ℓ Pt).cod g).denote → Prop) : Prop :=
  (∀ x c, Qa .tr x (some c) → CtNatLt60 (ℓ := ℓ) (Pt := Pt) c) ∧
  (∀ x c, Qa .ch x (some c) → CtNatLt60 (ℓ := ℓ) (Pt := Pt) c)

theorem sendQaLt60_f8Qa [BitCodec Pt] [Inhabited Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (capTag : SMTag → ℕ) :
    SendQaLt60 (ℓ := ℓ) (Pt := Pt)
      (F8Qa C K Dh encPt encT decT lam w capTag fig8CapNat) := by
  have hcap : fig8CapNat + 1 = 2 ^ 60 := by decide
  refine ⟨fun _ _ h => ?_, fun _ _ h => ?_⟩
  · obtain ⟨-, -, ⟨⟨hc1, -⟩, ⟨hc2, -⟩⟩⟩ := h
    exact ⟨hcap ▸ hc1, hcap ▸ hc2⟩
  · obtain ⟨-, -, ⟨⟨hc1, -⟩, ⟨hc2, -⟩⟩⟩ := h
    exact ⟨hcap ▸ hc1, hcap ▸ hc2⟩

omit [SampleableType Pt] in
/-- Any `some c` in `SuppCA` of `simSendQueryC` satisfies `CtNatLt60 c`. -/
theorem ctNatLt60_of_simSendQueryC [SampleableType Pt] {ι' : Type} {T' : OracleSpec ι'}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    {Qa : (g : (fig8SmIface ℓ Pt).Tag) →
      ((fig8SmIface ℓ Pt).dom g).denote → ((fig8SmIface ℓ Pt).cod g).denote → Prop}
    (hQa : SendQaLt60 (ℓ := ℓ) (Pt := Pt) Qa)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (pubVE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (lpubT (ℓ := ℓ) (Pt := Pt)))
    (m0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chalE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.opt (PlainT (ℓ := ℓ) (Pt := Pt))))
    (rcOptE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.opt (BV256 (ℓ := ℓ) (Pt := Pt))))
    (ρ : Env Γ) {c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hv : SuppCA tbl Qa (simSendQueryC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) qBE pubVE m0E chalE rcOptE) ρ (some c)) :
    CtNatLt60 (ℓ := ℓ) (Pt := Pt) c := by
  dsimp only [simSendQueryC, SuppCA] at hv
  obtain ⟨_, -, ve, -, hbr⟩ := hv
  cases ve with
  | none =>
      obtain ⟨x, -, hq⟩ := hbr
      exact hQa.1 x c hq
  | some _ =>
      obtain ⟨x, -, hq⟩ := hbr
      exact hQa.2 x c hq

end ChalQueryNatLt60

/-! ## `#51` (`simFig8`) send-arm preservation -/

section F8Send

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- General `SuppCA` preservation of `F8ChalNatBase` across `simFig8HaltedSendHookC`. -/
theorem f8ChalNat_haltedSendHook_of {ι' : Type} {T' : OracleSpec ι'}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    {Qa : (g : (fig8SmIface ℓ Pt).Tag) →
      ((fig8SmIface ℓ Pt).dom g).denote → ((fig8SmIface ℓ Pt).cod g).denote → Prop}
    (hQa : SendQaLt60 (ℓ := ℓ) (Pt := Pt) Qa)
    (idA idB : IdentityKey) (qep q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simHaltedT ℓ Pt))
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (m0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chalE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.opt (PlainT (ℓ := ℓ) (Pt := Pt))))
    (rE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.opt (BV512 (ℓ := ℓ) (Pt := Pt))))
    (ρ : Env Γ) {v : (Ty.prod (.opt (B (ℓ := ℓ) (Pt := Pt) 32)) (simHaltedT ℓ Pt)).denote}
    (hst : ∀ st, SuppE tbl stE ρ st → F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep st.1.1)
    (hv : SuppCA tbl Qa (simFig8HaltedSendHookC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB qep q stE qBE m0E chalE rE) ρ v) :
    F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep v.2.1.1 := by
  dsimp only [simFig8HaltedSendHookC] at hv
  obtain ⟨inp, hinp, hv⟩ := hv
  obtain ⟨st, r1, hst0, hr1, rfl⟩ := hinp
  obtain ⟨qB, r2, -, hr2, rfl⟩ := hr1
  obtain ⟨m0, r3, -, hr3, rfl⟩ := hr2
  obtain ⟨chal, r, -, -, rfl⟩ := hr3
  have hBase := hst st hst0
  obtain ⟨vb1, -, hv⟩ := hv
  cases vb1
  · obtain ⟨ve1, hve1, hv⟩ := hv
    cases ve1 with
    | none =>
        rw [suppE_eq_eval_of_qFree tbl _ _ rfl hv]
        exact hBase
    | some s₁ =>
        have hMir : MirPostEpMgmt (ℓ := ℓ) (Pt := Pt) qep qB s₁ :=
          mirPostEpMgmt_of_suppE tbl qep hve1 rfl rfl rfl hBase.1 hBase.2.1
        obtain ⟨vb2, -, hv⟩ := hv
        cases vb2
        · obtain ⟨rq, -, trPair, -, vb3, -, hv⟩ := hv
          cases vb3
          · obtain ⟨rcOpt, -, pn, -, optPub, -, vePub, hvePub, hv⟩ := hv
            cases hvePub
            cases optPub with
            | none =>
                rw [suppE_eq_eval_of_qFree tbl _ _ rfl hv]
                exact hBase
            | some pubPair =>
                obtain ⟨vcOpt, hsq, veCt, hveCt, hv⟩ := hv
                cases hveCt
                cases vcOpt with
                | none =>
                    rw [suppE_eq_eval_of_qFree tbl _ _ rfl hv]
                    exact hBase
                | some c =>
                    have hCt := ctNatLt60_of_simSendQueryC tbl hQa _ _ _ _ _ _ hsq
                    obtain ⟨wsC, hwsC, hv⟩ := hv
                    rw [suppE_eq_eval_of_qFree tbl _ _ rfl hv]
                    refine f8ChalNatBase_scPostSendAtomicE tbl qep idA idB _ _ _ _ _ _ _ _ _
                      (fun _ h => ?_) (fun _ _ hs1' hqB' => ?_) (fun _ hc' => ?_) hwsC
                    · rw [suppE_eq_eval_of_qFree tbl _ _ rfl h]; exact hBase
                    · rw [suppE_eq_eval_of_qFree tbl _ _ rfl hs1',
                          suppE_eq_eval_of_qFree tbl _ _ rfl hqB']
                      exact hMir
                    · rw [suppE_eq_eval_of_qFree tbl _ _ rfl hc']; exact hCt
          · rw [suppE_eq_eval_of_qFree tbl _ _ rfl hv]
            exact hBase
        · rw [suppE_eq_eval_of_qFree tbl _ _ rfl hv]
          exact hBase
  · rw [suppE_eq_eval_of_qFree tbl _ _ rfl hv]
    exact hBase

/-- General `SuppCA` preservation across `simFig8HaltedStepSendC` for any `SendQaLt60 Qa`. -/
theorem f8ChalNat_stepSend_of {ι' : Type} {T' : OracleSpec ι'}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    {Qa : (g : (fig8SmIface ℓ Pt).Tag) →
      ((fig8SmIface ℓ Pt).dom g).denote → ((fig8SmIface ℓ Pt).cod g).denote → Prop}
    (hQa : SendQaLt60 (ℓ := ℓ) (Pt := Pt) Qa)
    (idA idB : IdentityKey) (qep q : ℕ)
    (s : (simHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hN : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep s.1.1)
    {v : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (simHaltedT ℓ Pt)).denote}
    (hv : SuppCA tbl Qa
      (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q)
      (.cons s (.cons qv .nil)) v) :
    F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep v.2.1.1 := by
  dsimp only [simFig8HaltedStepSendC] at hv
  obtain ⟨ve, -, hv⟩ := hv
  cases ve with
  | none =>
      rw [suppE_eq_eval_of_qFree tbl _ _ rfl hv]
      exact hN
  | some u =>
      obtain ⟨vc, hvc, hv⟩ := hv
      rw [suppE_eq_eval_of_qFree tbl _ _ rfl hv]
      exact f8ChalNat_haltedSendHook_of tbl hQa idA idB qep q _ _ _ _ _ _
        (fun _ h => by cases h; exact hN) hvc

/-- **`#51` send-arm preservation (`F8ChalNatInv` / `F8ChalNatBase`)** at `sessTblL` and
`F8Qa … fig8CapNat`: directly discharges the `hSend` premise of
`F8ChalNatInvStep.f8ChalNat_hNStep_of_arms`. -/
theorem f8ChalNat_sendArm [BitCodec Pt] [Inhabited Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (capTag : SMTag → ℕ) (qep q : ℕ)
    (s : (simHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hN : F8ChalNatInv (ℓ := ℓ) (Pt := Pt) qep s)
    {v : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (simHaltedT ℓ Pt)).denote}
    (hv : SuppCA (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
      (F8Qa C K Dh encPt encT decT lam w capTag fig8CapNat)
      (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q)
      (.cons s (.cons qv .nil)) v) :
    F8ChalNatInv (ℓ := ℓ) (Pt := Pt) qep v.2 :=
  f8ChalNat_stepSend_of _ (sendQaLt60_f8Qa C K Dh encPt encT decT lam w capTag)
    idA idB qep q s qv hN hv

end F8Send

/-! ## `#52` (`simDeliverForge`) send-arm preservation -/

section DFSend

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

end DFSend

/-! ## Closed 0-binder `X25519Pt` Regime A / Regime B witnesses -/

section X25519Witnesses

end X25519Witnesses

end Computational.Proofs.WordRAM.Session.F8ChalNatInvSend
