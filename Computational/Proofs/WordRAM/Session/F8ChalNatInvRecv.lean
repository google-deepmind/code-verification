/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost -- proof-setup: allow-public-import fwdHookInpT, recvHookInpT, recvNewInpT, recvOutT, recvSameInpT appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost -- proof-setup: allow-public-import kDecOutT, keptEvalAtomicE, sentEvalAtomicE, kDecryptAtomicE, knownSeedDecryptAtomicFastC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvStep -- proof-setup: allow-public-import f8RecvHookC, F8Qa, F8Reach, f8Extra, F8ChalNatBase, F8ChalNatInv appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename -- proof-setup: allow-public-import SuppCA, SuppE, OpQTbl appear in exported signatures

/-!
# `#51` `F8ChalNatInv` Receive-Arm Structural Preservation (`Session/F8ChalNatInvRecv`, `#22`)

**Not trusted.** Structural `SuppE` / `SuppCA` helpers for mirror/state/chain updates and key-schedule
epoch bounds (also reused by `DFChalNatInvRecv`), plus unconditional `#51` `f8RecvHookC` preservation
(`f8ChalNat_recvArm`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq leN maxN minN otherE pGet pSet posEpoch posEq posIdx posSender)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (AtomicPureOp B Comp Env Expr Iface Ops PlainT PtT SMTag Sig Ty Var atomicSessionOps
  atomicSig fig8CtT fig8SmIface fig8StT lctT lpubT recvResultT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (kDecOutT kDecryptAtomicE
  knownSeedDecryptAtomicFastC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (fig8ReceiveAtomicE keptEvalAtomicE
  sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet getChainDE ghostAcceptC
  listGetDConstE listSetAtConstE mAcceptE mDeleteE mEpoch mInTransitE mMk mSetWin mTrans
  pushChainE sOpPure scBase scSetBase srecCt srecPos ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq
  ssSetAmb ssSetMirWin ssStopped ssUnackA unconsB)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (fwdHookInpT honestLookupE
  recvHookInpT recvHookOfBranchesC recvNewEvictedE recvNewInpT recvNewOfFwdC recvNewSCAmbE recvOutT
  recvSameInpT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKInpT evalCKSAtomicC
  fwhToAnsInp mkCE onAccBase onAccQ onAccT onAccW onAcceptInpT onAcceptPureAtomicC onAnswerInpT
  onAnswerPureAtomicC recvSameBranchAtomicC resyncInpT fwdAnsInpT semFwdAnswerAtomicC
  semFwdHookAtomicC semResyncAtomicC ssAcceptUpdate)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvChal (F8Qa)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 F8ChalNatBase F8ChalNatInv
  HonestCtNatLt60)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvStep (f8RecvHookC)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename (suppCA_callSub1C)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE suppE_eq_eval_of_qFree
  suppE_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.SimFig8Extra51 (f8Extra)

namespace Computational.Proofs.WordRAM.Session.F8ChalNatInvRecv

/-! ## §1. Pure `SuppE` / `SuppCA` helpers for mirror, state, and chain updates -/

section PureHelpers

variable {ℓ : ℕ} {Pt : Type} {O' : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}

private theorem mem_foldr_cons_init {α : Type} (xs init : List α) {z : α}
    (hz : z ∈ xs.foldr (fun x acc => x :: acc) init) : z ∈ xs ∨ z ∈ init := by
  induction xs with
  | nil => exact Or.inr hz
  | cons x xs ih =>
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · exact (ih hrest).imp (List.mem_cons_of_mem _) id

private theorem mem_foldr_filter_local {α : Type} (p : α → List α → Bool) (xs : List α) {z : α}
    (hz : z ∈ xs.foldr (fun x acc => if p x acc then acc else x :: acc) []) : z ∈ xs := by
  induction xs with
  | nil => nomatch hz
  | cons x xs ih =>
      dsimp only [List.foldr] at hz; split_ifs at hz
      · exact List.mem_cons_of_mem _ (ih hz)
      · rcases List.mem_cons.mp hz with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest)

private theorem foldr_uncons_mem {t : Ty (atomicSig ℓ Pt)}
    (f : t.denote → (Ty.opt (.prod t (.list t))).denote → (Ty.opt (.prod t (.list t))).denote)
    (hf0 : ∀ x, f x none = some (x, [])) (hfs : ∀ x q, f x (some q) = some (x, q.1 :: q.2))
    (l : List t.denote) {p : (Ty.prod t (.list t)).denote} (h : l.foldr f none = some p) :
    p.1 ∈ l ∧ ∀ z ∈ p.2, z ∈ l := by
  induction l generalizing p with
  | nil => nomatch h
  | cons x xs ih =>
      dsimp only [List.foldr] at h; cases hxs : xs.foldr f none with
      | none => rw [hxs, hf0] at h; cases h; exact ⟨List.mem_cons_self, fun _ hz => nomatch hz⟩
      | some q =>
          rw [hxs, hfs] at h; cases h; obtain ⟨hq1, hq2⟩ := ih hxs
          refine ⟨List.mem_cons_self, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hrest <;> exact List.mem_cons_of_mem _ (by first | exact hq1 | exact hq2 z hrest)

private theorem suppE_unconsB_some (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (K : ℕ) (xs : Expr O' Γ (.list t)) {ρ : Env Γ} {p : (Ty.prod t (.list t)).denote}
    (hq : qFree tbl xs = true) (hv : SuppE tbl (unconsB K xs) ρ (some p)) :
    p.1 ∈ xs.eval ρ ∧ ∀ z ∈ p.2, z ∈ xs.eval ρ := by
  have heq := suppE_eq_eval_of_qFree tbl (unconsB K xs) ρ (by dsimp only [unconsB, qFree]; rw [hq]; rfl) hv
  dsimp only [unconsB, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at heq
  obtain ⟨h1, h2⟩ := foldr_uncons_mem _ (fun _ => rfl) (fun _ _ => rfl) ((xs.eval ρ).take K) heq.symm
  exact ⟨List.mem_of_mem_take h1, fun z hz => List.mem_of_mem_take (h2 z hz)⟩

theorem suppE_pushChainE (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    (csE : Expr O' Γ (.list (ghostChainT ℓ Pt))) (gE : Expr O' Γ (ghostChainT ℓ Pt))
    {ρ : Env Γ} {csOut : List (ghostChainT ℓ Pt).denote} (hv : SuppE tbl (pushChainE csE gE) ρ csOut) :
    ∃ (cs : List (ghostChainT ℓ Pt).denote) (g : (ghostChainT ℓ Pt).denote),
      SuppE tbl csE ρ cs ∧ SuppE tbl gE ρ g ∧ ∀ z ∈ csOut, z ∈ cs ∨ z = g := by
  obtain ⟨_, ⟨cs, g, hcs, hg, rfl⟩, vc, _, hbr⟩ := hv
  let cs1E : Expr O' (.prod (.list (ghostChainT ℓ Pt)) (ghostChainT ℓ Pt) :: Γ) (.list (ghostChainT ℓ Pt)) :=
    Expr.foldrB 5 (.fst .v0) (.cons (.snd .v0) .nil) (.cons .v0 .v1)
  let ρc := Env.cons (t := .prod (.list (ghostChainT ℓ Pt)) (ghostChainT ℓ Pt)) (cs, g) ρ
  have hcs1 : ∀ z ∈ cs1E.eval ρc, z ∈ cs ∨ z = g := fun z hz => by
    dsimp only [cs1E, ρc, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hz
    exact (mem_foldr_cons_init _ _ hz).imp List.mem_of_mem_take List.mem_singleton.mp
  refine ⟨cs, g, hcs, hg, ?_⟩
  cases vc
  · rw [suppE_eq_eval_of_qFree tbl cs1E ρc rfl hbr]; exact hcs1
  · obtain ⟨vunc, hvunc, hopt⟩ := hbr; cases vunc with
    | none => rw [hopt]; intro _ hz; nomatch hz
    | some p =>
        obtain ⟨_, hp2⟩ := suppE_unconsB_some tbl 6 cs1E rfl hvunc
        obtain ⟨_, hp', rfl⟩ := hopt; cases hp'; exact fun z hz => hcs1 z (hp2 z hz)

theorem suppE_listGetDConstE (tbl : OpQTbl O' T') {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
      (xs : Expr O' Γ (.list t)) (idx : Expr O' Γ .nat) (defVal : Expr O' Γ t) {ρ : Env Γ} {v : t.denote},
      SuppE tbl (listGetDConstE fuel xs idx defVal) ρ v →
      (∃ l : List t.denote, SuppE tbl xs ρ l ∧ v ∈ l) ∨ SuppE tbl defVal ρ v
  | 0, _, _, _, _, _, _, hv => Or.inr hv
  | fuel + 1, _, xs, idx, defVal, _, _, hv => by
      obtain ⟨_, ⟨l, _, hl, ⟨_, _, _, hdef, rfl⟩, rfl⟩, vunc, hvunc, hopt⟩ := hv
      cases vunc with
      | none => obtain ⟨_, ⟨_, hp, rfl⟩, rfl⟩ := hopt; cases hp; exact Or.inr hdef
      | some p =>
          obtain ⟨hp1, hp2⟩ := suppE_unconsB_some tbl (fuel + 1) (.fst .v0) rfl hvunc
          dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hp1 hp2
          obtain ⟨vc, _, hbr⟩ := hopt; cases vc
          · rcases suppE_listGetDConstE tbl fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1)) hbr
              with ⟨_, ⟨_, hp', rfl⟩, hmem⟩ | ⟨_, ⟨_, hp', rfl⟩, rfl⟩
            · cases hp'; exact Or.inl ⟨l, hl, hp2 _ hmem⟩
            · cases hp'; exact Or.inr hdef
          · obtain ⟨_, hp', rfl⟩ := hbr; cases hp'; exact Or.inl ⟨l, hl, hp1⟩

private theorem qFree_listSetAtConstE (tbl : OpQTbl O' T') {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
      (xs : Expr O' Γ (.list t)) (idx : Expr O' Γ .nat) (val : Expr O' Γ t),
      qFree tbl xs = true → qFree tbl idx = true → qFree tbl val = true →
      qFree tbl (listSetAtConstE fuel xs idx val) = true
  | 0, _, _, _, _, hxs, _, _ => hxs
  | fuel + 1, Γ, xs, idx, val, hxs, hidx, hval => by
      have ih := qFree_listSetAtConstE tbl fuel (Γ := .prod t (.list t) :: .prod (.list t) (.prod .nat t) :: Γ)
        (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1)) rfl rfl rfl
      dsimp only [listSetAtConstE, eLet, unconsB, qFree]; rw [hxs, hidx, hval, ih]; rfl

theorem suppE_listSetAtConstE (tbl : OpQTbl O' T') {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
      (xs : Expr O' Γ (.list t)) (idx : Expr O' Γ .nat) (val : Expr O' Γ t) {ρ : Env Γ} {outL : List t.denote},
      qFree tbl xs = true → qFree tbl idx = true → qFree tbl val = true →
      SuppE tbl (listSetAtConstE fuel xs idx val) ρ outL → ∀ z ∈ outL, z ∈ xs.eval ρ ∨ z = val.eval ρ
  | 0, _, xs, _, _, ρ, _, hxs, _, _, hv, _, hz => Or.inl (suppE_eq_eval_of_qFree tbl xs ρ hxs hv ▸ hz)
  | fuel + 1, Γ, xs, idx, val, ρ, _, hxs, _, hval, hv, z, hz => by
      obtain ⟨_, ⟨l, _, hlE, ⟨vidx, vval, _, hvalE, rfl⟩, rfl⟩, vunc, hvunc, hopt⟩ := hv
      have hlEq := suppE_eq_eval_of_qFree tbl xs ρ hxs hlE
      have hvEq := suppE_eq_eval_of_qFree tbl val ρ hval hvalE
      cases vunc with
      | none => rw [hopt] at hz; nomatch hz
      | some p =>
          obtain ⟨hp1, hp2⟩ := suppE_unconsB_some tbl (fuel + 1) (.fst .v0) rfl hvunc
          dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hp1 hp2
          let ρs := Env.cons (t := .prod t (.list t)) p (Env.cons (t := .prod (.list t) (.prod .nat t)) (l, (vidx, vval)) ρ)
          obtain ⟨vc, _, hbr⟩ := hopt; cases vc
          · let tailE : Expr O' (.prod t (.list t) :: .prod (.list t) (.prod .nat t) :: Γ) (.list t) :=
              listSetAtConstE fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1))
            have hqRec : qFree tbl tailE = true :=
              qFree_listSetAtConstE tbl fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1)) rfl rfl rfl
            rw [suppE_eq_eval_of_qFree tbl (.cons (.fst .v0) tailE) ρs (by dsimp only [qFree, Expr.v0]; rw [hqRec]; rfl) hbr] at hz
            dsimp only [ρs, Expr.eval, Expr.v0, Env.get_cons_zero] at hz
            rcases List.mem_cons.mp hz with rfl | hrest
            · exact Or.inl (hlEq ▸ hp1)
            · rcases suppE_listSetAtConstE tbl fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1))
                (ρ := ρs) rfl rfl rfl (suppE_eval_of_qFree tbl tailE ρs hqRec) z hrest with hm | hev
              · dsimp only [ρs, Expr.eval, Expr.v0, Env.get_cons_zero] at hm; exact Or.inl (hlEq ▸ hp2 z hm)
              · dsimp only [ρs, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hev; exact Or.inr (hvEq ▸ hev)
          · rw [suppE_eq_eval_of_qFree tbl (.cons (.snd (.snd .v1)) (.snd .v0)) ρs rfl hbr] at hz
            dsimp only [ρs, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hz
            rcases List.mem_cons.mp hz with rfl | hrest <;> [exact Or.inr hvEq; exact Or.inl (hlEq ▸ hp2 z hrest)]

theorem ghostAcceptC_suppCA_epoch {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (tbl : OpQTbl O' T') (Qa : (g : I'.Tag) → (I'.dom g).denote → (I'.cod g).denote → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} (gE : Expr O' Γ (ghostChainT ℓ Pt)) (iE : Expr O' Γ .nat)
    {ρ : Env Γ} {gOut : (ghostChainT ℓ Pt).denote} (hv : SuppCA tbl Qa (ghostAcceptC I' gE iE) ρ gOut) :
    ∃ vg : (ghostChainT ℓ Pt).denote, SuppE tbl gE ρ vg ∧ gOut.2.1 = vg.2.1 := by
  obtain ⟨_, ⟨vg, _, hgE, _, rfl⟩, vc, _, hbr⟩ := hv
  cases vc <;>
  · obtain ⟨_, _, _, _, _, ⟨_, _, ⟨_, ⟨_, ⟨_, hp2, rfl⟩, rfl⟩, rfl⟩, _, rfl⟩, rfl⟩ := hbr
    cases hp2; exact ⟨vg, hgE, rfl⟩

theorem suppE_pGet (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {mE : Expr O' Γ (.prod t t)} {pE : Expr O' Γ .bool} {ρ : Env Γ} {out : t.denote}
    (hv : SuppE tbl (pGet mE pE) ρ out) :
    ∃ vm : (Ty.prod t t).denote, SuppE tbl mE ρ vm ∧ (out = vm.1 ∨ out = vm.2) := by
  obtain ⟨_, ⟨vm, _, hm, _, rfl⟩, vc, _, hbr⟩ := hv
  cases vc <;> · obtain ⟨_, ⟨_, hp, rfl⟩, rfl⟩ := hbr; cases hp; first | exact ⟨vm, hm, Or.inl rfl⟩ | exact ⟨vm, hm, Or.inr rfl⟩

theorem suppE_pSet (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {mE : Expr O' Γ (.prod t t)} {pE : Expr O' Γ .bool} {vE : Expr O' Γ t} {ρ : Env Γ} {out : (Ty.prod t t).denote}
    (hv : SuppE tbl (pSet mE pE vE) ρ out) :
    ∃ (vm : (Ty.prod t t).denote) (vv : t.denote),
      SuppE tbl mE ρ vm ∧ SuppE tbl vE ρ vv ∧ (out = (vv, vm.2) ∨ out = (vm.1, vv)) := by
  obtain ⟨_, ⟨vm, _, hm, ⟨_, vv, _, hv0, rfl⟩, rfl⟩, vc, _, hbr⟩ := hv
  cases vc <;>
  · obtain ⟨_, _, ⟨_, ⟨_, hp1, rfl⟩, rfl⟩, ⟨_, ⟨_, hp2, rfl⟩, rfl⟩, rfl⟩ := hbr
    cases hp1; cases hp2; first | exact ⟨vm, vv, hm, hv0, Or.inl rfl⟩ | exact ⟨vm, vv, hm, hv0, Or.inr rfl⟩

private theorem suppE_maxN (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {aE bE : Expr O' Γ .nat} {ρ : Env Γ} {out : ℕ} (hv : SuppE tbl (maxN aE bE) ρ out) :
    ∃ va vb : ℕ, SuppE tbl aE ρ va ∧ SuppE tbl bE ρ vb ∧ (out = va ∨ out = vb) := by
  obtain ⟨_, ⟨va, vb, ha, hb, rfl⟩, vc, _, hbr⟩ := hv
  cases vc <;> · obtain ⟨_, hp, rfl⟩ := hbr; cases hp; first | exact ⟨va, vb, ha, hb, Or.inl rfl⟩ | exact ⟨va, vb, ha, hb, Or.inr rfl⟩

theorem suppE_ssMk (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {mir pq pn ua hon ch am st} {ρ : Env Γ} {b : (simBaseT ℓ Pt).denote}
    (hv : SuppE tbl (ssMk mir pq pn ua hon ch am st) ρ b) :
    SuppE tbl mir ρ b.1 ∧ SuppE tbl hon ρ b.2.2.2.2.1 ∧ SuppE tbl ch ρ b.2.2.2.2.2.1 := by
  obtain ⟨_, _, hmir, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, hhon, ⟨_, _, hch, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
  exact ⟨hmir, hhon, hch⟩

private theorem suppE_mMk (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {b win ep idx tL trs chall comp ma leaks corrs} {ρ : Env Γ} {m : (simMirT ℓ Pt).denote}
    (hv : SuppE tbl (mMk b win ep idx tL trs chall comp ma leaks corrs) ρ m) :
    SuppE tbl ep ρ m.2.2.1 ∧ SuppE tbl trs ρ m.2.2.2.2.2.1 := by
  obtain ⟨_, _, _, ⟨_, _, _, ⟨_, _, hep, ⟨_, _, _, ⟨_, _, _, ⟨_, _, htrs, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
  exact ⟨hep, htrs⟩

theorem suppE_ssMir (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {sE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ} {m : (simMirT ℓ Pt).denote} (hv : SuppE tbl (ssMir sE) ρ m) :
    ∃ s : (simBaseT ℓ Pt).denote, SuppE tbl sE ρ s ∧ m = s.1 := by
  obtain ⟨s, hs, rfl⟩ := hv; exact ⟨s, hs, rfl⟩

theorem suppE_ssHonest (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {sE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ}
    {hon : (Ty.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))).denote}
    (hv : SuppE tbl (ssHonest sE) ρ hon) :
    ∃ s : (simBaseT ℓ Pt).denote, SuppE tbl sE ρ s ∧ hon = s.2.2.2.2.1 := by
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv; exact ⟨s, hs, rfl⟩

theorem suppE_ssChains (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {sE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ}
    {ch : (Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))).denote}
    (hv : SuppE tbl (ssChains sE) ρ ch) :
    ∃ s : (simBaseT ℓ Pt).denote, SuppE tbl sE ρ s ∧ ch = s.2.2.2.2.2.1 := by
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv; exact ⟨s, hs, rfl⟩

private theorem suppE_mEpoch (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {mE : Expr O' Γ (simMirT ℓ Pt)} {ρ : Env Γ} {ep : ℕ × ℕ} (hv : SuppE tbl (mEpoch mE) ρ ep) :
    ∃ m : (simMirT ℓ Pt).denote, SuppE tbl mE ρ m ∧ ep = m.2.2.1 := by
  obtain ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩ := hv; exact ⟨m, hm, rfl⟩

private theorem suppE_mTrans (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {mE : Expr O' Γ (simMirT ℓ Pt)} {ρ : Env Γ} {trs : List (simRecT ℓ Pt).denote}
    (hv : SuppE tbl (mTrans mE) ρ trs) :
    ∃ m : (simMirT ℓ Pt).denote, SuppE tbl mE ρ m ∧ trs = m.2.2.2.2.2.1 := by
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv; exact ⟨m, hm, rfl⟩

theorem suppE_ssSetMirWin_f8ChalNat [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {qep : ℕ} {sE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ}
    {b : (simBaseT ℓ Pt).denote} (hv : SuppE tbl (ssSetMirWin sE) ρ b)
    (hInp : ∀ s, SuppE tbl sE ρ s → F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep s) :
    F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep b := by
  obtain ⟨s, hs, hbody⟩ := hv
  obtain ⟨hmir, hhon, hch⟩ := suppE_ssMk tbl hbody
  obtain ⟨_, ⟨m0, _, hm0, _, rfl⟩, hmBody⟩ := hmir
  obtain ⟨hep, htrs⟩ := suppE_mMk tbl hmBody
  obtain ⟨_, ⟨_, hp1, rfl⟩, hepEq⟩ := suppE_mEpoch tbl hep
  obtain ⟨_, ⟨_, hp2, rfl⟩, htrsEq⟩ := suppE_mTrans tbl htrs
  cases hp1; cases hp2
  obtain ⟨s1, hs1, hmir0⟩ := suppE_ssMir tbl hm0
  obtain ⟨s2, hs2, hhonEq⟩ := suppE_ssHonest tbl hhon
  obtain ⟨s3, hs3, hchEq⟩ := suppE_ssChains tbl hch
  obtain ⟨hEp, hTr, hCA, hCB, hHon⟩ := hInp s hs
  exact ⟨by rw [hepEq, hmir0, hs1]; exact hEp, by rw [htrsEq, hmir0, hs1]; exact hTr,
    by rw [hchEq, hs3]; exact hCA, by rw [hchEq, hs3]; exact hCB, by rw [hhonEq, hs2]; exact hHon⟩

theorem suppE_ssSetAmb [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {sE : Expr O' Γ (simBaseT ℓ Pt)} {aE : Expr O' Γ .nat}
    {ρ : Env Γ} {b : (simBaseT ℓ Pt).denote} (hv : SuppE tbl (ssSetAmb sE aE) ρ b) :
    ∃ s : (simBaseT ℓ Pt).denote, SuppE tbl sE ρ s ∧
      b.1 = s.1 ∧ b.2.2.2.2.1 = s.2.2.2.2.1 ∧ b.2.2.2.2.2.1 = s.2.2.2.2.2.1 := by
  obtain ⟨_, ⟨s, _, hs, _, rfl⟩, hbody⟩ := hv
  obtain ⟨hmir, hhon, hch⟩ := suppE_ssMk tbl hbody
  obtain ⟨_, ⟨_, hp1, rfl⟩, hmirEq⟩ := suppE_ssMir tbl hmir
  obtain ⟨_, ⟨_, hp2, rfl⟩, hhonEq⟩ := suppE_ssHonest tbl hhon
  obtain ⟨_, ⟨_, hp3, rfl⟩, hchEq⟩ := suppE_ssChains tbl hch
  cases hp1; cases hp2; cases hp3; exact ⟨s, hs, hmirEq, hhonEq, hchEq⟩

theorem suppE_scSetBase [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {sCE : Expr O' Γ (simFullT ℓ Pt)} {bE : Expr O' Γ (simBaseT ℓ Pt)}
    {ρ : Env Γ} {sC : (simFullT ℓ Pt).denote} (hv : SuppE tbl (scSetBase sCE bE) ρ sC) :
    ∃ b : (simBaseT ℓ Pt).denote, SuppE tbl bE ρ b ∧ sC.1 = b := by
  obtain ⟨_, ⟨_, b, _, hb, rfl⟩, _, _, ⟨_, hp, rfl⟩, _, rfl⟩ := hv; cases hp; exact ⟨b, hb, rfl⟩

private theorem suppE_mDeleteE [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (Lq : ℕ) {mE : Expr O' Γ (simMirT ℓ Pt)}
    {posE : Expr O' Γ (.prod .bool (.prod .nat .nat))} {ρ : Env Γ} {mOut : (simMirT ℓ Pt).denote}
    (hv : SuppE tbl (mDeleteE Lq mE posE) ρ mOut) :
    ∃ m0 : (simMirT ℓ Pt).denote, SuppE tbl mE ρ m0 ∧
      mOut.2.2.1 = m0.2.2.1 ∧ ∀ r ∈ mOut.2.2.2.2.2.1, r ∈ m0.2.2.2.2.2.1 := by
  obtain ⟨_, ⟨m0, vp, hm0, _, rfl⟩, hbody⟩ := hv
  obtain ⟨hep, htrs⟩ := suppE_mMk tbl hbody
  obtain ⟨_, ⟨_, hw1, hm1⟩, hepEq⟩ := suppE_mEpoch tbl hep
  let foldE : Expr O' (.prod (simMirT ℓ Pt) (.prod .bool (.prod .nat .nat)) :: Γ) (.list (simRecT ℓ Pt)) :=
    Expr.foldrB Lq (mTrans (.fst .v0)) .nil (.ite (posEq (srecPos .v0) (.snd .v2)) .v1 (.cons .v0 .v1))
  have htrsEq := suppE_eq_eval_of_qFree tbl foldE (.cons (m0, vp) ρ) rfl htrs
  refine ⟨m0, hm0, by rw [hepEq, hm1, hw1]; rfl, fun r hr => ?_⟩
  rw [htrsEq] at hr; dsimp only [foldE, Expr.eval, mTrans, Expr.v0, Expr.v1, Env.get] at hr
  exact List.mem_of_mem_take (mem_foldr_filter_local _ _ hr)

theorem suppE_mAcceptE [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (Lq qep : ℕ) {mE : Expr O' Γ (simMirT ℓ Pt)}
    {qE : Expr O' Γ .bool} {posE : Expr O' Γ (.prod .bool (.prod .nat .nat))} {ρ : Env Γ}
    {mOut : (simMirT ℓ Pt).denote} (hv : SuppE tbl (mAcceptE Lq mE qE posE) ρ mOut)
    (hm : ∀ m0 : (simMirT ℓ Pt).denote, SuppE tbl mE ρ m0 →
      (m0.2.2.1.1 ≤ qep + 1 ∧ m0.2.2.1.2 ≤ qep + 1) ∧ ∀ r ∈ m0.2.2.2.2.2.1, r.1.2.1 ≤ qep)
    (hpos : ∀ vp : Bool × ℕ × ℕ, SuppE tbl posE ρ vp → vp.2.1 ≤ qep + 1) :
    (mOut.2.2.1.1 ≤ qep + 1 ∧ mOut.2.2.1.2 ≤ qep + 1) ∧ ∀ r ∈ mOut.2.2.2.2.2.1, r.1.2.1 ≤ qep := by
  obtain ⟨_, ⟨mDel, _, hmDel, ⟨_, vpos, _, hvpos, rfl⟩, rfl⟩, hbody⟩ := hv
  obtain ⟨m0, hm0, hDelEp, hDelSub⟩ := suppE_mDeleteE tbl Lq hmDel
  obtain ⟨⟨hEA, hEB⟩, hTr⟩ := hm m0 hm0
  have hvposLe := hpos vpos hvpos
  obtain ⟨hep, htrs⟩ := suppE_mMk tbl hbody
  obtain ⟨_, ⟨_, rfl, rfl⟩, htrsEq⟩ := suppE_mTrans tbl htrs
  obtain ⟨vm, vmax, hvm, hvmax, hepCases⟩ := suppE_pSet tbl hep
  obtain ⟨_, ⟨_, rfl, rfl⟩, hvmEq⟩ := suppE_mEpoch tbl hvm
  obtain ⟨va, vb, hva, hvb, hmaxCases⟩ := suppE_maxN tbl hvmax
  obtain ⟨vm', hvm', hpgetCases⟩ := suppE_pGet tbl hva
  obtain ⟨_, ⟨_, rfl, rfl⟩, hvm'Eq⟩ := suppE_mEpoch tbl hvm'
  obtain ⟨_, ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hvb
  have hvaLe : va ≤ qep + 1 := by rw [hvm'Eq, hDelEp] at hpgetCases; rcases hpgetCases with rfl | rfl <;> assumption
  have hvmaxLe : vmax ≤ qep + 1 := by rcases hmaxCases with rfl | rfl <;> assumption
  refine ⟨?_, fun r hr => hTr r (hDelSub r (htrsEq ▸ hr))⟩
  rw [hvmEq, hDelEp] at hepCases; rcases hepCases with h | h <;> rw [h] <;> [exact ⟨hvmaxLe, hEB⟩; exact ⟨hEA, hvmaxLe⟩]

theorem suppE_ssAcceptUpdate_f8ChalNat [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (Lq qep : ℕ) {sE : Expr O' Γ (simBaseT ℓ Pt)}
    {qE : Expr O' Γ .bool} {posE : Expr O' Γ (.prod .bool (.prod .nat .nat))}
    {csE : Expr O' Γ (.list (ghostChainT ℓ Pt))} {pq'E : Expr O' Γ (B 32)} {ρ : Env Γ}
    {bOut : (simBaseT ℓ Pt).denote}
    (hv : SuppE tbl (ssMk (mAcceptE Lq (ssMir sE) qE posE) (pSet (ssPq sE) qE pq'E)
      (ssPn sE) (.and (ssUnackA sE) qE) (ssHonest sE) (pSet (ssChains sE) qE csE) (ssAmb sE) (ssStopped sE)) ρ bOut)
    (hBase : ∀ s : (simBaseT ℓ Pt).denote, SuppE tbl sE ρ s → F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep s)
    (hpos : ∀ vp : Bool × ℕ × ℕ, SuppE tbl posE ρ vp → vp.2.1 ≤ qep + 1)
    (hcs : ∀ cs : List (ghostChainT ℓ Pt).denote, SuppE tbl csE ρ cs → ∀ g ∈ cs, g.2.1 < 2 ^ 60) :
    F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep bOut := by
  obtain ⟨hmir, hhon, hch⟩ := suppE_ssMk tbl hv
  obtain ⟨hEp, hTr⟩ := suppE_mAcceptE tbl Lq qep hmir
    (fun m0 hm0 => by obtain ⟨s, hs, rfl⟩ := suppE_ssMir tbl hm0; obtain ⟨h1, h2, _⟩ := hBase s hs; exact ⟨h1, h2⟩) hpos
  obtain ⟨sH, hsH, hhonEq⟩ := suppE_ssHonest tbl hhon
  obtain ⟨vch, vcs, hvch, hvcs, hchCases⟩ := suppE_pSet tbl hch
  obtain ⟨sC, hsC, hvchEq⟩ := suppE_ssChains tbl hvch
  obtain ⟨_, _, hCA, hCB, _⟩ := hBase sC hsC
  rw [hvchEq] at hchCases
  rcases hchCases with h | h
  · exact ⟨hEp, hTr, h ▸ hcs vcs hvcs, h ▸ hCB, hhonEq ▸ (hBase sH hsH).2.2.2.2⟩
  · exact ⟨hEp, hTr, h ▸ hCA, h ▸ hcs vcs hvcs, hhonEq ▸ (hBase sH hsH).2.2.2.2⟩

theorem suppE_getChainDE_epoch_lt60 (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))} {qep : ℕ}
    (bE : Expr O' Γ (simBaseT ℓ Pt)) (qBE : Expr O' Γ .bool) (ciE : Expr O' Γ .nat)
    {ρ : Env Γ} {g : (ghostChainT ℓ Pt).denote}
    (hb : ∀ b, SuppE tbl bE ρ b → F8ChalNatBase qep b)
    (hv : SuppE tbl (getChainDE (pGet (ssChains bE) qBE) ciE) ρ g) :
    g.2.1 < 2 ^ 60 := by
  rcases suppE_listGetDConstE tbl 5 _ _ _ hv with ⟨vcs, hvcs, hmem⟩ | hdef
  · obtain ⟨vch, hvch, hside⟩ := suppE_pGet tbl hvcs
    obtain ⟨b, hb0, rfl⟩ := suppE_ssChains tbl hvch
    rcases hside with rfl | rfl <;> [exact (hb b hb0).2.2.1 g hmem; exact (hb b hb0).2.2.2.1 g hmem]
  · rw [suppE_eq_eval_of_qFree tbl (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil)) : Expr O' Γ (ghostChainT ℓ Pt)) ρ rfl hdef]
    exact Nat.two_pow_pos 60

end PureHelpers

/-! ## §2. Key-schedule epoch bounds (`evalCKSAtomicC`) -/

section EvalCKSBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ι' : Type} {T' : OracleSpec ι'}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem suppE_fig8ReceiveAtomicE_epoch_le (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (B0 B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {stOut : (fig8StT (ℓ := ℓ) (Pt := Pt)).denote} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppE tbl (fig8ReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB B0 B_cap stE cE) ρ (some (stOut, r))) :
    ∃ vc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl cE ρ vc ∧ r.1 ≤ vc.1.1 := by
  obtain ⟨_, ⟨_, vc, _, hvc, rfl⟩, vb, _, hite⟩ := hv
  cases vb
  · obtain ⟨vs1?, _, hopt1⟩ := hite; cases vs1? with | none => cases hopt1 | some _ => ?_
    obtain ⟨vvr?, _, hopt2⟩ := hopt1; cases vvr? with | none => cases hopt2 | some _ => ?_
    obtain ⟨vfs?, _, hopt3⟩ := hopt2; cases vfs? with | none => cases hopt3 | some _ => ?_
    obtain ⟨_, ⟨_, _, _, ⟨vtOut, _, hvtOut, _, rfl⟩, rfl⟩, hsome⟩ := hopt3
    injection hsome with hpair; injection hpair with _ hrEq; subst hrEq
    have htEq := suppE_eq_eval_of_qFree tbl _ _ rfl hvtOut
    refine ⟨vc, hvc, ?_⟩
    dsimp only [Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] at htEq
    let a : ℕ := vc.1.1
    have ha : (vtOut : ℕ) = if decide (a < B_cap) = true then a else B_cap := htEq
    change (vtOut : ℕ) ≤ a; rw [ha]; cases hlt : decide (a < B_cap)
    · exact Nat.not_lt.mp (of_decide_eq_false hlt)
    · exact Nat.le_refl a
  · cases hite

theorem suppE_keptEvalAtomicE_epoch_le (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (T B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr AOps Γ (keptT ℓ Pt)) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppE tbl (keptEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB T B_cap kE cE) ρ (some (some r))) :
    ∃ vc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl cE ρ vc ∧ r.1 ≤ vc.1.1 := by
  obtain ⟨_, ⟨_, vc, _, hvc, rfl⟩, vfull?, _, hopt1⟩ := hv
  cases vfull? with
  | none =>
      obtain ⟨vrs?, _, hopt2⟩ := hopt1; cases vrs? with | none => cases hopt2 | some _ => ?_
      obtain ⟨_, ⟨vfs?, _, hopt3⟩, hsomeOuter⟩ := hopt2; injection hsomeOuter with hinnerEq; subst hinnerEq
      cases vfs? with | none => cases hopt3 | some _ => ?_
      obtain ⟨_, ⟨_, _, ⟨_, ⟨_, ⟨_, hp2, rfl⟩, rfl⟩, rfl⟩, _, rfl⟩, hsomeInner⟩ := hopt3
      cases hp2; injection hsomeInner with hrEq; subst hrEq; exact ⟨vc, hvc, le_rfl⟩
  | some _ =>
      obtain ⟨_, ⟨vf8?, hf8, hopt2⟩, hsomeOuter⟩ := hopt1; injection hsomeOuter with hinnerEq; subst hinnerEq
      cases vf8? with | none => cases hopt2 | some _ => ?_
      obtain ⟨_, ⟨_, hvf8_0, rfl⟩, hsomeInner⟩ := hopt2; cases hvf8_0; injection hsomeInner with hrEq; subst hrEq
      obtain ⟨_, ⟨_, hp1, rfl⟩, hle⟩ := suppE_fig8ReceiveAtomicE_epoch_le tbl idA idB T B_cap _ _ hf8
      cases hp1; exact ⟨vc, hvc, hle⟩

theorem suppE_sentEvalAtomicE_epoch_le (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (L B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (sentE : Expr AOps Γ (.list (sentEntryT ℓ Pt))) (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppE tbl (sentEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L B_cap sentE cE c'E) ρ (some (some r))) :
    ∃ vc' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl c'E ρ vc' ∧ r.1 ≤ vc'.1.1 := by
  obtain ⟨_, ⟨_, _, _, ⟨_, vc', _, hvc', rfl⟩, rfl⟩, vfind?, _, hopt1⟩ := hv
  cases vfind? with | none => cases hopt1 | some _ => ?_
  obtain ⟨_, ⟨vfs?, _, hopt2⟩, hsomeOuter⟩ := hopt1; injection hsomeOuter with hinnerEq; subst hinnerEq
  cases vfs? with | none => cases hopt2 | some _ => ?_
  obtain ⟨_, ⟨_, _, ⟨_, ⟨_, ⟨_, ⟨_, hp2, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _, rfl⟩, hsomeInner⟩ := hopt2
  cases hp2; injection hsomeInner with hrEq; subst hrEq; exact ⟨vc', hvc', le_rfl⟩

private theorem suppE_kDecryptAtomicE_epoch_le (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (seedE : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32))
    {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppE tbl (kDecryptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB B_cap qBE wE c'E seedE) ρ (some r)) :
    ∃ vc' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl c'E ρ vc' ∧ r.1 ≤ vc'.1.1 := by
  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, ⟨vc', _, hvc', _, rfl⟩, rfl⟩, rfl⟩, _, _, vlpub?, _, hopt1⟩ := hv
  cases vlpub? with | none => cases hopt1 | some _ => ?_
  obtain ⟨vkdec?, _, hopt2⟩ := hopt1; cases vkdec? with | none => cases hopt2 | some _ => ?_
  obtain ⟨_, ⟨vt, _, hvt, _, rfl⟩, hsome⟩ := hopt2; injection hsome with hrEq; subst hrEq
  have htEq := suppE_eq_eval_of_qFree tbl _ _ rfl hvt
  refine ⟨vc', hvc', ?_⟩
  dsimp only [minN, leN, Expr.eval, Expr.v0, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] at htEq
  let a : ℕ := vc'.1.1
  have ha : (vt : ℕ) = if (!decide (B_cap < a)) = true then a else B_cap := htEq
  change (vt : ℕ) ≤ a; rw [ha]; cases hlt : decide (B_cap < a)
  · exact Nat.le_refl a
  · exact Nat.le_of_lt (of_decide_eq_true hlt)

theorem suppCA_knownSeedDecryptAtomicFastC_epoch_le [SampleableType Pt] (tbl : OpQTbl AOps T')
    {ι : Type} {T_i : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T_i)
    (Qa : (g : I'.Tag) → (I'.dom g).denote → (I'.cod g).denote → Prop)
    (idA idB : IdentityKey) (L Kc B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (snapsE : Expr AOps Γ (.list (snapT ℓ Pt))) (qBE : Expr AOps Γ .bool) (tE : Expr AOps Γ .nat)
    (wE : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32)) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppCA tbl Qa (knownSeedDecryptAtomicFastC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L Kc B_cap I' snapsE qBE tE wE c'E) ρ (some (some r))) :
    ∃ vc' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl c'E ρ vc' ∧ r.1 ≤ vc'.1.1 := by
  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, vc', _, hvc', rfl⟩, rfl⟩, rfl⟩, rfl⟩, _, _, vopt, _, hcase⟩ := hv
  cases vopt with | none => cases hcase | some _ => ?_
  obtain ⟨_, hkdec, hsomeOuter⟩ := hcase; injection hsomeOuter with hinnerEq; subst hinnerEq
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp2, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hle⟩ := suppE_kDecryptAtomicE_epoch_le tbl idA idB B_cap _ _ _ _ hkdec
  cases hp2; exact ⟨vc', hvc', hle⟩

private theorem suppCA_evalCKSAtomicC_epoch_le [SampleableType Pt] (tbl : OpQTbl AOps T')
    (Qa : (g : (fig8SmIface ℓ Pt).Tag) → ((fig8SmIface ℓ Pt).dom g).denote → ((fig8SmIface ℓ Pt).cod g).denote → Prop)
    (idA idB : IdentityKey) (L B_cap T Kc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr AOps Γ (evalCKInpT ℓ Pt)) {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppCA tbl Qa (evalCKSAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L B_cap T Kc inpE) ρ (some (some r))) :
    ∃ x : (evalCKInpT ℓ Pt).denote, SuppE tbl inpE ρ x ∧ r.1 ≤ x.2.2.2.2.1.1 := by
  obtain ⟨x, hx, vpred?, hpred, hcase⟩ := hv
  cases vpred? with
  | none =>
      obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hle⟩ :=
        suppCA_knownSeedDecryptAtomicFastC_epoch_le tbl (fig8SmIface ℓ Pt) Qa idA idB L Kc B_cap _ _ _ _ _ hcase
      cases hp0; exact ⟨x, hx, hle⟩
  | some _ =>
      obtain ⟨_, hv0, hsomeOuter⟩ := hcase; cases hv0; injection hsomeOuter with hinnerEq; subst hinnerEq
      obtain ⟨vk?, hkept, hor⟩ := hpred; cases vk? with
      | none =>
          obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hle⟩ := suppE_sentEvalAtomicE_epoch_le tbl idA idB L B_cap _ _ _ hor
          cases hp0; exact ⟨x, hx, hle⟩
      | some _ =>
          obtain ⟨_, hvk0, hsomeKept⟩ := hor; cases hvk0; injection hsomeKept with hvkEq; subst hvkEq
          obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hle⟩ := suppE_keptEvalAtomicE_epoch_le tbl idA idB T B_cap _ _ hkept
          cases hp0; exact ⟨x, hx, hle⟩

end EvalCKSBounds

/-! ## §3. Receive Sub-Branches & Unconditional `#51` `f8ChalNat_recvArm` -/

section RecvArm

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "FTbl" => sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
local notation "FQ" capTag:max => F8Qa (ℓ := ℓ) C K Dh encPt encT decT lam w capTag fig8CapNat

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem suppE_honestLookupE_lt60 (Lq : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32))
    {ρ : Env Γ} {c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hHon : ∀ sC, SuppE FTbl sCE ρ sC → HonestCtNatLt60 (ℓ := ℓ) (Pt := Pt) sC.1.2.2.2.2.1)
    (hv : SuppE FTbl (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) Lq sCE qBE wE) ρ (some c)) :
    CtNatLt60 (ℓ := ℓ) (Pt := Pt) c := by
  obtain ⟨_, ⟨sC, _, hsC, ⟨_, _, _, _, rfl⟩, rfl⟩, vfind, hfind, hopt⟩ := hv
  cases vfind with | none => cases hopt | some wc => ?_
  obtain ⟨_, ⟨_, hwc0, rfl⟩, hsome⟩ := hopt; cases hwc0; injection hsome with hcEq; subst hcEq
  have hfindEq := suppE_eq_eval_of_qFree FTbl _ _ rfl hfind
  dsimp only [Expr.eval, ssHonest, scBase, Expr.v0, Env.get_cons_zero] at hfindEq
  exact hHon sC hsC wc (List.mem_of_mem_take (List.mem_of_find?_eq_some hfindEq.symm))

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem suppE_mkCE_epoch_lt60 {Γ : List (Ty (atomicSig ℓ Pt))}
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))) (tE : Expr AOps Γ .nat)
    (T?E : Expr AOps Γ (.opt (PtT (ℓ := ℓ) (Pt := Pt)))) (lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {c' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hhon : ∀ vhon?, SuppE FTbl honestCE ρ vhon? → ∀ hc, vhon? = some hc → hc.1.1 < 2 ^ 60)
    (ht : ∀ vt, SuppE FTbl tE ρ vt → vt < 2 ^ 60)
    (hv : SuppE FTbl (mkCE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) honestCE tE T?E lctE) ρ c') :
    c'.1.1 < 2 ^ 60 := by
  obtain ⟨_, ⟨vhon?, _, hvhon, ⟨_, _, ⟨vt, _, hvt, _, rfl⟩, _, rfl⟩, rfl⟩, vopt, ⟨_, hp0, rfl⟩, hcase⟩ := hv
  cases hp0; cases vhon? with
  | none => obtain ⟨_, hp1, rfl⟩ := hcase; cases hp1; exact ht vt hvt
  | some hc =>
      obtain ⟨vb, _, hbr⟩ := hcase; cases vb
      · obtain ⟨_, hp1, rfl⟩ := hbr; cases hp1; exact ht vt hvt
      · cases hbr; exact hhon (some hc) hvhon hc rfl

private theorem suppCA_onAcceptPureAtomicC_f8ChalNat (capTag : SMTag → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (L qep : ℕ) (inpE : Expr AOps Γ (onAcceptInpT ℓ Pt)) {ρ : Env Γ}
    {out : (Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)).denote}
    (hv : SuppCA FTbl (FQ capTag) (onAcceptPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) L qep inpE) ρ out)
    (hInp : ∀ x : (onAcceptInpT ℓ Pt).denote, SuppE FTbl inpE ρ x → F8ChalNatBase qep x.1 ∧ x.2.2.2.2.1 < 2 ^ 60) :
    F8ChalNatBase qep out.2 := by
  obtain ⟨x, hx, cs0, hcs, hbody⟩ := hv; obtain ⟨hBase, ht60⟩ := hInp x hx
  have hOldCs : ∀ cs : List (ghostChainT ℓ Pt).denote,
      (cs = x.1.2.2.2.2.2.1.1 ∨ cs = x.1.2.2.2.2.2.1.2) → ∀ g ∈ cs, g.2.1 < 2 ^ 60 := by
    rintro cs (rfl | rfl) <;> [exact hBase.2.2.1; exact hBase.2.2.2.1]
  have hcs60 : ∀ g ∈ cs0, g.2.1 < 2 ^ 60 := by
    obtain ⟨vci?, _, hciBr⟩ := hcs; cases vci? with
    | none =>
        obtain ⟨g', hg', hpush⟩ := hciBr
        obtain ⟨vg, ⟨_, _, _, ⟨_, _, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _, rfl⟩, rfl⟩, hg'Ep⟩ :=
          ghostAcceptC_suppCA_epoch FTbl (FQ capTag) _ _ hg'
        cases hp; have hg'60 : g'.2.1 < 2 ^ 60 := hg'Ep ▸ ht60
        obtain ⟨cs, _, hcsGet, hgPush, hmemPush⟩ := suppE_pushChainE FTbl _ _ hpush; cases hgPush
        obtain ⟨_, hvch, hchSide⟩ := suppE_pGet FTbl hcsGet
        obtain ⟨_, ⟨_, rfl, rfl⟩, hvchEq⟩ := suppE_ssChains FTbl hvch
        rw [hvchEq] at hchSide
        exact fun z hz => (hmemPush z hz).elim (hOldCs cs hchSide z) (fun h => h ▸ hg'60)
    | some _ =>
        obtain ⟨_, ⟨cs, _, hcsGet, ⟨_, _, _, _, rfl⟩, rfl⟩, g', hg', hset⟩ := hciBr
        obtain ⟨_, hvch, hchSide⟩ := suppE_pGet FTbl hcsGet
        obtain ⟨_, ⟨_, rfl, rfl⟩, hvchEq⟩ := suppE_ssChains FTbl hvch; rw [hvchEq] at hchSide
        obtain ⟨vg, hvg, hg'Ep⟩ := ghostAcceptC_suppCA_epoch FTbl (FQ capTag) _ _ hg'
        have hg'60 : g'.2.1 < 2 ^ 60 := by
          rw [hg'Ep]
          rcases suppE_listGetDConstE FTbl 5 (.fst .v0) (.fst (.snd .v0)) (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))) hvg
            with ⟨_, ⟨_, hp0', rfl⟩, hmem⟩ | ⟨_, _, _, ⟨_, _, hep0, _, rfl⟩, rfl⟩
          · cases hp0'; exact hOldCs cs hchSide vg hmem
          · rw [suppE_eq_eval_of_qFree FTbl (.nat 0) _ rfl hep0]; exact Nat.two_pow_pos 60
        exact fun z hz => (suppE_listSetAtConstE FTbl 5 (.fst .v1) (.fst (.snd .v1)) .v0 rfl rfl rfl hset z hz).elim
          (hOldCs cs hchSide z) (fun h => h ▸ hg'60)
  let ρ₂ := Env.cons (t := .list (ghostChainT ℓ Pt)) cs0 (.cons x ρ)
  obtain ⟨vdel, _, hdel⟩ := hbody; cases vdel
  · obtain ⟨vlt, hvlt, hlt⟩ := hdel
    have hvltEq := suppE_eq_eval_of_qFree FTbl (.lt (.nat (qep + 1)) (onAccT .v1)) ρ₂ rfl hvlt
    cases vlt
    · have htLe : x.2.2.2.2.1 ≤ qep + 1 := Nat.not_lt.mp (of_decide_eq_false hvltEq.symm)
      obtain ⟨vtriv, _, htriv⟩ := hlt; cases vtriv
      · obtain ⟨_, _, _, hbOut, rfl⟩ := htriv
        exact suppE_ssSetMirWin_f8ChalNat FTbl hbOut fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact hBase
      · obtain ⟨_, _, _, hbOut, rfl⟩ := htriv
        refine suppE_ssAcceptUpdate_f8ChalNat FTbl L qep hbOut
          (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact hBase) (fun _ hvp => ?_) (fun _ hcsE => by cases hcsE; exact hcs60)
        obtain ⟨_, _, _, ⟨_, _, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _, rfl⟩, rfl⟩ := hvp
        cases hp; exact htLe
    · obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hlt; cases hp; exact hBase
  · obtain ⟨vtr, hvtr, hopt⟩ := hdel
    let inTrE : Expr AOps (.list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ) (.opt (simRecT ℓ Pt)) :=
      mInTransitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        L (ssMir (onAccBase .v1)) (otherE (onAccQ .v1)) (onAccW .v1)
    have hvtrEq := suppE_eq_eval_of_qFree FTbl inTrE ρ₂ rfl hvtr
    cases vtr with
    | none => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hopt; cases hp; exact hBase
    | some r0 =>
        have hr0Mem : r0 ∈ x.1.1.2.2.2.2.2.1 := by
          dsimp only [inTrE, ρ₂, mInTransitE, eLet, ssMir, mTrans, onAccBase, onAccQ, onAccW,
            Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hvtrEq
          exact List.mem_of_mem_take (List.mem_of_find?_eq_some hvtrEq.symm)
        obtain ⟨_, _, _, hbOut, rfl⟩ := hopt
        exact suppE_ssAcceptUpdate_f8ChalNat FTbl L qep hbOut
          (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact hBase)
          (fun _ h => by obtain ⟨_, hp, rfl⟩ := h; cases hp; exact Nat.le_trans (hBase.2.1 r0 hr0Mem) (Nat.le_succ qep))
          (fun _ hcsE => by cases hcsE; exact hcs60)

private theorem suppCA_onAnswerPureAtomicC_f8ChalNat (capTag : SMTag → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (L qep : ℕ) (inpE : Expr AOps Γ (onAnswerInpT ℓ Pt)) {ρ : Env Γ}
    {out : (Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)).denote}
    (hv : SuppCA FTbl (FQ capTag) (onAnswerPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) L qep inpE) ρ out)
    (hInp : ∀ x : (onAnswerInpT ℓ Pt).denote, SuppE FTbl inpE ρ x →
      F8ChalNatBase qep x.1 ∧ (∀ acc, x.2.2.2.2.2.2.2 = some (.inr acc) → acc.1 < 2 ^ 60)) :
    F8ChalNatBase qep out.2 := by
  obtain ⟨x, hx, vres?, hvres?, hopt⟩ := hv; obtain ⟨hBase, hAcc⟩ := hInp x hx
  have hvresEq : vres? = x.2.2.2.2.2.2.2 := by
    obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hvres?; cases hp; rfl
  cases vres? with
  | none => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hopt; cases hp; exact hBase
  | some r =>
      obtain ⟨_, hvsum, hsum⟩ := hopt; cases hvsum; cases r with
      | inl _ => obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := hsum; cases hp; exact hBase
      | inr acc =>
          refine suppCA_onAcceptPureAtomicC_f8ChalNat capTag L qep _ hsum fun _ hy => ?_
          obtain ⟨_, _, ⟨_, hb, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, ⟨_, ht, rfl⟩, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
          cases hb; cases ht; exact ⟨hBase, hAcc acc hvresEq.symm⟩

private theorem suppCA_semFwdAnswerAtomicC_f8ChalNat (idA idB : IdentityKey) (capTag : SMTag → ℕ) (L qep T : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr AOps Γ (fwdAnsInpT ℓ Pt)) {ρ : Env Γ} {out : (recvOutT ℓ Pt).denote}
    (hxInv : ∀ x, SuppE FTbl inpE ρ x → F8ChalNatBase qep x.1.1)
    (hv : SuppCA FTbl (FQ capTag) (semFwdAnswerAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L qep T inpE) ρ out) :
    F8ChalNatBase qep out.2.1 := by
  obtain ⟨x, hx, vres?, hq, ansOut, hans, hret⟩ := hv
  have hBaseX := hxInv x hx
  have hRes60 : ∀ acc, vres? = some (.inr acc) → acc.1 < 2 ^ 60 := by
    rintro acc rfl; obtain ⟨vb, _, hbr⟩ := hq
    cases vb <;> · obtain ⟨_, _, hQa⟩ := hbr; exact (by decide : fig8CapNat + 1 = 2 ^ 60) ▸ hQa.2.2.1
  have hBaseAns : F8ChalNatBase qep ansOut.2 := by
    refine suppCA_onAnswerPureAtomicC_f8ChalNat capTag L qep _ hans fun _ hy => ?_
    obtain ⟨_, _, ⟨_, ⟨_, hpB, rfl⟩, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, hresEq, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
    cases hpB; cases hresEq; exact ⟨hBaseX, hRes60⟩
  obtain ⟨_, _, _, ⟨_, _, ⟨_, hpOut, rfl⟩, _, rfl⟩, rfl⟩ := hret; cases hpOut; exact hBaseAns

private theorem suppCA_semFwdHookAtomicC_f8ChalNat (idA idB : IdentityKey) (capTag : SMTag → ℕ)
    (L qep B_cap T Kc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr AOps Γ (fwdHookInpT ℓ Pt))
    {ρ : Env Γ} {out : (recvOutT ℓ Pt).denote}
    (hxInv : ∀ x, SuppE FTbl inpE ρ x → F8ChalNatBase qep x.1.1 ∧ ∀ c, x.2.2.2.2.2.2.2.1 = some c → x.2.2.2.2.2.2.2.2.1.1 < 2 ^ 60)
    (hv : SuppCA FTbl (FQ capTag) (semFwdHookAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L qep B_cap T Kc inpE) ρ out) :
    F8ChalNatBase qep out.2.1 := by
  obtain ⟨x, hx, vhon?, hhonEq, hopt⟩ := hv
  have hvhonEq : vhon? = x.2.2.2.2.2.2.2.1 := by
    obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hx0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hhonEq; cases hx0; rfl
  obtain ⟨hBaseX, hC'X⟩ := hxInv x hx
  cases vhon? with
  | none =>
      exact suppCA_semFwdAnswerAtomicC_f8ChalNat idA idB capTag L qep T (fwhToAnsInp .v0)
        (fun _ h => by obtain ⟨_, _, ⟨_, hp0, rfl⟩, _, rfl⟩ := h; cases hp0; exact hBaseX) hopt
  | some hc =>
      have hc'60 := hC'X hc hvhonEq.symm
      obtain ⟨vb, _, hbr⟩ := hopt; cases vb
      · exact suppCA_semFwdAnswerAtomicC_f8ChalNat idA idB capTag L qep T (fwhToAnsInp .v1)
          (fun _ h => by obtain ⟨_, _, ⟨_, hp0, rfl⟩, _, rfl⟩ := h; cases hp0; exact hBaseX) hbr
      · obtain ⟨vcks?, hcks, _, hcksOptEq, hcase⟩ := hbr; cases hcksOptEq
        cases vcks? with
        | none => obtain ⟨_, _, _, ⟨_, hp0, rfl⟩, rfl⟩ := hcase; cases hp0; exact hBaseX
        | some r? =>
            obtain ⟨xr, hxr, vr?, hrEq, hoptR⟩ := hcase
            have hvrEq : vr? = xr.2.2.2.2.2.2.2 := by
              obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hx0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hrEq; cases hx0; rfl
            obtain ⟨_, _, ⟨_, hpSC, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, hrOptEq, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxr
            cases hpSC; cases hrOptEq
            cases vr? with
            | none => obtain ⟨_, _, _, ⟨_, hp1, rfl⟩, rfl⟩ := hoptR; cases hp1; exact hBaseX
            | some r =>
                have hr60 : r.1 < 2 ^ 60 := by
                  subst hvrEq
                  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hpC', rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hle⟩ :=
                    suppCA_evalCKSAtomicC_epoch_le FTbl (FQ capTag) idA idB L B_cap T Kc _ hcks
                  cases hpC'; exact Nat.lt_of_le_of_lt hle hc'60
                obtain ⟨vdl?, _, _, hdlEq, hdl⟩ := hoptR; cases hdlEq
                cases vdl? with
                | none => obtain ⟨_, _, _, ⟨_, hp1, rfl⟩, rfl⟩ := hdl; cases hp1; exact hBaseX
                | some vrr =>
                    obtain ⟨_, hsumEq, hsum⟩ := hdl; cases hsumEq
                    cases vrr with
                    | inl _ => obtain ⟨_, _, _, ⟨_, hp1, rfl⟩, rfl⟩ := hsum; cases hp1; exact hBaseX
                    | inr _ =>
                        obtain ⟨accOut, hacc, hret⟩ := hsum
                        have hBaseAcc : F8ChalNatBase qep accOut.2 :=
                          suppCA_onAcceptPureAtomicC_f8ChalNat capTag L qep _ hacc fun _ hy => by
                            obtain ⟨_, _, ⟨_, ⟨_, hpB, rfl⟩, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, ⟨_, hpT, rfl⟩, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
                            cases hpB; cases hpT; exact ⟨hBaseX, hr60⟩
                        obtain ⟨_, _, _, ⟨_, _, ⟨_, hpOut, rfl⟩, _, rfl⟩, rfl⟩ := hret; cases hpOut; exact hBaseAcc

private theorem suppCA_recvNewOfFwdC_f8ChalNat (capTag : SMTag → ℕ) {qep : ℕ}
    (fwdHookC : Comp AOps (fig8SmIface ℓ Pt) [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt))
    (hfwd : ∀ (y : (fwdHookInpT ℓ Pt).denote) (out : (recvOutT ℓ Pt).denote), F8ChalNatBase qep y.1.1 →
      (∀ c, y.2.2.2.2.2.2.2.1 = some c → c.1.1 < 2 ^ 60 ∧ y.2.2.2.2.2.2.2.2.1.1 < 2 ^ 60) →
      SuppCA FTbl (FQ capTag) fwdHookC (.cons y .nil) out → F8ChalNatBase qep out.2.1)
    (inp : (recvNewInpT ℓ Pt).denote) (out : (recvOutT ℓ Pt).denote) (hBase : F8ChalNatBase qep inp.1.1)
    (hHon : ∀ c, inp.2.2.2.2.2 = some c → c.1.1 < 2 ^ 60)
    (hv : SuppCA FTbl (FQ capTag) (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) fwdHookC) (.cons inp .nil) out) :
    F8ChalNatBase qep out.2.1 := by
  obtain ⟨ver, _, her⟩ := hv; cases ver
  · obtain ⟨sCAmb, hsCAmb, vrng, _, hrng⟩ := her
    have hBaseAmb : F8ChalNatBase qep sCAmb.1 := by
      obtain ⟨_, ⟨s0, _, ⟨_, hp, rfl⟩, _, rfl⟩, vc, _, hbr⟩ := hsCAmb; cases hp
      cases vc
      · obtain ⟨_, hp1, rfl⟩ := hbr; cases hp1; exact hBase
      · obtain ⟨b, hb, hbEq⟩ := suppE_scSetBase FTbl hbr
        obtain ⟨_, ⟨_, ⟨_, hp1, rfl⟩, rfl⟩, hm, hh, hc⟩ := suppE_ssSetAmb FTbl hb; cases hp1; rw [hbEq]
        exact ⟨hm ▸ hBase.1, hm ▸ hBase.2.1, hc ▸ hBase.2.2.1, hc ▸ hBase.2.2.2.1, hh ▸ hBase.2.2.2.2⟩
    cases vrng
    · obtain ⟨vt?, _, ht?⟩ := hrng; cases vt? with
      | none => obtain ⟨_, _, _, hsOut, rfl⟩ := ht?; cases hsOut; exact hBaseAmb
      | some t0 =>
          let ρ₂ := Env.cons (t := PtT (ℓ := ℓ) (Pt := Pt)) t0 (.cons sCAmb (.cons inp .nil))
          obtain ⟨vep, _, hep⟩ := ht?; cases vep
          · obtain ⟨y, hy, hcall⟩ := suppCA_callSub1C FTbl (FQ capTag) fwdHookC _ hep
            obtain ⟨_, _, hysC, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨yHon, yC', hyHon, hyC', rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
            cases hysC; refine hfwd _ out hBaseAmb (fun c hc => ?_) hcall
            dsimp only at hc; subst hc
            obtain ⟨vev1, hvev1, hbrHon⟩ := hyHon
            have hvev1Eq := suppE_eq_eval_of_qFree FTbl _ ρ₂ rfl hvev1
            cases vev1
            · have hcInp : some c = inp.2.2.2.2.2 := by
                obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq⟩ := hbrHon; cases hp; exact hEq
              have hc60 : c.1.1 < 2 ^ 60 := hHon c hcInp.symm
              let ep1E : Expr AOps [PtT (ℓ := ℓ) (Pt := Pt), simFullT ℓ Pt, recvNewInpT ℓ Pt] .nat :=
                Expr.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)
              have hep1Lt : ep1E.eval ρ₂ < 2 ^ 60 := by
                have hv2 : (Expr.v2 (O := AOps)).eval ρ₂ = inp := rfl
                dsimp only [recvNewEvictedE, eLet, ep1E, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hvev1Eq ⊢
                rw [hv2, ← hcInp] at hvev1Eq
                have notDec : ∀ {p : Prop} [Decidable p], false = !decide p → p := fun {p} _ h => by
                  cases hp : decide p <;> [rw [hp] at h; exact of_decide_eq_true hp]; cases h
                exact (notDec hvev1Eq) ▸ hc60
              refine ⟨hc60, ?_⟩
              obtain ⟨vev2, _, hbrC'⟩ := hyC'; cases vev2
              · obtain ⟨_, ⟨vhonMk, _, hvhonMk, ⟨_, _, ⟨vep1Mk, _, hvep1Mk, _, rfl⟩, _, rfl⟩, rfl⟩, _, ⟨_, hpOpt, rfl⟩, hoptMk⟩ := hbrC'
                cases hpOpt
                have hvhonMkEq : vhonMk = inp.2.2.2.2.2 := by
                  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq⟩ := hvhonMk; cases hp; exact hEq
                rw [hvhonMkEq, ← hcInp] at hoptMk
                obtain ⟨vsalt, _, hbrSalt⟩ := hoptMk; cases vsalt
                · obtain ⟨_, rfl, rfl⟩ := hbrSalt; dsimp only [Env.get]
                  rw [suppE_eq_eval_of_qFree FTbl ep1E ρ₂ rfl hvep1Mk]; exact hep1Lt
                · cases hbrSalt; exact hc60
              · obtain ⟨_, _, ⟨_, _, hvep1, _, rfl⟩, _, rfl⟩ := hbrC'; dsimp only
                rw [suppE_eq_eval_of_qFree FTbl ep1E ρ₂ rfl hvep1]; exact hep1Lt
            · cases hbrHon
          · obtain ⟨_, _, _, hsOut, rfl⟩ := hep; cases hsOut; exact hBaseAmb
    · obtain ⟨_, _, _, hsOut, rfl⟩ := hrng; cases hsOut; exact hBaseAmb
  · obtain ⟨_, _, _, ⟨_, hp, rfl⟩, rfl⟩ := her; cases hp; exact hBase

/-- **Unconditional `#51` `f8RecvHookC` preservation (`F8ChalNatBase (min qep (q + 4))`).** -/
theorem f8ChalNat_recvArm {n qep q : ℕ}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra (F8ChalNatInv (min qep (q + 4))) s →
      ∀ (x : (recvHookInpT ℓ Pt).denote) v, x.1 = s.1 →
      SuppCA (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
        (F8Qa C K Dh encPt encT decT lam w (fig8AnsCap ℓ q n) fig8CapNat)
        (f8RecvHookC (ℓ := ℓ) C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)
        (.cons x .nil) v →
      F8ChalNatBase (min qep (q + 4)) v.2.1 := by
  intro idA idB _ s _ _ hEx x v hxEq hv
  have hBase : F8ChalNatBase (min qep (q + 4)) x.1.1 := hxEq ▸ hEx.2
  let qep' := min qep (q + 4)
  let tbl := sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
  let Qa := F8Qa (ℓ := ℓ) C K Dh encPt encT decT lam w (fig8AnsCap ℓ q n) fig8CapNat
  obtain ⟨vref, _, href⟩ := hv; cases vref
  · obtain ⟨vp?, _, _, hvp0, hparse⟩ := href; cases hvp0
    cases vp? with
    | none => obtain ⟨_, _, _, ⟨_, hpSC, rfl⟩, rfl⟩ := hparse; cases hpSC; exact hBase
    | some _ =>
        obtain ⟨vhon?, hhon, vci?, _, hci⟩ := hparse
        have hHon60 : ∀ hc, vhon? = some hc → CtNatLt60 hc := by
          rintro hc rfl
          refine suppE_honestLookupE_lt60 q _ _ _ (fun _ h => ?_) hhon
          obtain ⟨_, hpSC, rfl⟩ := h; cases hpSC; exact hBase.2.2.2.2
        cases vci? with
        | none =>
            obtain ⟨y, hy, hcall⟩ := suppCA_callSub1C tbl Qa _ _ hci
            obtain ⟨_, _, ⟨_, hpSC, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, hhon0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
            cases hpSC; cases hhon0
            refine suppCA_recvNewOfFwdC_f8ChalNat (fig8AnsCap ℓ q n) _ (fun y' out hyBase hyC' hySupp => ?_) _ v hBase
              (fun hc hhc => (hHon60 hc hhc).1) hcall
            exact suppCA_semFwdHookAtomicC_f8ChalNat idA idB (fig8AnsCap ℓ q n) q qep' (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0
              (fun _ hz => by subst hz; exact ⟨hyBase, fun c hc => (hyC' c hc).2⟩) hySupp
        | some _ =>
            obtain ⟨y, hy, hcall⟩ := suppCA_callSub1C tbl Qa _ _ hci
            obtain ⟨_, _, ⟨_, hpSC, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, hhon0, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
            cases hpSC; cases hhon0
            obtain ⟨_, hys, vrej, _, hbr⟩ := hcall; subst hys; cases vrej
            · refine suppCA_semFwdHookAtomicC_f8ChalNat idA idB (fig8AnsCap ℓ q n) q qep' (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) _ (fun _ hy' => ?_) hbr
              obtain ⟨_, _, ⟨_, hpSC, rfl⟩, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, hmkC, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy'
              cases hpSC
              refine ⟨hBase, fun _ _ => suppE_mkCE_epoch_lt60 _ _ _ _ ?_ ?_ hmkC⟩
              · intro _ h hc hhc; obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hpH, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; cases hpH; exact (hHon60 hc hhc).1
              · intro _ h; obtain ⟨_, ⟨_, hg, rfl⟩, rfl⟩ := h
                exact suppE_getChainDE_epoch_lt60 (qep := qep') tbl _ _ _ (fun _ hb => by obtain ⟨_, ⟨_, hpB, rfl⟩, rfl⟩ := hb; cases hpB; exact hBase) hg
            · obtain ⟨_, _, _, ⟨_, hpSC, rfl⟩, rfl⟩ := hbr; cases hpSC; exact hBase
  · obtain ⟨_, _, _, ⟨_, hpSC, rfl⟩, rfl⟩ := href; cases hpSC; exact hBase

end RecvArm

end Computational.Proofs.WordRAM.Session.F8ChalNatInvRecv
