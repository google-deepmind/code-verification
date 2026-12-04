/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGTac  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLeF8Recv  -- proof-setup: allow-public-import

/-!
# `G`-invariant certificates for the #51 (`simFig8`) halted init/step (`OuterDFSimHonestSerF8OKC`, #22)

Untrusted, proofs only. Instantiates the `OuterDFSimHonestSerGInv` engine at `H22`/`P22` on
`simHaltedT` states (where `G` is `HonestSerLeF8`), and proves the checker certificates for
`simFig8HaltedInitC`, the Send arm, and the dispatch (given certificates for the Corr/Recv arms).
-/

public section

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8OKC

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp Env Expr Ops Sig Ty Var Iface smQT fig8SmIface atomicSig
  atomicSessionOps)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE SuppC suppE_eq_eval_of_qFree)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedSendHookC simFig8HaltedStepSendC simHaltedStepDispatchC
  simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT simFullT simMirT)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLe HonestSerLeBase
  HonestSerLeF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGInv (G GEnv G_list_cons G_of_noH
  OKC OKE SemOKE eval_G_of_qFree hAt_of_ne oke_of_sem semOKE_of_qFree suppE_G)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGTac (ne_of_tyEqB noHB noH_of_noHB
  okc_bind' okc_caseOpt' okc_caseSum' okc_ite' okc_of_noHB okc_renameM okc_ret' oke_appendL'
  oke_caseOpt' oke_caseSum' oke_fst' oke_inl' oke_inr' oke_ite' oke_letE' oke_none' oke_of_noHB
  oke_pair' oke_snd' oke_some' oke_var')
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLeF8Recv (simFig8StepCorrC_okc
  simFig8RecvHookC_okc)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (recvOutT recvHookInpT)
open _root_.ReductionDsl (GhostStT smRT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet sOpPure scMk ssMk)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp)
open _root_.ReductionDsl (AtomicPureOp PlainT U32 fig8CtT)

set_option autoImplicit false

/-! ## `G` on `simHaltedT` -/

section Conv

variable {ℓ : ℕ} {Pt : Type}

/-- Distinguished honest-entry type. -/
abbrev H22 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
    (_root_.ReductionDsl.fig8CtT (ℓ := ℓ) (Pt := Pt))

/-- Honest-entry predicate. -/
@[expose] def P22 : (H22 ℓ Pt).denote → Prop := fun wc => wc.2.2.2.1.1.length ≤ wc.1.length

theorem G_of_noHB' {t : Ty (atomicSig ℓ Pt)} (v : t.denote) (h : noHB (H22 ℓ Pt) t = true) :
    G (H22 ℓ Pt) P22 t v :=
  G_of_noH v (noH_of_noHB _ t h)

theorem G_H22_of {x : (H22 ℓ Pt).denote} (h : P22 x) : G (H22 ℓ Pt) P22 (H22 ℓ Pt) x :=
  ⟨fun _ => h, G_of_noHB' _ (by rfl), G_of_noHB' _ (by rfl)⟩

theorem G_honest_of {l : (Ty.list (H22 ℓ Pt)).denote} (h : HonestSerLe l) :
    G (H22 ℓ Pt) P22 (.list (H22 ℓ Pt)) l :=
  ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)), fun x hx => G_H22_of (h x hx)⟩

theorem honest_of_G {l : (Ty.list (H22 ℓ Pt)).denote}
    (h : G (H22 ℓ Pt) P22 (.list (H22 ℓ Pt)) l) : HonestSerLe l :=
  fun x hx => (h.2 x hx).1 rfl

theorem G_simBase_of {b : (simBaseT ℓ Pt).denote} (h : HonestSerLeBase b) : G (H22 ℓ Pt) P22 (simBaseT ℓ Pt) b :=
  ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_of_noHB' _ (by rfl),
    hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_of_noHB' _ (by rfl),
    hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_of_noHB' _ (by rfl),
    hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_of_noHB' _ (by rfl),
    hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_honest_of h, G_of_noHB' _ (by rfl)⟩

theorem honestBase_of_G {b : (simBaseT ℓ Pt).denote}
    (h : G (H22 ℓ Pt) P22 (simBaseT ℓ Pt) b) : HonestSerLeBase b :=
  honest_of_G h.2.2.2.2.2.2.2.2.2.1

theorem G_simHalted_of {s : (simHaltedT ℓ Pt).denote} (h : HonestSerLeF8 s) :
    G (H22 ℓ Pt) P22 (simHaltedT ℓ Pt) s :=
  ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)), ⟨hAt_of_ne _ (ne_of_tyEqB (by rfl)), G_simBase_of h, G_of_noHB' _ (by rfl)⟩,
    G_of_noHB' _ (by rfl)⟩

theorem honestF8_of_G {s : (simHaltedT ℓ Pt).denote}
    (h : G (H22 ℓ Pt) P22 (simHaltedT ℓ Pt) s) : HonestSerLeF8 s :=
  honestBase_of_G h.2.1.2.1

end Conv

/-! ## Relational semantic escape (env predicate threaded through `letE`/`pair`) -/

section Rel

variable {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
  (H₀ : Ty S₀) (P₀ : H₀.denote → Prop)

/-- `SemOKE` restricted to environments satisfying `R`. -/
@[expose] def SemOKER {Γ : List (Ty S₀)} {t : Ty S₀} (R : Env Γ → Prop) (e : Expr O Γ t) : Prop :=
  ∀ (ρ : Env Γ) (v : t.denote), GEnv H₀ P₀ ρ → R ρ → SuppE tbl e ρ v → G H₀ P₀ t v

variable {tbl H₀ P₀}

theorem semOKER_of_oke {Γ : List (Ty S₀)} {t : Ty S₀} {R : Env Γ → Prop} {e : Expr O Γ t}
    (h : OKE H₀ P₀ tbl e) : SemOKER tbl H₀ P₀ R e :=
  fun ρ v hρ _ hv => suppE_G tbl e ρ v h hρ hv

theorem semOKER_pair {Γ : List (Ty S₀)} {t u : Ty S₀} {R : Env Γ → Prop} {a : Expr O Γ t}
    {b : Expr O Γ u} (hne : Ty.prod t u ≠ H₀) (ha : SemOKER tbl H₀ P₀ R a)
    (hb : SemOKER tbl H₀ P₀ R b) : SemOKER tbl H₀ P₀ R (.pair a b) := by
  intro ρ v hρ hR hv
  obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
  exact ⟨hAt_of_ne _ hne, ha ρ va hρ hR hva, hb ρ vb hρ hR hvb⟩

theorem semOKER_letE {Γ : List (Ty S₀)} {t u : Ty S₀} {R : Env Γ → Prop}
    (R' : Env (t :: Γ) → Prop) {a : Expr O Γ t} {b : Expr O (t :: Γ) u} (ha : SemOKER tbl H₀ P₀ R a)
    (hR : ∀ (ρ : Env Γ) (x : t.denote), GEnv H₀ P₀ ρ → R ρ → SuppE tbl a ρ x → R' (.cons x ρ))
    (hb : SemOKER tbl H₀ P₀ R' b) : SemOKER tbl H₀ P₀ R (.letE a b) := by
  intro ρ v hρ hRρ hv
  obtain ⟨va, hva, hvb⟩ := hv
  exact hb (.cons va ρ) v (show GEnv H₀ P₀ (.cons va ρ) from ⟨ha ρ va hρ hRρ hva, hρ⟩) (hR ρ va hρ hRρ hva) hvb

theorem semOKE_of_semOKER {Γ : List (Ty S₀)} {t : Ty S₀} {e : Expr O Γ t}
    (h : SemOKER tbl H₀ P₀ (fun _ => True) e) : SemOKE H₀ P₀ tbl e :=
  fun ρ v hρ hv => h ρ v hρ trivial hv

end Rel

section Esc

variable {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} {tbl : OpQTbl O T'}
  {H₀ : Ty S₀} {P₀ : H₀.denote → Prop} {Γ : List (Ty S₀)}

theorem oke_nil' {t : Ty S₀} (h : Ty.list t ≠ H₀) : OKE H₀ P₀ tbl (Expr.nil : Expr O Γ (.list t)) :=
  oke_of_sem tbl _ (semOKE_of_qFree tbl _ rfl fun _ _ =>
    ⟨hAt_of_ne _ h, fun _ hx => by simp [Expr.eval] at hx⟩)

end Esc

/-! ## `gok8`: `gok` with `rfl` side conditions (types carry free `ℓ`/`Pt`) -/

/-- One structural step for `OKE`/`OKC` goals (side conditions by `rfl`). -/
syntax "gok8_step" : tactic

/-- Structural descent for `OKE`/`OKC` goals; leaves goals it cannot discharge. -/
syntax "gok8" : tactic

macro_rules
  | `(tactic| gok8) => `(tactic| repeat' gok8_step)

macro_rules
  | `(tactic| gok8_step) => `(tactic| first
      | (apply ne_of_tyEqB; rfl)
      | (apply oke_of_noHB; rfl)
      | (apply okc_of_noHB; rfl)
      | exact oke_var' _
      | assumption
      | apply okc_renameM
      | apply okc_ret'
      | apply okc_bind'
      | apply okc_ite'
      | apply okc_caseOpt'
      | apply okc_caseSum'
      | apply oke_fst'
      | apply oke_snd'
      | apply oke_pair'
      | apply oke_inl'
      | apply oke_inr'
      | apply oke_some'
      | apply oke_none'
      | apply oke_nil'
      | apply oke_letE'
      | apply oke_ite'
      | apply oke_caseOpt'
      | apply oke_caseSum'
      | apply oke_appendL')

/-! ## Escapes for the empty list and the honest prepend -/


section Prepend

variable {ℓ : ℕ} {Pt : Type} {ι' : Type} {T' : OracleSpec ι'}

/-- Relational escape for an honest prepend `x :: l`: the head satisfies `P22` by `R`. -/
theorem semOKER_cons_H22 {O : Ops (atomicSig ℓ Pt)} {tbl : OpQTbl O T'}
    {Γ : List (Ty (atomicSig ℓ Pt))} {R : Env Γ → Prop} (a : Expr O Γ (H22 ℓ Pt))
    (l : Expr O Γ (.list (H22 ℓ Pt))) (hqa : qFree tbl a = true) (hql : qFree tbl l = true)
    (hR : ∀ ρ, R ρ → P22 (a.eval ρ)) (hl : OKE (H22 ℓ Pt) P22 tbl l) :
    SemOKER tbl (H22 ℓ Pt) P22 R (.cons a l) := by
  intro ρ v hρ hRρ hv
  have hq : qFree tbl (Expr.cons a l) = true := by simp [qFree, hqa, hql]
  rw [suppE_eq_eval_of_qFree tbl _ ρ hq hv]
  exact G_list_cons (ne_of_tyEqB (by rfl)) (G_H22_of (hR ρ hRρ)) (eval_G_of_qFree tbl l ρ hl hql hρ)

end Prepend

/-! ## The post-send state update -/

section PostSend

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {ι' : Type} {T' : OracleSpec ι'}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Pure operations are untabled. -/
@[expose] def PureUntabled (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') : Prop :=
  ∀ o : AtomicPureOp, tbl (Sum.inl (Sum.inl (Sum.inl (Sum.inl o)))) = none

theorem qFree_toWireAtomicE {tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T'}
    (hp : PureUntabled tbl) {Γ : List (Ty (atomicSig ℓ Pt))}
    (cE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hc : qFree tbl cE = true) :
    qFree tbl (toWireAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) cE) = true := by
  simp [toWireAtomicE, eLet, sOpPure, sessPureOp, qFree, Expr.v0, hc, hp _]

theorem toWireAtomicE_len_ge {Γ : List (Ty (atomicSig ℓ Pt))}
    (cE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) : (cE.eval ρ).2.2.1.1.length ≤ ((toWireAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) cE).eval ρ).length := by
  simp [toWireAtomicE, eLet, Expr.eval, Expr.v0, AtomicPureOp.eval]
  exact List.IsPrefix.length_le (List.prefix_append _ _)

theorem wire_len_of_suppE
    {tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T'} (hp : PureUntabled tbl)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (cE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hc : qFree tbl cE = true) (ρ : Env Γ) (x : List (BitVec 8))
    (hx : SuppE tbl (toWireAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) cE) ρ x) :
    (cE.eval ρ).2.2.1.1.length ≤ x.length := by
  rw [suppE_eq_eval_of_qFree tbl _ ρ (qFree_toWireAtomicE hp cE hc) hx]
  exact toWireAtomicE_len_ge cE ρ

theorem oke_scPostSendAtomicE
    {tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T'} (hp : PureUntabled tbl)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    {sCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simFullT ℓ Pt)}
    {s1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simMirT ℓ Pt)}
    {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {m0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PlainT}
    {chBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {pq'E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (_root_.ReductionDsl.B 32)}
    {pnE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ U32}
    {cVE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    (h1 : OKE (H22 ℓ Pt) P22 tbl sCE) (_h2 : OKE (H22 ℓ Pt) P22 tbl s1E)
    (_h3 : OKE (H22 ℓ Pt) P22 tbl qBE) (_h4 : OKE (H22 ℓ Pt) P22 tbl m0E)
    (_h5 : OKE (H22 ℓ Pt) P22 tbl chBE) (_h6 : OKE (H22 ℓ Pt) P22 tbl pq'E)
    (_h7 : OKE (H22 ℓ Pt) P22 tbl pnE) (_h8 : OKE (H22 ℓ Pt) P22 tbl cVE) :
    OKE (H22 ℓ Pt) P22 tbl (scPostSendAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB sCE s1E qBE m0E chBE pq'E pnE cVE) := by
  unfold scPostSendAtomicE eLet
  refine oke_letE' (by gok8) (oke_of_sem tbl _ (semOKE_of_semOKER ?_))
  refine semOKER_letE
    (R' := fun ρ => P22 ((Expr.pair .v0 (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))) :
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ (H22 ℓ Pt)).eval ρ))
    (semOKER_of_oke (oke_of_noHB _ (by rfl))) ?_ ?_
  · intro ρ x _ _ hx
    exact wire_len_of_suppE hp (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl ρ x hx
  refine semOKER_letE
    (R' := fun ρ => P22 ((Expr.pair .v1 (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))) :
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ (H22 ℓ Pt)).eval ρ))
    (semOKER_of_oke (oke_of_noHB _ (by rfl))) (fun _ _ _ h _ => h) ?_
  dsimp only
  unfold scMk ssMk
  repeat' (first
    | (apply ne_of_tyEqB; rfl)
    | apply semOKER_pair
    | (apply semOKER_cons_H22 _ _ rfl rfl (fun _ h => h); gok8)
    | (apply semOKER_of_oke; gok8))

end PostSend

/-- `gok8` plus the post-send escape (needs a `PureUntabled tbl` hypothesis in context). -/
syntax "gok8s" : tactic

macro_rules
  | `(tactic| gok8s) => `(tactic| repeat' (first
      | (apply oke_scPostSendAtomicE (by assumption))
      | gok8_step))

/-! ## Certificates for the #51 halted init, send, dispatch and raw step -/

section Cert

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ι' : Type}
  {T' : OracleSpec ι'}

omit [SampleableType Pt] in
theorem pureUntabled_sessTblL {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) : PureUntabled (sessTblL ℓ Pt W C K Dh encPt encT decT lam) :=
  fun _ => rfl

theorem simFig8HaltedInitC_okc (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') :
    OKC (H22 ℓ Pt) P22 tbl (simFig8HaltedInitC (ℓ := ℓ) C K Dh encPt encT decT lam) := by
  unfold simFig8HaltedInitC
  gok8

theorem simFig8HaltedStepSendC_okc (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') (hp : PureUntabled tbl) :
    OKC (H22 ℓ Pt) P22 tbl (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q) := by
  unfold simFig8HaltedStepSendC simFig8HaltedSendHookC
  gok8s

omit [SampleableType Pt] in
theorem simHaltedStepDispatchC_okc {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') (q : ℕ)
    {cSend : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I' [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt))}
    {cCorr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt))}
    {cRecv : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I' [recvHookInpT ℓ Pt] (recvOutT ℓ Pt)}
    (hS : OKC (H22 ℓ Pt) P22 tbl cSend) (hC : OKC (H22 ℓ Pt) P22 tbl cCorr) (hR : OKC (H22 ℓ Pt) P22 tbl cRecv) :
    OKC (H22 ℓ Pt) P22 tbl (simHaltedStepDispatchC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q cSend cCorr cRecv) := by
  unfold simHaltedStepDispatchC
  gok8

theorem simFig8HaltedRawStepC_okc (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') (hp : PureUntabled tbl) :
    OKC (H22 ℓ Pt) P22 tbl (simFig8HaltedRawStepC ℓ C K idA idB Dh encPt encT decT lam qep q) :=
  simHaltedStepDispatchC_okc tbl q
    (simFig8HaltedStepSendC_okc C K idA idB Dh encPt encT decT lam qep q tbl hp)
    (simFig8StepCorrC_okc P22 tbl idA idB q) (simFig8RecvHookC_okc P22 tbl idA idB qep q)

end Cert

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8OKC
