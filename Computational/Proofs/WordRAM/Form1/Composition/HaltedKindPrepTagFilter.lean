/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`stepCtx`, `activeT`, `prepE`, `topE` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`RecvTailCtLe`, `RAMWordWindow` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Receive-tail ciphertext preservation across `prep` (`HaltedKindPrepTagFilter`, `#67` H7)

Untrusted, proof-side only (`std3` axioms).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepTagFilter

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget SessionId Setup)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes bhDecodePreKeyMsgE)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Costed (boolToParty e2eSig smQT smQenc)
open _root_.ReductionDsl (Env Expr Ty atomicSig)
open Computational.Proofs.E2E.Dsl.ClampsLossless (e2eDecodePreKeyMsg_inner_take)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmCtxTy prepLocalSmE2EE
  prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (smRecvTailTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (bhFilterLocalSmQuery
  e2eDecodePreKeyMsg_eq_bhDecodePreKeyMsgE eval_filterLocalSmQueryVal)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy smQdec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftTy_denote_eq
  liftVal liftVal_heq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (RecvTailCtLe)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO activeT nInstOf prepE
  stOps stepCtx topE topT)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

/-! ## §1. Inversion & filter contraction -/

private theorem ite_inv {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {c : Expr O Γ .bool} {a b : Expr O Γ t}
    {ρ : Env Γ} {v : t.denote} (h : (Expr.ite c a b).eval ρ = v) :
    a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  split_ifs at h <;> [exact Or.inl h; exact Or.inr h]

private theorem caseOpt_inv {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)} {o : Expr O Γ (.opt t)} {n : Expr O Γ u}
    {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote} (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => exact Or.inl (by simpa only [Expr.eval, ho] using h)
  | some y => exact Or.inr ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private theorem aEnc_inner_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {Wc : ℕ} {c : Bytes} {m}
    (h : bhDecodePreKeyMsgE c = some m) (hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Wc) :
    (aEnc ℓ Pt (.bytes 32) m.inner).length ≤ Wc := by
  rw [← e2eDecodePreKeyMsg_eq_bhDecodePreKeyMsgE] at h
  have hle : m.inner.length ≤ c.length := by rw [← e2eDecodePreKeyMsg_inner_take h]; exact List.length_take_le _ _
  rw [aEnc_bytes_length ℓ Pt 32 c] at hc; rw [aEnc_bytes_length ℓ Pt 32 m.inner]; omega

private def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote := cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem prepLocalSmE2EE_eval_inr_filter {S : Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem} {Pt : Type}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (qStart nCorr nPrins : ℕ) (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inr p) :
    ∃ (bob : Bool) (sid : SessionId S) (hdr : SignalPqxdh.HandshakeHdr),
      (bhFilterLocalSmQuery (S := S) bob sid hdr
        (smQdec (St := GhostState Bytes) x.2.2)).map (smQenc (ℓ := ℓ)) = some p.2.1 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, hfq, h⟩; · exact (Sum.inl_ne_inr h).elim
  obtain rfl := Sum.inr.inj h; rw [eval_filterLocalSmQueryVal] at hfq; exact ⟨_, _, _, hfq⟩

private theorem ite_some_eq {α : Type} {p : Prop} [Decidable p] {x y : α}
    (h : (if p then some x else none) = some y) : x = y := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte, Option.some.injEq] at h
  · exact h
  · cases h

private theorem ite_none_some_eq {α : Type} {p : Prop} [Decidable p] {x y : α}
    (h : (if p then none else some x) = some y) : x = y := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte, Option.some.injEq] at h
  · cases h
  · exact h

private theorem bhFilterLocalSmQuery_recvTail_ctLe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (bob : Bool) (sid : SessionId S) (hdr) (q0 qf : (smQT (ℓ := ℓ)).denote)
    (hfq : (bhFilterLocalSmQuery bob sid hdr
      (smQdec (St := GhostState Bytes) q0)).map (smQenc (ℓ := ℓ)) = some qf) (Wc : ℕ)
    (h0 : ∀ tail0, liftVal (Pt := Pt) q0 = .inr (.inr tail0) → RecvTailCtLe ℓ Pt Wc tail0)
    (tail : (smRecvTailTy ℓ Pt).denote) (ht : liftVal (Pt := Pt) qf = .inr (.inr tail)) :
    RecvTailCtLe ℓ Pt Wc tail := by
  obtain ⟨sq', hfil, rfl⟩ := Option.map_eq_some_iff.1 hfq
  rcases q0 with ⟨b0, m, r⟩ | ⟨b0, m0, m1, r⟩ | ⟨b0, c⟩ | ⟨b0, c⟩ | b0
  · injection hfil with hsq; subst hsq; cases ht
  · injection hfil with hsq; subst hsq; cases ht
  · have hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Wc := h0 (.inl (b0, c)) rfl
    dsimp only [smQdec] at hfil
    cases hp : boolToParty b0 <;> rw [hp] at hfil
    · dsimp only [bhFilterLocalSmQuery] at hfil
      obtain rfl := ite_none_some_eq hfil
      obtain rfl := Sum.inr.inj (Sum.inr.inj ht); exact hc
    · cases bob
      · dsimp only [bhFilterLocalSmQuery, Bool.not_false, ↓reduceIte] at hfil
        cases hdec : bhDecodePreKeyMsgE c with
        | none => rw [hdec] at hfil; cases hfil
        | some m =>
          rw [hdec] at hfil; dsimp only at hfil
          obtain rfl := ite_some_eq hfil
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht); exact aEnc_inner_le hdec hc
      · dsimp only [bhFilterLocalSmQuery, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfil
        cases hdec : bhDecodePreKeyMsgE c with
        | none =>
          rw [hdec] at hfil; injection hfil with hsq; subst hsq
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht); exact hc
        | some m =>
          rw [hdec] at hfil; dsimp only at hfil
          obtain rfl := ite_some_eq hfil
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht); exact aEnc_inner_le hdec hc
  · have hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Wc := h0 (.inr (.inl (b0, c))) rfl
    dsimp only [smQdec] at hfil
    cases hp : boolToParty b0 <;> rw [hp] at hfil
    · dsimp only [bhFilterLocalSmQuery] at hfil
      obtain rfl := ite_none_some_eq hfil
      obtain rfl := Sum.inr.inj (Sum.inr.inj ht); exact hc
    · cases bob
      · dsimp only [bhFilterLocalSmQuery, Bool.not_false, ↓reduceIte] at hfil; cases hfil
      · dsimp only [bhFilterLocalSmQuery, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfil
        cases hdec : bhDecodePreKeyMsgE c with
        | none =>
          rw [hdec] at hfil; injection hfil with hsq; subst hsq
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht); exact hc
        | some m =>
          rw [hdec] at hfil; dsimp only at hfil
          obtain rfl := ite_some_eq hfil
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht); exact aEnc_inner_le hdec hc
  · injection hfil with hsq; subst hsq; obtain rfl := Sum.inr.inj (Sum.inr.inj ht); exact trivial

/-! ## §2. Exported lifted `prepE` theorem -/

theorem tag_recvTailCtLe_of_prep_inr {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt : ℕ)
    (ρ : Env (stepCtx S ℓ Pt Γ')) (act : (activeT S ℓ Pt).denote)
    (h : (prepE (MP := MP) Γ' b qSt).eval (.cons ((topE (MP := MP) Γ').eval ρ) ρ) = .inr act)
    (Wc : ℕ)
    (h0 : ∀ tail0, (ρ.get .zero).2 = .inr (.inr tail0) → RecvTailCtLe ℓ Pt Wc tail0) :
    ∀ tail, act.2.1 = .inr (.inr tail) → RecvTailCtLe ℓ Pt Wc tail := by
  let ρ1 : Env (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') := .cons ((topE (MP := MP) Γ').eval ρ) ρ
  let argE : Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ')
      (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) := .pair (.fst (.fst .v0)) (.snd .v0)
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ1)
  change ((stOps ℓ MP).appLiftE
      (prepLocalSmE2EE (S := S) (nInstOf S b qSt) b.q_total b.q_total) argE).eval ρ1 = .inr act at h
  rw [(stOps ℓ MP).appLiftE_eval _ argE ρ1 (unliftVal (argE.eval ρ1)) hx.symm] at h
  have hq0 : (liftVal (Pt := Pt) (unliftVal (Pt := Pt) (argE.eval ρ1))).2.2 = (ρ.get .zero).2 :=
    congrArg (fun z => z.2.2) hx
  generalize unliftVal (Pt := Pt) (argE.eval ρ1) = x at h hq0
  obtain ⟨xs, xi, q0⟩ := x
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (nInstOf S b qSt) b.q_total b.q_total).eval
      (.cons (xs, (xi, q0)) .nil) with
  | inl _ => rw [hr] at h; cases h
  | inr p =>
    rw [hr] at h; obtain rfl := Sum.inr.inj h; obtain ⟨pg, qf, pctx⟩ := p
    obtain ⟨bob, sid, hdr, hfq⟩ := prepLocalSmE2EE_eval_inr_filter _ _ _ (xs, (xi, q0)) (pg, (qf, pctx)) hr
    exact fun tail ht => bhFilterLocalSmQuery_recvTail_ctLe bob sid hdr q0 qf hfq Wc
      (fun tail0 ht0 => h0 tail0 (hq0.symm.trans ht0)) tail ht

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepTagFilter
