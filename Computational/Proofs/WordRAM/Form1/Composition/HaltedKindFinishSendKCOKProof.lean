/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`FinishSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK
-- proof-setup: allow-public-import (`NextCandKCOK`, `PostKemKEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase

/-!
# Skeleton proof of `FinishSendKCOK` (`HaltedKindFinishSendKCOKProof`, #67 Tr / Ch)

Untrusted. `finishHaltedSendBodyC` is a `caseOpt` / `bind` / `ite` skeleton around
`stepKemFailSendAtomicC` = `stepKemFailSendPairC` + a `ret ite`. All of its `ret`s are
wire-only (projections / pairs / literals, `exprWork = 0`, trivially fitting), except
`prependHonestWireAtomicE`, which has one `cons` (needs `Fits w (hw.length + 1)`, from the
`kindSessHShp` list cap `k`). The two non-trivial pieces are the premises `NextCandKCOK BCand`
and `PostKemKEOK BPost` (`HaltedKindFinishSendSlots`).

Result: `finishSend_kcok : FinishSendKCOK … Wct (finB BCand BPost)` for every `Wct`, with
`finB BCand BPost ℓ q _ = BCand ℓ q + BPost ℓ q` (the ct cap is not needed by the tail).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig atomicPureOps atomicE2EOps e2eKeyIndTargetIface BV512)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK KCOK.ite
  KCOK.caseOpt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.ret KCOK.bind
  KCOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindSessHShp KEOK.pair)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK (FinishPre
  FinishSendKCOK)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT e2eEmbed
  nextKemCandC stepPostKemSendE stepKemFailSendC stepKemFailSendPairC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (trInT candT NextCandKCOK
  PostKemKEOK trShpLoose)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh (trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC (pureE? pureE?_spec)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly noOpExpr
  exprFitsW_of_isWireOnly exprWork_of_noOpExpr)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (sendJoinedTy finishHaltedSendBodyC)

section Pure

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
  {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}

/-- `KEOK` of an op-free pure expression (`pureE?` succeeds, `noOpExpr`): work `0`, only the
fits obligation of the projected expression remains. -/
private theorem KEOK.noOp {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (e' : Expr (atomicPureOps ℓ Pt) Γ t) (he : pureE? e = some e') (hn : noOpExpr e' = true)
    {Q : Env Γ → t.denote → Prop} (B : ℕ)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e' ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  obtain ⟨hp, rfl⟩ := pureE?_spec e e' he
  exact Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure e hp hfits hq
    (fun ρ _ _ => by rw [exprWork_of_noOpExpr _ _ hn ρ]; exact Nat.zero_le _)

/-- `KEOK` of a wire-only pure expression: work `0`, fits trivially. -/
private theorem KEOK.wire {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (e' : Expr (atomicPureOps ℓ Pt) Γ t) (he : pureE? e = some e') (hw : isWireOnly e' = true)
    (hn : noOpExpr e' = true)
    {Q : Env Γ → t.denote → Prop} (B : ℕ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  KEOK.noOp e e' he hn B (fun ρ _ _ => exprFitsW_of_isWireOnly w _ e' hw ρ) hq

private theorem sessH_len {k : ℕ} (sh : (sessHTy ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) sh) : sh.2.length ≤ k := h.2.1

end Pure

section Eval

variable {S' : _root_.ReductionDsl.Sig} {O' : _root_.ReductionDsl.Ops S'}

private theorem eval_v1_env {Γ : List (Ty S')} {a b : Ty S'} (ρ : Env (a :: b :: Γ)) :
    (Expr.v1 (O := O')).eval ρ = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨y, _ | ⟨x, ρ⟩⟩; rfl

private theorem get2_env {Γ : List (Ty S')} {a b c : Ty S'} (ρ : Env (a :: b :: c :: Γ)) :
    ρ.get (.succ (.succ .zero)) = envHd (envTl (envTl ρ)) := by
  rcases ρ with _ | ⟨y, _ | ⟨x, _ | ⟨z, ρ⟩⟩⟩; rfl

end Eval

section Skeleton

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- Closed bound of the send tail: `BCand ℓ q + BPost ℓ q` (independent of the ct cap). -/
@[expose] def finB (BCand BPost : ℕ → ℕ → ℕ) (ℓ q _W : ℕ) : ℕ := BCand ℓ q + BPost ℓ q


/-- The `stepKemFailSendC` step for arbitrary argument expressions, from leaf certificates of the
three arguments plus the two slot premises at that context (no unfolding of the concrete
`finishHaltedSendBodyC` frame). -/
private theorem sendC_kcok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (q k : ℕ)
    (trE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (kemTrackT ℓ Pt))
    (qBE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (rqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ BV512)
    {BC BP : ℕ}
    (hTrE : KEOK S ℓ w cap MP hWin qc Q_dom P trE
      (fun _ v => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) v) 0)
    (hQB : KEOK S ℓ w cap MP hWin qc Q_dom P qBE (fun _ _ => True) 0)
    (hRQ : KEOK S ℓ w cap MP hWin qc Q_dom P rqE (fun _ _ => True) 0)
    (hC : ∀ P' : Env (trInT ℓ Pt :: Γ) → Prop,
      (∀ ρ, P' ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ).1) →
      KCOK S ℓ w cap MP hWin qc Q_dom P'
        (nextKemCandC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (I := e2eKeyIndTargetIface S ℓ Pt) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
        (fun _ _ => True) BC)
    (hPo : ∀ P' : Env (candT ℓ Pt :: trInT ℓ Pt :: Γ) → Prop,
      (∀ ρ, P' ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd (envTl ρ)).1) →
      KEOK S ℓ w cap MP hWin qc Q_dom P'
        (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
          (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0)
        (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧
          Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) BP) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (stepKemFailSendC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
        (I := e2eKeyIndTargetIface S ℓ Pt) trE qBE rqE)
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) (((0 + (0 + 0)) + (BC + BP)) + 0) := by
  unfold stepKemFailSendC stepKemFailSendPairC
  refine KCOK.bind (Qa := fun _ (y : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt) :
      Ty (atomicSig ℓ Pt)).denote) => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧
    Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) ?_ ?_
  · refine KCOK.bind (Qa := fun _ (x : (trInT ℓ Pt).denote) =>
        Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) x.1 ∧ (True ∧ True))
      (KCOK.ret (KEOK.pair hTrE (KEOK.pair hQB hRQ))) ?_
    refine KCOK.bind (Qa := fun _ _ => True) (hC _ (fun _ h => h.2.1)) ?_
    exact KCOK.ret (hPo _ (fun _ h => h.1.2.1))
  · refine KCOK.ret (KEOK.wire _ _ rfl rfl rfl 0 ?_)
    intro ρ hρ _
    rcases ρ with _ | ⟨y, ρ⟩
    obtain ⟨_, h1, h2⟩ := hρ
    dsimp only [Expr.eval]
    split
    · exact h2
    · exact h1

/-- **Skeleton of `FinishSendKCOK`.** -/
theorem finishSend_kcok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost) (Wct : ℕ → ℕ) :
    FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct (finB BCand BPost) := by
  intro k q hcap hk hq Δ P hP
  have hTr : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ).2.2.1.1 :=
    fun ρ h => (hP ρ h).1.2.1.1
  refine KCOK.conseq (B := 0 + (((0 + (BCand ℓ q + BPost ℓ q)) + 0) + (0 + 0))) ?_
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by simp [finB])
  unfold finishHaltedSendBodyC
  refine KCOK.caseOpt (Qe := fun _ _ => True) (Be := 0)
    (KEOK.wire _ _ rfl rfl rfl 0 (fun _ _ _ => trivial))
    (KCOK.ret (KEOK.wire _ _ rfl rfl rfl _ (fun _ _ _ => trivial))) ?_
  refine KCOK.bind (Qa := fun _ (y : (Ty.prod .bool (kemTrackT ℓ Pt) : Ty (atomicSig ℓ Pt)).denote) =>
    Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) ?_ ?_
  · refine sendC_kcok S ℓ Pt MP w hWin cap qc Q_dom q k _ _ _ ?_ ?_ ?_
      (hCand k q hℓ hcap hk hq _) (hPost k q hℓ hcap hk hq _)
    · refine KEOK.wire _ (.fst (.fst (.snd (.snd .v1)))) ?_ rfl rfl 0 ?_
      · simp only [Expr.v1, pureE?, Option.map_some]
      · intro ρ hρ _
        simp only [Expr.eval, eval_v1_env]
        exact hTr _ hρ.1
    · refine KEOK.wire _ (.snd (.snd (.snd .v1))) ?_ rfl rfl 0 (fun _ _ _ => trivial)
      simp only [Expr.v1, pureE?, Option.map_some]
    · refine KEOK.wire _ (.fst .v0) ?_ rfl rfl 0 (fun _ _ _ => trivial)
      simp only [Expr.v0, pureE?, Option.map_some]
  · refine KCOK.ite (Qb := fun _ _ => True) (Bb := 0) (Bbody := 0)
      (KEOK.wire _ _ rfl rfl rfl 0 (fun _ _ _ => trivial))
      (KCOK.ret (KEOK.wire _ _ rfl rfl rfl 0 (fun _ _ _ => trivial)))
      (KCOK.ret (KEOK.noOp _ _ rfl rfl 0 ?_ (fun _ _ _ => trivial)))
    intro ρ hρ _
    have hl := sessH_len _ (hP _ hρ.1.1.1).1.2.1
    simp only [exprFitsW, Expr.eval, get2_env, true_and, and_true]
    exact lt_of_le_of_lt ((Nat.succ_le_succ hl).trans (by omega : k + 1 ≤ q + k + 2 ^ 33)) hq

end Skeleton

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof
