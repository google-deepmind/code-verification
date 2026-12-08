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

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig atomicPureOps atomicE2EOps e2eKeyIndTargetIface
  BV512)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK KCOK.ite
  KCOK.caseOpt KEOK.pair KEOK.pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.ret KCOK.bind
  KCOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK (FinishSendKCOK)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT e2eEmbed
  nextKemCandC stepPostKemSendE stepKemFailSendC stepKemFailSendPairC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (trInT candT
  NextCandKCOK PostKemKEOK trShpLoose)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh (trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC (pureE? pureE?_spec)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly noOpExpr
  exprFitsW_of_isWireOnly exprWork_of_noOpExpr)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC)

section Skeleton

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private theorem KEOK.noOp {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr KO Γ t) (e' : Expr (atomicPureOps ℓ Pt) Γ t)
    (he : pureE? e = some e') (hn : noOpExpr e' = true) {Q : Env Γ → t.denote → Prop} (B : ℕ)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e' ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  obtain ⟨hp, rfl⟩ := pureE?_spec e e' he
  exact KEOK.pure e hp hfits hq fun ρ _ _ => by
    rw [exprWork_of_noOpExpr _ _ hn ρ]; exact Nat.zero_le _

private theorem KEOK.wire {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr KO Γ t) (e' : Expr (atomicPureOps ℓ Pt) Γ t)
    (he : pureE? e = some e') (hw : isWireOnly e' = true) (hn : noOpExpr e' = true)
    {Q : Env Γ → t.denote → Prop} (B : ℕ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  KEOK.noOp S ℓ Pt MP w hWin cap qc Q_dom e e' he hn B
    (fun ρ _ _ => exprFitsW_of_isWireOnly w _ e' hw ρ) hq

@[expose] def finB (BCand BPost : ℕ → ℕ → ℕ) (ℓ q _W : ℕ) : ℕ := BCand ℓ q + BPost ℓ q

private theorem sendC_kcok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (q k : ℕ)
    (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool) (rqE : Expr KO Γ BV512)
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
    exact KCOK.bind (Qa := fun _ _ => True) (hC _ fun _ h => h.2.1)
      (KCOK.ret (hPo _ fun _ h => h.1.2.1))
  · refine KCOK.ret (KEOK.wire S ℓ Pt MP w hWin cap qc Q_dom _ _ rfl rfl rfl 0 fun ρ hρ _ => ?_)
    match ρ, hρ with
    | .cons _ _, ⟨_, h1, h2⟩ => dsimp only [Expr.eval]; split <;> [exact h2; exact h1]

theorem finishSend_kcok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost) (Wct : ℕ → ℕ) :
    FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct (finB BCand BPost) := by
  intro k q hcap hk hq Δ P hP
  refine KCOK.conseq (B := 0 + (((0 + (BCand ℓ q + BPost ℓ q)) + 0) + (0 + 0))) ?_
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by simp [finB])
  unfold finishHaltedSendBodyC
  refine KCOK.caseOpt (Qe := fun _ _ => True) (Be := 0)
    (KEOK.wire S ℓ Pt MP w hWin cap qc Q_dom _ _ rfl rfl rfl 0 fun _ _ _ => trivial)
    (KCOK.ret (KEOK.wire S ℓ Pt MP w hWin cap qc Q_dom _ _ rfl rfl rfl _ fun _ _ _ => trivial)) ?_
  refine KCOK.bind (Qa := fun _ (y : (Ty.prod .bool (kemTrackT ℓ Pt) : Ty (atomicSig ℓ Pt)).denote) =>
    Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) ?_ ?_
  · refine sendC_kcok S ℓ Pt MP w hWin cap qc Q_dom q k _ _ _ ?_ ?_ ?_
      (hCand k q hℓ hcap hk hq _) (hPost k q hℓ hcap hk hq _)
    · exact KEOK.wire S ℓ Pt MP w hWin cap qc Q_dom _ (.fst (.fst (.snd (.snd .v1))))
        (by simp only [Expr.v1, pureE?, Option.map_some]) rfl rfl 0 fun | .cons _ (.cons _ _), hρ, _ => (hP _ hρ.1).1.2.1.1
    · exact KEOK.wire S ℓ Pt MP w hWin cap qc Q_dom _ (.snd (.snd (.snd .v1)))
        (by simp only [Expr.v1, pureE?, Option.map_some]) rfl rfl 0 fun _ _ _ => trivial
    · exact KEOK.wire S ℓ Pt MP w hWin cap qc Q_dom _ (.fst .v0)
        (by simp only [Expr.v0, pureE?, Option.map_some]) rfl rfl 0 fun _ _ _ => trivial
  · refine KCOK.ite (Qb := fun _ _ => True) (Bb := 0) (Bbody := 0)
      (KEOK.wire S ℓ Pt MP w hWin cap qc Q_dom _ _ rfl rfl rfl 0 fun _ _ _ => trivial)
      (KCOK.ret (KEOK.wire S ℓ Pt MP w hWin cap qc Q_dom _ _ rfl rfl rfl 0 fun _ _ _ => trivial))
      (KCOK.ret (KEOK.noOp S ℓ Pt MP w hWin cap qc Q_dom _ _ rfl rfl 0 ?_ fun _ _ _ => trivial))
    intro ρ hρ _
    match ρ, hρ with
    | .cons _ (.cons _ (.cons x _)), hρ =>
      have hl : x.2.2.1.2.length ≤ k := (hP _ hρ.1.1.1).1.2.1.2.1
      simp only [exprFitsW, Expr.eval, Env.get, true_and, and_true]
      exact lt_of_le_of_lt ((Nat.succ_le_succ hl).trans (by omega : k + 1 ≤ q + k + 2 ^ 33)) hq

end Skeleton

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof
