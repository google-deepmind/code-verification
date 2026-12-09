/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KCOK`, `KEOK`, `kindUniformShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`trShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh

/-! # Sub-statements (slots) of `FinishSendKCOK` (`HaltedKindFinishSendSlots`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig atomicE2EOps e2eKeyIndTargetIface B BV256 BV512)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh (trShpK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT e2eEmbed
  issue1275FixEsC nextKemCandC stepPostKemSendE)

abbrev trInT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (kemTrackT ℓ Pt) (.prod .bool BV512)

abbrev candT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .opt (.prod BV512 BV256)

@[expose] def trShpLoose (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (kemTrackT ℓ Pt) :=
  kindUniformShp (2 * ℓ + 2 ^ 18) (18 * ℓ + 2 ^ 22) (k + 1) (k + 1 + 2 ^ 32) _

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

@[expose] def Fix1275KCOK (BFix : ℕ) : Prop :=
  ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → Fits w (2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (esE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (B 2080)) (Be : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P esE
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 16) Be →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (issue1275FixEsC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (I := e2eKeyIndTargetIface S ℓ Pt) esE)
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 16) (Be + BFix)

@[expose] def NextCandKCOK [Inhabited Pt] [Zero Pt] (BCand : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env (trInT ℓ Pt :: Γ) → Prop),
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ).1) →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (nextKemCandC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (I := e2eKeyIndTargetIface S ℓ Pt) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
      (fun _ _ => True) (BCand ℓ q)

@[expose] def PostKemKEOK [Inhabited Pt] [Zero Pt] (BPost : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env (candT ℓ Pt :: trInT ℓ Pt :: Γ) → Prop),
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd (envTl ρ)).1) →
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
        (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0)
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧
        Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) (BPost ℓ q)

end Stmts

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots
