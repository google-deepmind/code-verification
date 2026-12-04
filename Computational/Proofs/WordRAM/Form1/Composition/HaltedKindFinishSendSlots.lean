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

/-!
# Sub-statements (slots) of `FinishSendKCOK` (`HaltedKindFinishSendSlots`, #67 Tr / Ch)

Untrusted, statements only (no proofs, no `sorry`).

`finishHaltedSendBodyC` → `stepKemFailSendAtomicC` = `stepKemFailSendPairC` (+ a pure `ite` ret)
splits into three independently proved pieces; the skeleton (`HaltedKindFinishSendKCOK`) consumes
them as premises:

* `Fix1275KCOK BFix`: `issue1275FixEsC` (pure; `iter 256`, `iter 32`, nested `iter 32 × 32`), for
  an arbitrary argument expression with a `KEOK` premise (the call site inside
  `honestExchangeFailsC` passes `es2 := .fst (.snd .v0)`). Consumed by `NextCandKCOK`.
* `NextCandKCOK BCand`: `nextKemCandC` (5 tabled `kem768*` ops via `honestExchangeFailsC`), in
  exactly the frame of `stepKemFailSendPairC` (head `(tr, (qB, rq))`).
* `PostKemKEOK BPost`: `stepPostKemSendE` (one tabled `spqrBraidSend` at `pGet st q` + the
  `appendL` / `tset` tracker rebuild), in exactly the frame of `stepKemFailSendPairC`
  (head `cand`, then `(tr, (qB, rq))`). Post: both output trackers satisfy the loose shape
  `trShpLoose ℓ Pt k` (sufficient for the fits / work of the skeleton's final `ret`s).

All three share the regime hypotheses `ℓ < 10 ^ 6`, `cap ≤ 2 ^ 17`, `k + 1 ≤ 2 ^ 144`,
`Fits w (q + k + 2 ^ 33)` (those of `FinishSendKCOK`, plus `ℓ < 10 ^ 6` as in `KEOK.tabledOp`).
-/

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

/-- Head of the `stepKemFailSendPairC` frame after its first `ret`: `(tr, (qB, rq))`. -/
abbrev trInT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (kemTrackT ℓ Pt) (.prod .bool BV512)

/-- Output type of `nextKemCandC` (the KEM candidate). -/
abbrev candT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .opt (.prod BV512 BV256)

/-- Loose tracker shape after one send step (step bound `k`): `trShpK ℓ Pt (k + 1)` with the
size / bit caps widened to cover a `2 ^ 20`-bit `spqrBraidSend` answer unconditionally (no
`TrV1OK` antecedent). -/
@[expose] def trShpLoose (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (kemTrackT ℓ Pt) :=
  kindUniformShp (2 * ℓ + 2 ^ 18) (18 * ℓ + 2 ^ 22) (k + 1) (k + 1 + 2 ^ 32) _

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **(a) `Fix1275KCOK`** (H-A). `issue1275FixEsC` on any argument `esE` whose value has at most
`2 ^ 16` encoded bits (the `kem768Encaps1` answer guard cap) is `KCOK` at `Be + BFix`, with the
same `2 ^ 16` cap on its output. -/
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

/-- **(b) `NextCandKCOK`** (P4b). `nextKemCandC` in the `stepKemFailSendPairC` frame
(head `(tr, (qB, rq))`, input tracker of shape `trShpK ℓ Pt k`) is `KCOK` at `BCand ℓ q`. -/
@[expose] def NextCandKCOK [Inhabited Pt] [Zero Pt] (BCand : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env (trInT ℓ Pt :: Γ) → Prop),
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ).1) →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (nextKemCandC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (I := e2eKeyIndTargetIface S ℓ Pt) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
      (fun _ _ => True) (BCand ℓ q)

/-- **(iii) `PostKemKEOK`** (SC3). `stepPostKemSendE q` in the `stepKemFailSendPairC` frame
(head `cand`, then `(tr, (qB, rq))` with tracker of shape `trShpK ℓ Pt k`) is `KEOK` at
`BPost ℓ q`, and both output trackers have shape `trShpLoose ℓ Pt k`. -/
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
