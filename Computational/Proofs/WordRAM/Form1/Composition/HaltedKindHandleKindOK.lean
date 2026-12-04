/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK`, `KindReach` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`finishStartSpkHaltedClampedE`, `drvBitE` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`haltedStepLocalSmGenC` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
-- proof-setup: allow-public-import (`haltedDrStepOps` in exported signatures)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
-- proof-setup: allow-public-import (`onlineClampedBudget` in exported signatures)
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
-- proof-setup: allow-public-import (`e2eTargetGameCodecSat` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst

/-!
# `KindOK` certificate for the halted `kindRed` handle (`HaltedKindHandleKindOK`, P3 for `#66`)

Untrusted, proofs only.

This file states the two arm certificates that the handle composition takes as explicit
hypotheses (owned by P3a / P3b):

* `FinishStartCert`: the `KEOK` for `finishStartSpkHaltedClampedE` at the exact
  `kindStartStepHaltedC` call site (the clamped `finishStartSpkHaltedC` is `.ret` of it).
* `HaltedStepCert`: the `KCOK` for `haltedStepLocalSmGenC (haltedDrStepOps …)` at the exact
  `kindHandleHalted` DR-arm call site.

Both carry `KindReach` pre/post conditions (remaining count `m + 1 ↦ m`).  As in
`prepStartSpk_kindOK`, `b` is the OUTER budget: the programs run at `onlineClampedBudget b`
(the `b_on` of `redsHalted`), while `KindReach` is stated at `b`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy drvBitE
  finishStartSpkHaltedClampedE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK KindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)

/-- Context of the `finishStartSpkHaltedC` call inside `kindStartStepHaltedC`:
`ac :: kr2 :: kr1 :: (idx, rcv) :: ((σ, sess), sid) :: Γ'`. -/
abbrev finishStartCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  _root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) ::
    _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    .prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id)
      (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) ::
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
      (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ'

/-- **hFinStart** (P3a): `KEOK` for `finishStartSpkHaltedClampedE` at its handle call site, for every
remaining count `m` and every context tail `Γ'`.  Pre: `m < qTot`, `KindReach (m + 1)` on the
driver/sessions state, and the two `keyInd` responses have encodings of `≤ 2^17` bits.
Post: `KindReach m` on the new driver/sessions state. -/
@[expose] def FinishStartCert (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    (b : QueryBudget) (nIO qStart qTot B : ℕ) : Prop :=
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := finishStartCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1)
          (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
        (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B

/-- Context of the DR-step call inside `kindHandleHalted` (the `inr` arm of the outer `caseSum`):
`(idx, sq) :: (σ, sess) :: Γ'`. -/
abbrev haltedStepCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  .prod .nat (atomicSmQT ℓ Pt) :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ'

/-- **hStep** (P3b): `KCOK` for `haltedStepLocalSmGenC (haltedDrStepOps …)` at its handle call
site, for every remaining count `m` and every context tail `Γ'`.  Pre: `m < qTot`,
`KindReach (m + 1)` on the driver/sessions state, and the step query `(idx, sq)` is the
(saturating) wire encoding of a game query `t` with `|encode t| ≤ nIO` (the residual's `Q_in`).
Post: `KindReach m` on the new state. -/
@[expose] def HaltedStepCert (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    (b : QueryBudget) (nIO qStart qInst qep qTot B : ℕ) : Prop :=
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KCOK S ℓ w cap MP hWin qc Q_dom (Γ := haltedStepCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
          (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero))
      (haltedStepLocalSmGenC (S := S) (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart qInst qep
        .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK
