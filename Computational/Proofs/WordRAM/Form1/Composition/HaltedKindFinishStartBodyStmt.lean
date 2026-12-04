/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KESuppNF`, `compKindAnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
-- proof-setup: allow-public-import (`finishSpkWithPqrClampedBodyE`, `liftE2EExpr`, `drvTy` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`GhostSnapWFW` in exported statements)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
-- proof-setup: allow-public-import (`envHd` in exported statements)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# Statement of the lifted `finishSpkWithPqrClampedBodyE` semantic walk (#66 P3a / H-B split)

Untrusted, proofs only (`Computational/Proofs/`). Statement only, no proofs. This file holds
the `Prop` that H-B's `finishSpkBody_sem` proves (in `HaltedKindFinishStartBody`), and that
P3a's outer `finishStart_sem` walk (`HaltedKindFinishStartSem`) consumes through the
`KESuppNF.liftLet1E` glue (`HaltedKindKSuppLiftRen`).

* `FinishSpkBodyPost epMax nI d d'`: the body's output driver `d'` is either the input driver
  `d` unchanged, or `d` with one entry snoc'd and clamped (`take (nI + 1)`) onto each of `insts`
  and `instMeta`. In the second case, both ghost snapshots of the new entry's game states are
  `GhostSnapWFW epMax`.
* `FinishSpkBodySemNF cap epMax bOn qStart`: the `KESuppNF` fact for
  `HaltedStartSessionSim.liftE2EExpr (finishSpkWithPqrClampedBodyE bOn qStart)` in context
  `[liftTy (spkBodyArgTy S ℓ)]`, with precondition `True` and post `FinishSpkBodyPost` at
  `nI := min qStart (min bOn.q_total S.N_send_tot)` (the body's own `nInst`), relating the
  arg's driver component `(envHd ρ).2.1` to the output driver `y.1.2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBodyStmt

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy spkBodyArgTy liftE2EExpr
  finishSpkWithPqrClampedBodyE)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)

/-- Output-driver form of the finishStart body: unchanged, or a clamped snoc onto `insts` /
`instMeta` whose new entry's ghost snapshots are `GhostSnapWFW epMax`. -/
@[expose] def FinishSpkBodyPost (S : Setup) (ℓ : ℕ) (Pt : Type) (epMax nI : ℕ)
    (d d' : (drvTy S ℓ Pt).denote) : Prop :=
  d' = d ∨
    ∃ (x : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)).denote)
      (mt : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)).denote),
      d' = (d.1, (d.2.1, (d.2.2.1, (List.take (nI + 1) (d.2.2.2.1 ++ [x]),
        (List.take (nI + 1) (d.2.2.2.2.1 ++ [mt]), d.2.2.2.2.2))))) ∧
      ∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2

/-- **`FinishSpkBodySemNF`**: the `KESuppNF` statement of the lifted finishStart body (proved by
H-B's `finishSpkBody_sem`; consumed by `finishStart_sem`). -/
@[expose] def FinishSpkBodySemNF (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cap epMax : ℕ)
    (bOn : QueryBudget) (qStart : ℕ) : Prop :=
  KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
    (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)]) (fun _ => True)
    (liftE2EExpr (Pt := Pt)
      (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart))
    (fun ρ y => FinishSpkBodyPost S ℓ Pt epMax (min qStart (min bOn.q_total S.N_send_tot))
      (envHd ρ).2.1 y.1.2)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBodyStmt
