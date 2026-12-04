/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`drIe`, `drOO`, `drHooks`, `liftDrC`, `bLen` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem

/-!
# `KCOK` statement for the lifted DR receive (`HaltedKindDrRecvKCOK`, #66 GENERIC-KOK H3b)

Untrusted, statements only (proof in a follow-up file).

`DrReceiveKCOK Bdr` is the fits + cost (`KCOK`) analogue of `HaltedKindDrRecvSem.DrReceiveSem`:
same pre (plain `GhostSnapWFW epMax` on the ghost, `c` of at most `W_c` bits) and the same post,
plus the word-fit premises and the budget `Be + Bdr W_c`. The `Dl` / `Ij` arm `KCOK`s consume it
after `coins.draw256`; its post supplies the shapes that the accept / record continuation needs.

The statement is generic in `qc` / `Q_dom`. The theorem that proves it adds, as premises, the
plaintext bound `hPt`, the per-tag query-cost premises of the DR tabled ops, and H-C's
`SpqrRecvKCOK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drIe drOO drHooks liftDrC
  bLen)

section Stmts

variable (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
  (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **DrReceiveKCOK.** If the argument `(g, c, coins)` has `GhostSnapWFW epMax` on `g` and `c` of
at most `W_c` bits, then the lifted `drReceiveC` has `KindOK` with bound `Be + Bdr W_c`. Every
`some` result has `GhostSnapWFW (epMax + 1)`, `t ≤ epMax + 1` and `i ≤ 2 ^ 32`, which is the post
of `DrReceiveSem`. -/
@[expose] def DrReceiveKCOK (Bdr : ℕ → ℕ) : Prop :=
  ∀ (epMax W_c : ℕ), Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
    Fits w (16 * w * (W_c + 64)) →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)))
    (Be : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr e)
      (fun _ x => GhostSnapWFW epMax x.1 ∧ bLen ℓ Pt x.2.1 ≤ W_c) Be →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drReceiveC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Be + Bdr W_c)

end Stmts

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK
