/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore  -- proof-setup: allow-public-import

/-!
# Reach ⇒ dynX state invariant for `canonAuCkR` (`AuthCkSimInv`, `#17 PQ-AU-SIM-ck`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

The Base-layer reach predicate `AuCkReach S b n k s` carries a `ValCk` shape certificate
against `ckStShp`. Forgetting the list-length / natural bounds and evaluating the
byte-length polynomials at `L1 = … = L4 = 0` gives a `BShp` shape, which is checked (by
`rfl`) to be below the dynX state shape `ckStBShp`. Hence

* `auCkReach_ckDynStInv : AuCkReach S b n k s → CkDynStInv (n / 9) s`, and
* `auCk_encQ_div_le : |encQ t| ≤ n → |encQ t| / 9 ≤ n / 9`,

which together discharge the `CkDynStInv Lq s` / `|encQ t| / 9 ≤ Lq` hypotheses of the
per-step `exactX` closers at `Lq := n / 9` (and `n ≤ 2^20 → n / 9 ≤ 116508`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimInv

open _root_.ReductionDsl (Ty pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (BLen TyCk ValCkShift ValCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a (AuCkReach CkStTy ckStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BLin.eval BShp BShpOK baseOK
  natOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (BShp.le_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (ckStBShp CkDynStInv)

/-- Byte-length polynomial at fixed `L1..L4`, as a `BLin` in `Lq`. -/
@[expose] def blenToBLin (L1 L2 L3 L4 : ℕ) (b : BLen) : BLin :=
  ⟨b.c + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4, b.kq⟩

theorem blenToBLin_eval (L1 L2 L3 L4 Lq : ℕ) (b : BLen) :
    (blenToBLin L1 L2 L3 L4 b).eval Lq = b.eval L1 L2 L3 L4 Lq := by
  simp only [blenToBLin, BLin.eval, BLen.eval]

/-- Forgetful map from Base-layer shapes to dynX value shapes (drops list / nat bounds). -/
@[expose] def ckToBShp (L1 L2 L3 L4 : ℕ) : (t : Ty pqAtomicSig) → TyCk t → BShp t
  | .base (.pbytes _), b => blenToBLin L1 L2 L3 L4 b
  | .base (.bytes _), b => blenToBLin L1 L2 L3 L4 b
  | .base _, _ => ⟨0, 0⟩
  | .unit, _ => ()
  | .bool, _ => ()
  | .nat, _ => none
  | .opt t, sh => ckToBShp L1 L2 L3 L4 t sh
  | .tbl t, sh => ckToBShp L1 L2 L3 L4 t sh
  | .prod t u, sh => (ckToBShp L1 L2 L3 L4 t sh.1, ckToBShp L1 L2 L3 L4 u sh.2)
  | .sum t u, sh => (ckToBShp L1 L2 L3 L4 t sh.1, ckToBShp L1 L2 L3 L4 u sh.2)
  | .list t, sh => ckToBShp L1 L2 L3 L4 t sh.2

theorem valCkShift_toBShp (L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ) :
    ∀ (t : Ty pqAtomicSig) (sh : TyCk t) (v : t.denote),
      ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t sh v → BShpOK Lq t (ckToBShp L1 L2 L3 L4 t sh) v
  | .base s, sh, v, h => by
      cases s <;>
        first
        | (simp only [ckToBShp, BShpOK, baseOK, ValCkShift] at h ⊢
           rw [blenToBLin_eval]; exact h)
        | (simp only [BShpOK, baseOK])
  | .unit, _, _, _ => trivial
  | .bool, _, _, _ => trivial
  | .nat, _, _, _ => by simp only [ckToBShp, BShpOK, natOK]
  | .opt t, sh, v, h => by
      intro x hx
      subst hx
      exact valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh x h
  | .tbl t, sh, f, h => fun i => valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh (f i) (h i)
  | .prod t u, sh, v, h =>
      ⟨valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh.1 v.1 h.1,
        valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 u sh.2 v.2 h.2⟩
  | .sum t u, sh, v, h => by
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · subst ha; exact valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh.1 a h
      · subst hb; exact valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 u sh.2 b h
  | .list t, sh, xs, h => fun x hx =>
      valCkShift_toBShp L1 L2 L3 L4 M0 Mst H Lq sh0 t sh.2 x (h.2 x hx)

/-- The reach shape `ckStShp`, forgotten at `L1..L4 = 0`, is below the dynX shape `ckStBShp`. -/
theorem ckStShp_toBShp_le : BShp.le CkStTy (ckToBShp 0 0 0 0 CkStTy ckStShp) ckStBShp = true := by
  rfl

/-- `ValCk` at `L1..L4 = 0` against `ckStShp` implies the dynX state invariant. -/
theorem valCk_ckDynStInv {M0 Mst H Lq : ℕ} {s : CkStTy.denote}
    (h : ValCk 0 0 0 0 M0 Mst H Lq CkStTy ckStShp s) : CkDynStInv Lq s :=
  BShp.le_ok Lq CkStTy _ _ s ckStShp_toBShp_le (valCkShift_toBShp 0 0 0 0 M0 Mst H Lq 0 _ _ _ h)

/-- **Reach ⇒ dynX state invariant** at `Lq = n / 9`. -/
theorem auCkReach_ckDynStInv {S : Setup} {b : QueryBudget} {n k : ℕ} {s : CkStTy.denote}
    (h : AuCkReach S b n k s) : CkDynStInv (n / 9) s :=
  valCk_ckDynStInv h.2

/-- Query length bound in the closers' form. -/
theorem auCk_encQ_div_le {S : Setup} {n : ℕ} (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) : ((authGame S).encQ t).length / 9 ≤ n / 9 :=
  Nat.div_le_div_right ht

/-- The closers' `Lq ≤ 116508` side condition from `n ≤ 2^20`. -/
theorem auCk_lq_le (n : ℕ) (hn : n ≤ 2 ^ 20) : n / 9 ≤ 116508 :=
  (Nat.div_le_div_right hn).trans (by decide)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimInv
