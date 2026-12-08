/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval  -- proof-setup: allow-public-import

/-!
# Forgetful Map `ValCkShift` ⇒ `BShpOK` (`AuthCkSimInv`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Forgets list-length / natural bounds from a `TyCk` shape into a `BShp` dynX shape (`ckToBShp`)
and proves `valCkShift_toBShp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimInv

open _root_.ReductionDsl (Ty pqAtomicSig)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (BLen TyCk ValCkShift)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BLin.eval BShp BShpOK baseOK
  natOK)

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

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimInv
