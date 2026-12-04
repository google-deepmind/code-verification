/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX  -- proof-setup: allow-public-import

/-!
# Kernel-reducible restatement of the `pqPrfMkIface` canonicalizer (`CanonPrfMkWidenX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

The `pqPrfMkIface` analogue of `CanonCompWidenX`: `canonPrfMkQuery` routes `AuthPTag` queries
through `canonAuthPTagQuery` and salts through `canonSaltE`, both of which emit `widenPBE`
(whose `pnatSub` cast is opaque in importing modules). We give the exposed copies
`canonSaltEX` / `canonPrfMkQueryX` (all wideners `widenPBEX`) and the rewrite

* `canonPrfMkC_eq_X : canonPrfMkC W c = mapQueryComp (canonPrfMkQueryX W) c`,

after which `evalCompDXG` certificates close by `kernel_rfl`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX

open _root_.ReductionDsl (Ty Expr Comp pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh.Costed (pqPrfMkIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths PBT zero32E fit32VarE
  canonSaltE canonPrfMkQuery canonPrfMkC mapQueryComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX (widenPBEX widenPBE_eq_X wdX
  wdStd_eq_wdX canonAuthPTagQueryG canonAuthPTagQuery_eq_G)

/-- Exposed copy of `CanonComp.canonSaltE` (through `widenPBEX`). -/
@[expose] def canonSaltEX (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) : Expr pqAtomicOps Γ (.opt (PBT M)) :=
  .caseOpt e (.some (widenPBEX 32 M zero32E)) (.some (widenPBEX 32 M (fit32VarE s)))

theorem canonSaltE_eq_X (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) : canonSaltE s M e = canonSaltEX s M e := by
  simp only [canonSaltE, canonSaltEX, widenPBE_eq_X]

/-- Kernel-reducible copy of `CanonComp.canonPrfMkQuery`. -/
@[expose] def canonPrfMkQueryX (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} :
    (g : pqPrfMkIface.Tag) → Expr pqAtomicOps Γ (pqPrfMkIface.dom g) →
      Comp pqAtomicOps pqPrfMkIface Γ (pqPrfMkIface.cod g)
  | .inl t, e =>
      canonAuthPTagQueryG wdX W (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') t e
  | .inr s, e =>
      Comp.query (I := pqPrfMkIface) (Sum.inr W.prfMk) (canonSaltEX s W.prfMk e)

theorem canonPrfMkQuery_eq_X (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) :
    canonPrfMkQuery W g e = canonPrfMkQueryX W g e := by
  rcases g with t | s
  · simp only [canonPrfMkQuery, canonPrfMkQueryX, canonAuthPTagQuery_eq_G, wdStd_eq_wdX]
  · simp only [canonPrfMkQuery, canonPrfMkQueryX]
    exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inr W.prfMk)) (canonSaltE_eq_X s W.prfMk e)

/-- **Kernel-reducible form of `canonPrfMkC`** (all `widenPBE` replaced by `widenPBEX`). -/
theorem canonPrfMkC_eq_X (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    canonPrfMkC W c = mapQueryComp (fun g e => canonPrfMkQueryX W g e) c := by
  simp only [canonPrfMkC, canonPrfMkQuery_eq_X]

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX
