/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TopFuel`, `InlFuel` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo

/-!
# Glue fuel proofs of the halted DR step, lane (A) (`HaltedKindH7AsmGlueA`, #67 H7 assembly)

Untrusted, proofs only. Discharges the op-free glue fuel statements of `HaltedKindH7AsmGlue`:

* `topFuel`: `TopFuel … 0` (`topE` is a projection tuple, `KEOK.struct`);
* `inlFuel`: `InlFuel … 0` (`inlRetE` is a projection tuple, `KEOK.struct`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Abstract (ModelPrimBundle)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (TopFuel InlFuel)

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop)
  (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **(A1)** `top` fuel: `topE` is op-free, bound `0`. -/
theorem topFuel : TopFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G 0 :=
  fun _ _ _ => KEOK.struct _ rfl fun _ _ => rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **(A3)** `prep = inl` early-return fuel: `inlRetE` is op-free, bound `0`. -/
theorem inlFuel : InlFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G 0 :=
  fun _ _ _ => KEOK.struct _ rfl fun _ _ => trivial

end P6

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA
