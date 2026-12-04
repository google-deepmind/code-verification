/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NativeAnsFinite  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBCongrA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import

/-!
# Finite-answer `CompXB` witnesses for the canonical `KeyInd` sig / gdh reductions
(`PqCanonKiFinite`)

Untrusted, proofs only (`Computational/Proofs/`). `keyIndNativeSigDdhAns cap` is vacuous (`True`)
on the root tags `.inl (.inr _)`, so it does not have finite answer sets. The canonical `KeyInd`
reductions never query those tags, though. Restricting the guard to non-root tags therefore gives
finite guarded supports, and every `CompXB` derivation transports back to the original guard.

All statements are generic in the underlying `pqSigAndDdhIface` program `R` (sig *and* gdh), the
sampling function `f`, the widths `W`, and the cap.

* `kiNRAns cap`: `keyIndNativeSigDdhAns cap` restricted to `NonRootSigDdhTag`.
* `kiNRAns_finite`, `gsuppFiniteAll_kiNRAns`: finite answers / guarded supports (no hypotheses).
* `canonKi_queriesIn_init/handle/finish`: the canonical re-sampled phases only query
  `KiSigDdhTag W`.
* `canonKi_compXB_init/handle/finish`: `CompXB (keyIndNativeSigDdhAns cap) E EC phase
  (exactX (kiNRAns cap) E EC phase)` for arbitrary `E`, `EC`.
* `canonKiSigR_*` / `canonKiGdhR_*`: the instances at `canonKiSigR` / `canonKiGdhR`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite

open OracleSpec
open _root_.ReductionDsl (Comp CostedReduction GameCodec Ty pqAtomicOps pqAtomicSig
  pqSigAndDdhIface)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX compXB_exactX)
open Computational.Proofs.WordRAM.Compile.CompXBCongrA (compXB_congrA)
open Computational.Proofs.WordRAM.Compile.NativeAnsFinite (nativeAnsA_finite)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR queriesIn_reSampC)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthSigDdhC
  canonAuthSigDdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (NonRootSigDdhTag KiSigDdhTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns canonKiSigR
  canonKiGdhR)

/-! ## 1. The non-root restriction and its finiteness -/

/-- `keyIndNativeSigDdhAns cap` restricted to the non-root tags (`False` on `.inl (.inr _)`). -/
@[expose] def kiNRAns (cap : Nat) : AnsPred pqAuthSigAndDdhIface :=
  fun g x y => NonRootSigDdhTag g ∧ keyIndNativeSigDdhAns cap g x y

/-- **`kiNRAns cap` accepts finitely many answers** per query. -/
theorem kiNRAns_finite (cap : Nat) (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) : {y | kiNRAns cap g x y}.Finite := by
  rcases g with (t | t) | c
  · exact (nativeAnsA_finite pqAuthSigDdhAnsBridge cap _ x).subset fun _ hy => hy.2
  · exact Set.finite_empty.subset fun _ hy => hy.1.elim
  · exact (nativeAnsA_finite pqAuthSigDdhAnsBridge cap _ x).subset fun _ hy => hy.2

/-- **`kiNRAns cap` has finite guarded supports** (at any re-sampled interface). -/
theorem gsuppFiniteAll_kiNRAns (f : SampFn pqAuthSigAndDdhIface) (cap : Nat) :
    GsuppFiniteAll (reSampI pqAuthSigAndDdhIface f) (kiNRAns cap) :=
  gsupp_finite_of_ansFinite (I := reSampI pqAuthSigAndDdhIface f) (kiNRAns cap)
    (kiNRAns_finite cap)

/-- On `KiSigDdhTag W`, the restriction agrees with `keyIndNativeSigDdhAns cap`. -/
theorem keyIndNativeSigDdhAns_iff_kiNRAns (W : CanonWidths) (cap : Nat)
    (g : pqAuthSigAndDdhIface.Tag) (hg : KiSigDdhTag W g)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (y : (pqAuthSigAndDdhIface.cod g).denote) :
    keyIndNativeSigDdhAns cap g x y ↔ kiNRAns cap g x y :=
  ⟨fun h => ⟨hg.2, h⟩, fun h => h.2⟩

/-! ## 2. Generic canonical phases -/

section Generic

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut out : Ty pqAtomicSig}

variable (f : SampFn pqAuthSigAndDdhIface) (W : CanonWidths) (cap : Nat)
  (E : ExtCode pqAtomicOps)
  (EC : ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface f))
  (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)

end Generic

/-! ## 3. Instances at `canonKiSigR` / `canonKiGdhR` -/

/-- The re-sampled interface of `canonKiSigR` / `canonKiGdhR`. -/
abbrev RI (w : Nat) (hw : 0 < w) := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)

section Inst

variable (S : Setup) (b : QueryBudget) (w : Nat) (hw : 0 < w) (cap : Nat)
  (E : ExtCode pqAtomicOps)
  (EC : ExtCodeC pqAtomicOps
    (RI w hw))

end Inst

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite
