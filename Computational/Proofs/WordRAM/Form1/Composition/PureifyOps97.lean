/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit -- proof-setup: allow-public-import

/-!
# Unconditional `97 / 97` Macro-Free Pure-Op Assembly (`PureifyOps97`, lane L1)

Untrusted, proofs only. Instantiates `PureifyOps.compFullTbl` / `PureifyOps.compFullEMF` with the
proven unconditional macro-free tables `atomicSpqrStateSplitTbl` and `atomicEncodeSessionRecordTbl`,
closing **all `97 / 97`** constructors of `AtomicPureOp` (`opSize ≤ compOpSizeCap = 2 ^ 25`, in
particular `opSize ≤ reductionSizeBudget = 2 ^ 24`) under `RAMMacros.none` at `64 ≤ w` without
mutating `CompMFTable.compMFTbl` or `PureifyOps.compUncoveredOp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.PureifyOps97

open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps reductionSizeBudget)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (atomicEncodeSessionRecordTbl
  atomicEncodeSessionRecordTbl_OK atomicEncodeSessionRecordTbl_covers_encodeSessionRecord)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compOpSizeCap compUncoveredOp
  compUncoveredOp_eq_true_iff compFullTbl compFullEMF compFullTbl_covers_of_opSize_le_cap
  compFullTbl_covers_of_opSize_le compFullEMF_extOKOn_cap compFullEMF_extOKOn)

section All97

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

/-- Combined inline table covering the two `compUncoveredOp` entries (`.spqrStateSplit` and
`.encodeSessionRecord`). -/
@[expose] def compExtraPureTbl97 (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  (atomicSpqrStateSplitTbl ℓ Pt w).orElse (atomicEncodeSessionRecordTbl ℓ Pt w)

theorem compExtraPureTbl97_OK (w B : Nat) (hw : 64 ≤ w) :
    (compExtraPureTbl97 ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  InlineTbl.orElse_OK (atomicSpqrStateSplitTbl_OK ℓ Pt w B hw)
    (atomicEncodeSessionRecordTbl_OK ℓ Pt w B hw)

omit [BitCodec Pt] in
theorem compExtraPureTbl97_covers_uncovered (w : Nat) (o : AtomicPureOp)
    (ho : compUncoveredOp o = true) :
    (compExtraPureTbl97 ℓ Pt w).Covers o := by
  rcases (compUncoveredOp_eq_true_iff o).mp ho with rfl | rfl
  · exact InlineTbl.orElse_covers (Or.inl (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w))
  · exact InlineTbl.orElse_covers
      (Or.inr (atomicEncodeSessionRecordTbl_covers_encodeSessionRecord ℓ Pt w))

/-- Complete `97 / 97` macro-free `InlineTbl (atomicPureOps ℓ Pt)` (`opSize ≤ compOpSizeCap`). -/
@[expose] def compFullTbl97 (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  compFullTbl ℓ Pt w (compExtraPureTbl97 ℓ Pt w)

/-- Complete `97 / 97` macro-free `ExtCode (atomicPureOps ℓ Pt)`. -/
@[expose] def compFullEMF97 (w : Nat) : ExtCode (atomicPureOps ℓ Pt) :=
  compFullEMF ℓ Pt w (compExtraPureTbl97 ℓ Pt w)

theorem compFullTbl97_covers_of_opSize_le_cap (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (hsz : (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) :
    (compFullTbl97 ℓ Pt w).Covers o :=
  compFullTbl_covers_of_opSize_le_cap ℓ Pt w hw (compExtraPureTbl97 ℓ Pt w)
    (compExtraPureTbl97_covers_uncovered ℓ Pt w) o hsz

theorem compFullTbl97_covers_of_opSize_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (hsz : (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget) :
    (compFullTbl97 ℓ Pt w).Covers o :=
  compFullTbl_covers_of_opSize_le ℓ Pt w hw (compExtraPureTbl97 ℓ Pt w)
    (compExtraPureTbl97_covers_uncovered ℓ Pt w) o hsz

/-- **Unconditional `97 / 97` macro-free `ExtOKOn`** across all `AtomicPureOp`s with
`opSize ≤ compOpSizeCap` (`2 ^ 25`), at any `M : RAMMacros` (in particular `RAMMacros.none`). -/
theorem compFullEMF97_extOKOn_cap (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF97 ℓ Pt w) :=
  compFullEMF_extOKOn_cap ℓ Pt w B hw hB M (compExtraPureTbl97 ℓ Pt w)
    (compExtraPureTbl97_OK ℓ Pt w B hw) (compExtraPureTbl97_covers_uncovered ℓ Pt w)

/-- **Unconditional `97 / 97` macro-free `ExtOKOn`** across all `AtomicPureOp`s with
`opSize ≤ reductionSizeBudget` (`2 ^ 24`), at any `M : RAMMacros` (in particular
`RAMMacros.none`). -/
theorem compFullEMF97_extOKOn (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF97 ℓ Pt w) :=
  compFullEMF_extOKOn ℓ Pt w B hw hB M (compExtraPureTbl97 ℓ Pt w)
    (compExtraPureTbl97_OK ℓ Pt w B hw) (compExtraPureTbl97_covers_uncovered ℓ Pt w)

end All97

end Computational.Proofs.WordRAM.Form1.Composition.PureifyOps97
