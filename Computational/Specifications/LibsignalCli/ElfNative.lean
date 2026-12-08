/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPq
public import Computational.Specifications.Game.StatementPqOomGame
public import Computational.Specifications.LibsignalCli.RealUnreachedPrims
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# Excused-abort term of the pre-`keygen` ELF statements

**Checked by Lean.** See `Computational/docs/TRUSTED_BASE.md` for the exact trusted-vs-checked
partition. Re-exports the concrete Curve25519 / XEdDSA unreached PQXDH primitives from
`RealUnreachedPrims.lean` and defines the excused-abort term (`CliPqxdhExcusedAbort`,
`withExcusedAbortTerm`) used by `LibsignalCli/HeadlineClean.lean`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.RFC7748 CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.SignalSession

/-! ## Excused aborts -/


/-- Holds when `i` is a PQXDH-mode input (`CliPqxdhInputs W`) excused by `exc` on which `run i`
has no outcome or aborts (`run i = none ∨ run i = some .aborted`). -/
def CliPqxdhExcusedAbort (exc : Inputs → Prop) (run : CliRun) (W : PEParams) (i : Inputs) : Prop :=
  CliPqxdhInputs W i ∧ exc i ∧ (run i = none ∨ run i = some .aborted)

/-- Adds `2 * CliPqxdhFlagProb … (CliPqxdhExcusedAbort exc run W)` to `rhs` when `exc? = some exc`,
or leaves `rhs` unchanged when `exc? = none`. -/
noncomputable abbrev withExcusedAbortTerm {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : Option (Inputs → Prop) → ℝ≥0∞ → ℝ≥0∞
  | none, rhs => rhs
  | some exc, rhs =>
      rhs + 2 * CliPqxdhFlagProb S run X W ℓ qep decT encT A (CliPqxdhExcusedAbort exc run W)

end CryptoVerification.E2E
