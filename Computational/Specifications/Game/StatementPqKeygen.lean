/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen.DirModel
public import Computational.Specifications.Game.StatementPqKeygen.CliSteps
public import Computational.Specifications.Game.StatementPqKeygen.KeyIndOracle
public import Computational.Specifications.Game.StatementPqKeygen.Game

/-!
# Directory-Opaque CLI Security Game with `libsignal-cli keygen` (`StatementPqKeygen`)

**Trusted: the statement.** Re-exports the four submodules under
`Computational/Specifications/Game/StatementPqKeygen/` (`DirModel`, `CliSteps`, `KeyIndOracle`,
`Game`) and defines the input-logged experiment and excused-abort terms (`cliKeygenRunLogged`,
`CliKeygenExcusedAbort`, `withExcusedAbortTermWithKeygen`). See `Computational/docs/TRUSTED_BASE.md`.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal
open OracleComp OracleSpec MeasureTheory

namespace CryptoVerification.E2E

open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey SignalMessage)
open CryptoGames.Ratchet (padOrTruncatePlain)
open CryptoGames.SM (ConfigR GameState)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.LibsignalTripleRatchetRepr (utf8)
open CryptoVerification.SignalSession (
  Address CliRun Cmd Inputs Outcome addressFile baseKeysFile bundleDir coinsFile identityFile
  identityKeyPairFile lastResortKyberPreKeyFile msgTypePreKey msgTypeWhisper oneTimeKyberPreKeyFile
  oneTimePreKeyFile partyDirs publicIdentityKeyFile publicLastResortKyberPreKeyFile
  publicOneTimeKyberPreKeyFile publicOneTimePreKeyFile publicRegistrationIdFile
  publicSignedPreKeyFile registrationIdFile sessionFile signedPreKeyFile
)
open SignalPqxdh.Security.Abstract (SetupFits32)

/-! ## 7. Input-logged game and excused aborts -/

/-- Append `[i]` to the `WriterT` log and return `run i`. -/
def cliKeygenRunLogged (run : CliRun) (i : Inputs) :
    WriterT (List Inputs) ProbComp (Option Outcome) := do
  MonadWriter.tell [i]
  return run i

/-- Run `A` against `cliDrvImplKeygenM` over `WriterT (List Inputs) ProbComp`. -/
def runCliKeygenDriverLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S)
    (A : CliGameAdversary S l (BitVec 512)) :
    StateT (SignalPqxdh.KeyIndState S) (WriterT (List Inputs) ProbComp)
      (Bool × KeygenCliDriverState S l) :=
  (simulateQ (cliDrvImplKeygenM S l P (cliKeygenRunLogged run) qep decT encT
    (liftQueryImplStateT2 (n := WriterT (List Inputs) ProbComp) ext) mode) A.run).run {}

/-- Input-logged counterpart of `cliPqExpWithKeygen` in `ProbComp (Bool × List Inputs)`. -/
def cliPqxdhExpFlaggedWithKeygen (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ProbComp (Bool × List Inputs) :=
  WriterT.run do
    let P := modelPrimsWithKeygen M W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (runCliKeygenDriverLogged S l P run qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
        A).run (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || keygenDriverSomeInstanceWon ds b)

/-- Probability under `cliPqxdhExpFlaggedWithKeygen` that some logged `run` input satisfies `bad`. -/
noncomputable def CliPqxdhWithKeygenFlagProb (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) (bad : Inputs → Prop) : ℝ≥0∞ :=
  Pr{let z ← cliPqxdhExpFlaggedWithKeygen S run M W l qep decT encT A}[∃ i ∈ z.2, bad i]

/-- Holds when `i` is excused by `exc` and `run i` has no outcome or aborts (`DEV-CLI22`).
Decoupled from `PqDir.lean` (`CliPqxdhInputs`). -/
def CliKeygenExcusedAbort (exc : Inputs → Prop) (run : CliRun) (i : Inputs) : Prop :=
  exc i ∧ (run i = none ∨ run i = some .aborted)

/-- Adds `2 * CliPqxdhWithKeygenFlagProb … (CliKeygenExcusedAbort exc run)` when `exc? = some exc`,
or leaves `rhs` unchanged when `exc? = none`. -/
noncomputable abbrev withExcusedAbortTermWithKeygen {Pt : Type} (S : SignalPqxdh.Setup)
    (run : CliRun) (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : Option (Inputs → Prop) → ℝ≥0∞ → ℝ≥0∞
  | none, rhs => rhs
  | some exc, rhs =>
      rhs + 2 * CliPqxdhWithKeygenFlagProb S run M W l qep decT encT A
        (CliKeygenExcusedAbort exc run)

end CryptoVerification.E2E
