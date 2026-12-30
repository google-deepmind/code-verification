/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen

/-!
# Post-Quantum HNDL Directory-Opaque CLI Security Game with `libsignal-cli keygen`

**Trusted: the statement.** Defines the Harvest-Now-Decrypt-Later (HNDL) counterpart of
`StatementPqKeygen.lean` for directory-opaque `libsignal-cli keygen` execution:
* `.revealDhSecrets` is enabled on `cliDrvKeygenHndlKiM`, exposing all classical X25519 handshake
  secret scalars (`ikSk`, `spkSk`, `opkSk` created by `keygen`, plus initiator `ekASk`);
* `cliDrvSMKeygenHndlM` permits real Double Ratchet `corr-P` queries on `cliRun` (returning the
  actual party `BinState` and preserving full Forward Secrecy across compromises), while locking out
  subsequent non-`corr` SM queries on an already-compromised instance (`gs.tL.isSome`);
* `allTestedSessionsFreshHndl` evaluates post-quantum freshness (`useRo := false`), keeping
  PQ-fresh sessions live even after classical X25519 secrets are revealed;
* `cliPqHndlExpWithKeygen`, `CliPqxdhHndlWithKeygenAdvantage`, `cliPqxdhHndlExpFlaggedWithKeygen`,
  and `CliPqxdhHndlWithKeygenFlagProb` package the game and its `SampleNTT` excused-abort term.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal
open OracleComp OracleSpec

namespace CryptoVerification.E2E

open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.SignalSession (CliRun Inputs Outcome)

/-! ## 1. Post-quantum HNDL handshake freshness (`useRo := false`) -/

/-- End-of-game HNDL freshness predicate (`useRo := false`): requires every tested initiator and
responder session to remain post-quantum fresh (`s.fresh && s.pqspkHonest`), tolerating classical
X25519 DH secret leakage via `.revealDhSecrets` and SPK scalar leakage. -/
def allTestedSessionsFreshHndl {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
      !s.tested ||
        SignalPqxdh.isKeyIndInitStillFresh P false st.principals st.spkBundles st.respSessions s) &&
    st.respSessions.all (fun r =>
      !r.tested ||
        SignalPqxdh.isKeyIndRespStillFresh P false st.principals st.spkBundles st.sessions r)

/-! ## 2. HNDL `keygen`-backed drivers and experiment -/

/-- HNDL `KeyInd` oracle handler for directory-opaque `keygen` execution: identical to
`cliDrvKeygenKiM` except `.revealDhSecrets` delegates to `SignalPqxdh.pqxdhKeyIndImpl false S P`,
exposing all classical X25519 handshake secret scalars (`ikSk`, `spkSk`, `opkSk`, `ekASk`). -/
def cliDrvKeygenHndlKiM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) (P : SignalPqxdh.Primitives)
    (runM : Inputs → M (Option Outcome)) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (KeygenCliDrvMT S l M) := QueryImpl.mk fun q =>
  match q with
  | .revealDhSecrets =>
      StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P .revealDhSecrets))
  | q => cliDrvKeygenKiM S l P runM q

/-- Per-instance SM oracle handler for `cliPqHndlExpWithKeygen`: permits real Double Ratchet
`corr-P` queries on `cliRun` (returning the actual party `BinState` and preserving full Forward
Secrecy across compromises), while returning `bhSmDefaultWithSpqr q` (`none`) on subsequent
non-`corr` SM queries targeting an already-compromised instance (`gs.tL.isSome`). -/
def cliDrvSMKeygenHndlM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) :
    QueryImpl (cliGameDrSpec l (BitVec 512)) (KeygenCliDrvMT S l M) := QueryImpl.mk fun ⟨i, q⟩ => do
  let ds ← get
  match ds.insts[i]? with
  | some bi =>
      match bi.gs with
      | some gs =>
          if gs.tL.isSome && !(q matches .inr _) then return bhSmDefaultWithSpqr q
          else cliDrvSMKeygenM S l runM qep decT encT ext ⟨i, q⟩
      | none => cliDrvSMKeygenM S l runM qep decT encT ext ⟨i, q⟩
  | none => cliDrvSMKeygenM S l runM qep decT encT ext ⟨i, q⟩

/-- Full composed-game HNDL oracle handler for `cliPqHndlExpWithKeygen` over monad `M`. -/
def cliDrvImplKeygenHndlM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KeygenCliDrvMT S l M) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l M) +
    cliDrvKeygenHndlKiM S l P runM +
    cliDrvCtlKeygenM S l P runM mode +
    cliDrvSMKeygenHndlM S l runM qep decT encT ext

/-- Run `A` against `cliDrvImplKeygenHndlM` over `ProbComp`. -/
def runCliKeygenHndlDriver (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S)
    (A : CliGameAdversary S l (BitVec 512)) :
    StateT (SignalPqxdh.KeyIndState S) ProbComp (Bool × KeygenCliDriverState S l) :=
  (simulateQ (cliDrvImplKeygenHndlM S l P (cliKeygenRunPure run) qep decT encT ext mode)
    A.run).run {}

/-- Directory-opaque multi-session HNDL CLI security experiment starting from empty directories and
running `cliRun` on `keygen`, `init`, `send`, and `recv` with `.revealDhSecrets` enabled, Forward
Secrecy preserved across `corr-P` compromises, and post-quantum freshness
`allTestedSessionsFreshHndl`. -/
def cliPqHndlExpWithKeygen (S : SignalPqxdh.Setup) (run : CliRun) (M : MathPqxdhOracles)
    (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512)) : ProbComp Bool := do
  let P := modelPrimsWithKeygen M W
  let b ← $ᵗ Bool
  let ((b', ds), st) ←
    (runCliKeygenHndlDriver S l P run qep decT encT bhNoExtWithSpqr
      (fun _ _ _ _ _ => some b) A).run (SignalPqxdh.KeyIndState.empty S true)
  if !allTestedSessionsFreshHndl P st then $ᵗ Bool
  else return (b' == b || keygenDriverSomeInstanceWon ds b)

/-- Distinguishing advantage `2 |Pr[cliPqHndlExpWithKeygen … = true] - 1/2|` (`boolBias`). -/
noncomputable def CliPqxdhHndlWithKeygenAdvantage (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ℝ≥0∞ :=
  𝒟[cliPqHndlExpWithKeygen S run M W l qep decT encT A].boolBias

/-! ## 3. Input-logged HNDL experiment and excused-abort probability -/

/-- Run `A` against `cliDrvImplKeygenHndlM` over `WriterT (List Inputs) ProbComp`. -/
def runCliKeygenHndlDriverLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S)
    (A : CliGameAdversary S l (BitVec 512)) :
    StateT (SignalPqxdh.KeyIndState S) (WriterT (List Inputs) ProbComp)
      (Bool × KeygenCliDriverState S l) :=
  (simulateQ (cliDrvImplKeygenHndlM S l P (cliKeygenRunLogged run) qep decT encT
    (liftQueryImplStateT2 (n := WriterT (List Inputs) ProbComp) ext) mode) A.run).run {}

/-- Input-logged counterpart of `cliPqHndlExpWithKeygen` in `ProbComp (Bool × List Inputs)`. -/
def cliPqxdhHndlExpFlaggedWithKeygen (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ProbComp (Bool × List Inputs) :=
  WriterT.run do
    let P := modelPrimsWithKeygen M W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (runCliKeygenHndlDriverLogged S l P run qep decT encT bhNoExtWithSpqr
        (fun _ _ _ _ _ => some b) A).run (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || keygenDriverSomeInstanceWon ds b)

/-- Probability under `cliPqxdhHndlExpFlaggedWithKeygen` that some logged `run` input satisfies
`bad`. -/
noncomputable def CliPqxdhHndlWithKeygenFlagProb (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) (bad : Inputs → Prop) : ℝ≥0∞ :=
  Pr{let z ← cliPqxdhHndlExpFlaggedWithKeygen S run M W l qep decT encT A}[∃ i ∈ z.2, bad i]

/-- Adds `2 * CliPqxdhHndlWithKeygenFlagProb … (CliKeygenExcusedAbort exc run)` when
`exc? = some exc`, or leaves `rhs` unchanged when `exc? = none`. -/
noncomputable abbrev withExcusedAbortTermHndlWithKeygen {Pt : Type} (S : SignalPqxdh.Setup)
    (run : CliRun) (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : Option (Inputs → Prop) → ℝ≥0∞ → ℝ≥0∞
  | none, rhs => rhs
  | some exc, rhs =>
      rhs + 2 * CliPqxdhHndlWithKeygenFlagProb S run M W l qep decT encT A
        (CliKeygenExcusedAbort exc run)

end CryptoVerification.E2E
