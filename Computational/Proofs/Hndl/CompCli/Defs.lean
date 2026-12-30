/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqOomGame
public import Computational.Specifications.Assumptions.KeyInd1KeyReal
public import Computational.Proofs.LegacySpec.Session.StatementSession -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs
public import Computational.Proofs.LibsignalCli.CliPqBadKemBound -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs

/-!
# Post-Quantum HNDL CLI Security Definitions & Zero-DDH Session Bounds

Defines the additive Harvest-Now-Decrypt-Later (HNDL) multi-session security games, drivers,
and zero-DDH Forward-Secrecy session bounds for the PQXDH + Double Ratchet + SPQR V1 CLI bridge:
- **Handshake HNDL game (`pqxdhKeyIndImpl1KeyHndl`, `KeyInd1KeyHndlAdvantage`):** enables
  `.revealDhSecrets` (exposing all classical X25519 handshake scalars `ikDhSks`, `spkSks`,
  `opkSks`, `ekSks`) and checks post-quantum HNDL freshness (`useRo := false`, requiring
  `s.fresh && s.pqspkHonest`). Sessions remain live on `.revealDhSecrets` (protected by ML-KEM-1024
  and SPQR V1 rather than silently killing sessions).
- **CLI & Model HNDL drivers (`bhHndlDrvKiQueryOk`, `bhHndlDrvKeyInd`, `cliHndlDrvSMM`,
  `cliHndlDrvImplM`, `cliPqHndlExp`, `cliPqHndlExpFlagged`, `CliPqxdhHndlAdvantage`):** enable
  `.revealDhSecrets` on the handshake phase AND permit Double Ratchet `corr-P` queries on the real
  CLI binary (returning the actual party `BinState` / `GhostState` under standard SM freshness rules
  and preserving full Forward Secrecy across state compromises!), permanently locking out
  subsequent non-`corr` SM queries (`gs.tL.isSome`) on that already-compromised instance
  (FS-only lockout, equivalently modelled via `guardPostCorrCli`, `CliFsGuarded`,
  `TargetFsGuarded`, and `SmFsGuarded`; zero-DDH SPQR ML-KEM-768 epoch healing is proved
  standalone in `Computational/Proofs/Hndl/Spqr/AdapterSeam.lean`).
- **Full-PCS HNDL-handshake companion (`cliPqHndlFullPcsExp`, `CliPqxdhHndlFullPcsAdvantage`):**
  runs the unmodified `Dir.cliDrvSMM` (zero post-corruption restriction: full FS + Δ = 3 PCS)
  together with `.revealDhSecrets` enabled on the PQXDH handshake.
- **Zero-DDH session bounds (`SessHndlInSecValues`, `SessHndlAdvClasses`,
  `SessHndlPrimitiveBounds`, `SessHndlRedsInClasses`, `MultiSessHndlRedsInClasses`,
  `sessionHndlAdvantageBound`, `sessionHndlScalarBound`):** depend strictly on symmetric/KDF
  primitives (`rootPRNG`, `lChainPRG`, `lSaltPRF32`, `lWire`, `rootKdfAsPrg`, `extractPRF`,
  `expandPRG`) over explicit adversary-class predicates (zero unbounded `∀ B` primitive
  quantifiers) and statistical collision/forgery terms, with zero `CKA.advantage` (DDH) and zero
  `DeliverForge` terms.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.CompCli.Defs

open scoped ENNReal BigOperators
open OracleComp OracleSpec

open CryptoGames (MACScheme PRFPRNG Party WireAEAD)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.HKDF (DerivedMessageKeys)
open CryptoGames.LibsignalAead (SerializedIdentityKeys)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey ShaCompress SignalHeader)
open CryptoGames.Ratchet (expandPRG extractPRF rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (Salt32 lChainPRG lSaltPRF32 lWire macForgeryProb)
open CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg)
open CryptoGames.SM (Adversary AdversaryComp ConfigR GameState)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv FsCostedReds evalTwoStage1 fsSlotCount
  macForgeryTerm multiSlotAdvAuthCosted multiSlotAdvCosted pubToADCosted)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (CliRun Inputs Outcome)
open CryptoVerification.E2E (BHDRCtlQuery BHDrvM BHDrvMode BHE2EDrvState BHE2ESmResp BHModelInst
  BHPrefixCtx BHTargetQuery BHTargetResp BhShallowRed BhShallowTwoStageRed BinState Bytes
  CliDriverState CliDrvM CliDrvMT CliGameAdversary ModelDriverBase ModelDriverInstance
  ModelDriverInstanceMeta ModelDriverState PEParams SampledSessionKey SessionCostedReductionFamily
  SessionCostedReductions UnreachedPqxdhPrimitives bhDrvAcceptIkOk bhDrvInstClean
  bhDrvInitiateIkOk bhDrvKeyInd bhDrvMirror bhE2EDrvInstClean bhE2EDrvWon bhE2EFinishStartSpk
  bhE2EGuard bhE2EMirror bhE2EStepLocalSm bhIdKeyOf bhInstIkACorrupted bhIsBobRecvSMQuery
  bhKeySOf bhKiRefusedByInstMeta bhLiftCli bhLiftCliM bhLiftP bhMetaAfterSM bhNoExtWithSpqr bhNoOpkRespPromoted
  bhPackSmResp bhShallowCheckExtSm bhShallowCommitExtSm bhShallowImplOfHandle bhSmDefaultWithSpqr
  bhTargetGameSpec bhTargetQenc bhTargetRdec bhUnpackSmResp cliClause2BadKemBool cliCoinsTape?
  cliDrvCtl cliDrvImpl cliGameDrSpec cliGameSmSpec cliGameSpec cliRunLogged cliRunPure
  compositionLocalStart configRefuseEarlyBobCorr driverSomeInstanceWon epoch0ChainForgeryTerm
  eps0IdealUnit evalSpkLeakRed evalSpkLeakRedU evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid
  fsAeadAuthMixtureCompBound fsAeadMixtureBound hop2CreateCollTerm liftQueryImplStateT2 modelPrims
  prefixAdvAvg prefixPrfAvg prefixPrgAvg prefixWireAvg refineConst spkSwapCreationPointHitTerm
  spkSwapHiddenScalarGuessTerm spkSwapHybridCount spkSwapSpuriousStepTerm stageOneAsProbComp)
open CryptoVerification.E2E.Dir (cliDrvCtlM cliDrvSMM cliDrvStartM cliStepLocalSMM)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (CoinLogM bhE2EStepLocalSmCoinLogged
  cliDrvSMCoinLogged)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker
  bhE2ELocalStartSessionTracked bhE2EStepLocalSmSessionTracked bhShallowStepPreCtlSessionTracked)

/-! ## 1. HNDL 1-key real-HKDF handshake oracle and freshness -/

/-- One-key real-HKDF `KeyInd` oracle for the post-quantum HNDL game: identical to
`SignalPqxdh.pqxdhKeyIndImpl1KeyReal`, except `.revealDhSecrets` is enabled and returns all
X25519 handshake secret scalars (`ikDhSks`, `spkSks`, `opkSks`, `ekSks`). -/
@[expose] def pqxdhKeyIndImpl1KeyHndl (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp) := QueryImpl.mk fun q =>
  match q with
  | .revealDhSecrets => SignalPqxdh.pqxdhKeyIndImpl false S P .revealDhSecrets
  | q => SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P q

/-- End-of-game HNDL freshness predicate (`useRo := false`): requires every tested initiator and
responder session to remain post-quantum fresh (`s.fresh && s.pqspkHonest`), tolerating classical
DH secret leakage via `.revealDhSecrets` and SPK scalar leakage. -/
@[expose] def allTestedSessionsFreshHndl {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
      !s.tested ||
        SignalPqxdh.isKeyIndInitStillFresh P false st.principals st.spkBundles st.respSessions s) &&
    st.respSessions.all (fun r =>
      !r.tested ||
        SignalPqxdh.isKeyIndRespStillFresh P false st.principals st.spkBundles st.sessions r)

/-- One-key HNDL key-indistinguishability experiment over handshake oracle `ki`: checks HNDL
freshness `allTestedSessionsFreshHndl P finalSt`. -/
@[expose] def pqxdhKeyInd1KeyHndlExpForHandshake (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (A : SignalPqxdh.KeyIndAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := SignalPqxdh.KeyIndState.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (SignalPqxdh.KeyIndState S) ProbComp) + ki
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  if !allTestedSessionsFreshHndl P finalSt then
    let coin ← $ᵗ Bool
    return coin
  else
    return (b' == secb)

/-- One-key HNDL key-indistinguishability experiment with real HKDF (`pqxdhKeyIndImpl1KeyHndl`). -/
@[expose] def pqxdhKeyInd1KeyHndlExp (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (A : SignalPqxdh.KeyIndAdversary S) : ProbComp Bool :=
  pqxdhKeyInd1KeyHndlExpForHandshake S P (pqxdhKeyIndImpl1KeyHndl S P) A

/-- Distinguishing advantage (`boolBias`) of `A` in `pqxdhKeyInd1KeyHndlExp`. -/
@[expose] noncomputable def KeyInd1KeyHndlAdvantage (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives) (A : SignalPqxdh.KeyIndAdversary S) : ℝ≥0∞ :=
  𝒟[pqxdhKeyInd1KeyHndlExp S P A].boolBias

/-- Parametric handshake HNDL bound interface: any `KeyInd` adversary within budget `b` has
`KeyInd1KeyHndlAdvantage ≤ ε_hndl advK`. Designed to compose directly with `HNDL-PROOF-PQXDH`. -/
@[expose] def KeyInd1KeyHndlBoundAt (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (b : SignalPqxdh.QueryBudget) (ε_hndl : SignalPqxdh.KeyIndAdversary S → ℝ≥0∞) : Prop :=
  ∀ (advK : SignalPqxdh.KeyIndAdversary S),
    SignalPqxdh.QueryBounded advK b →
      KeyInd1KeyHndlAdvantage S P advK ≤ ε_hndl advK

/-! ## 2. Forward-secrecy corruption-guarded predicates (`FsGuarded`) and legacy `NoCorr` helpers -/

/-- Query predicate selecting SM `corr-P` queries in `unifSpec + SM.spec`. -/
@[expose] def isSmCorrQuery {St Msg Coins C : Type} :
    (unifSpec + CryptoGames.SM.spec St Msg Coins C).Domain → Bool
  | .inr (.inr _) => true
  | _ => false

/-- An SM adversary computation that issues zero `corr-P` queries (strictly stronger special case
of `SmFsGuarded false`; retained for backward compatibility). -/
@[expose] def SmNoCorr {St Msg Coins C α : Type}
    (oa : AdversaryComp St Msg Coins C α) : Prop :=
  oa.IsQueryBoundP (fun q => isSmCorrQuery (St := St) q = true) 0

/-- Strip all SM `corr-P` queries from an SM computation, answering each with `pure none`
(deprecated helper; HNDL drivers now use `guardPostCorrCli` / `SmFsGuarded` to allow real `corr-P`
Forward Secrecy). -/
@[expose] def stripSmCorr {St Msg Coins C α : Type}
    (oa : AdversaryComp St Msg Coins C α) : AdversaryComp St Msg Coins C α :=
  simulateQ
    (QueryImpl.mk fun q => match q with
      | .inr (.inr _) => pure none
      | q => query (spec := unifSpec + CryptoGames.SM.spec St Msg Coins C) q)
    oa

/-- Forward-secrecy-permitting SM adversary predicate: `SmFsGuarded false oa` permits arbitrary
`transmit`, `chall`, `deliver`, `inject`, AND real `corr-P` queries (returning the actual party
state `some st`!), transitioning `corr` from `false` to `true` when `corr-P` returns `some st`.
Once `corr = true` on that session (monotonic FS-only lockout; zero-DDH SPQR ML-KEM-768 epoch
healing is proved standalone in `Hndl/Spqr/AdapterSeam.lean`), only further `corr-P` or uniform
coin queries occur. -/
@[expose] def SmFsGuarded {St Msg Coins C α : Type} :
    Bool → AdversaryComp St Msg Coins C α → Prop
  | _, .pure _ => True
  | corr, .queryBind q k =>
    match q with
    | .inl _ => ∀ u, SmFsGuarded corr (k u)
    | .inr (.inr _) =>
      SmFsGuarded corr (k none) ∧ ∀ st, SmFsGuarded true (k (some st))
    | .inr (.inl _) =>
      corr = false ∧ ∀ r, SmFsGuarded false (k r)

/-- Default (`none`) response for any SM query `q`. -/
@[expose] def smDefaultResp {St Msg Coins C : Type} :
    (q : (CryptoGames.SM.spec St Msg Coins C).Domain) →
      (CryptoGames.SM.spec St Msg Coins C).Range q
  | .inl (.inl (.inl (.inl _))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

/-- Step handler for `guardPostCorrSm`: forwards all queries while uncorrupted, forwards all
`corr-P` queries (marking the session corrupted when `corr-P` returns `some _`), and answers
subsequent non-`corr` SM queries on that already-corrupted session with `none`. -/
@[expose] def guardPostCorrSmStep {St Msg Coins C : Type} :
    QueryImpl (unifSpec + CryptoGames.SM.spec St Msg Coins C)
      (StateT Bool (AdversaryComp St Msg Coins C)) := QueryImpl.mk fun q =>
  match q with
  | .inl n => StateT.lift (query (spec := unifSpec + CryptoGames.SM.spec St Msg Coins C) (.inl n))
  | .inr (.inr P) => do
    let r ← StateT.lift (query (spec := unifSpec + CryptoGames.SM.spec St Msg Coins C) (.inr (.inr P)))
    if r.isSome then set true
    return r
  | .inr (.inl sq) => do
    let c ← get
    if c then
      return smDefaultResp (St := St) (.inl sq)
    else
      StateT.lift (query (spec := unifSpec + CryptoGames.SM.spec St Msg Coins C) (.inr (.inl sq)))

/-- Wrap an arbitrary SM computation so real `corr-P` queries execute normally (preserving full
Forward Secrecy), while post-corruption non-`corr` queries on that session return `none`. -/
@[expose] def guardPostCorrSm {St Msg Coins C α : Type}
    (oa : AdversaryComp St Msg Coins C α) : AdversaryComp St Msg Coins C α :=
  (simulateQ guardPostCorrSmStep oa).run' false

/-- Query predicate selecting indexed SM `corr-P` queries in `cliGameSpec`. -/
@[expose] def isCliSmCorrQuery {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type} :
    (cliGameSpec S ℓ PQC).Domain → Bool
  | .inr ⟨_, .inr _⟩ => true
  | _ => false

/-- A CLI game adversary that issues zero per-session SM `corr-P` queries (legacy special case). -/
@[expose] def CliNoSmCorr {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (A : CliGameAdversary S ℓ PQC) : Prop :=
  A.run.IsQueryBoundP (fun q => isCliSmCorrQuery q = true) 0

/-- Strip all per-session SM `corr-P` queries from a CLI game adversary (deprecated helper). -/
@[expose] def stripCliSmCorr {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (A : CliGameAdversary S ℓ PQC) : CliGameAdversary S ℓ PQC :=
  ⟨simulateQ
    (QueryImpl.mk fun q => match q with
      | .inr ⟨_, .inr _⟩ => pure none
      | q => query (spec := cliGameSpec S ℓ PQC) q)
    A.run⟩

/-- Per-session Forward-Secrecy predicate on CLI game computations: permits real `corr-P` queries on
every session `i` (updating `corr i := true` when `corr-P` returns `some binState`), while issuing
non-`corr` SM queries on session `i` only while `corr i = false`. -/
@[expose] def CliFsGuarded {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type} :
    (ℕ → Bool) → OracleComp (cliGameSpec S ℓ PQC) α → Prop
  | _, .pure _ => True
  | corr, .queryBind q k =>
    match q with
    | .inr ⟨i, .inr _⟩ =>
      CliFsGuarded corr (k none) ∧
        ∀ st, CliFsGuarded (Function.update corr i true) (k (some st))
    | .inr ⟨i, .inl _⟩ =>
      corr i = false ∧ ∀ r, CliFsGuarded corr (k r)
    | _ => ∀ r, CliFsGuarded corr (k r)

/-- Step handler for `guardPostCorrCli`: forwards all handshake, `startDR`, uniform-coin, and
`corr-P` queries to the CLI driver (recording `corr i := true` when `corr-P` on instance `i`
returns `some _`), and answers subsequent non-`corr` SM queries on that already-corrupted instance
`i` with `bhSmDefaultWithSpqr` (`none`). -/
@[expose] def guardPostCorrCliStep {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type} :
    QueryImpl (cliGameSpec S ℓ PQC) (StateT (ℕ → Bool) (OracleComp (cliGameSpec S ℓ PQC))) :=
  QueryImpl.mk fun q => match q with
  | .inr ⟨i, .inr P⟩ => do
    let r ← StateT.lift (query (spec := cliGameSpec S ℓ PQC) (.inr ⟨i, .inr P⟩))
    if r.isSome then modify (fun c => Function.update c i true)
    return r
  | .inr ⟨i, .inl sq⟩ => do
    let c ← get
    if c i then return bhSmDefaultWithSpqr (.inl sq)
    else StateT.lift (query (spec := cliGameSpec S ℓ PQC) (.inr ⟨i, .inl sq⟩))
  | q => StateT.lift (query (spec := cliGameSpec S ℓ PQC) q)

/-- Wrap a CLI game adversary so that real `corr-P` queries execute normally on `cliRun` (returning
the actual party `BinState` and preserving full Forward Secrecy!), while post-compromise non-`corr`
SM queries on an already-corrupted instance `i` return `none` (matching `cliHndlDrvSMM` exactly). -/
@[expose] def guardPostCorrCli {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (A : CliGameAdversary S ℓ PQC) : CliGameAdversary S ℓ PQC :=
  ⟨(simulateQ guardPostCorrCliStep A.run).run' (fun _ => false)⟩

/-- Query predicate selecting indexed SM `corr-P` queries in `unifSpec + bhTargetGameSpec`. -/
@[expose] def isTargetSmCorrQuery {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type} :
    (unifSpec + bhTargetGameSpec S ℓ PQC).Domain → Bool
  | .inr (.inr ⟨_, .inr _⟩) => true
  | _ => false

/-- A model-target adversary that issues zero per-session SM `corr-P` queries (legacy special case). -/
@[expose] def TargetNoSmCorr {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type}
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α) : Prop :=
  B.IsQueryBoundP (fun q => isTargetSmCorrQuery q = true) 0

/-- Per-session Forward-Secrecy predicate on model-target computations (`bhTargetGameSpec`): permits
real `corr-P` queries on every session `i` (returning the actual `GhostState Bytes` and setting
`corr i := true`), while issuing non-`corr` SM queries on session `i` only while `corr i = false`. -/
@[expose] def TargetFsGuarded {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type} :
    (ℕ → Bool) → OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α → Prop
  | _, .pure _ => True
  | corr, .queryBind q k =>
    match q with
    | .inr (.inr ⟨i, .inr _⟩) =>
      TargetFsGuarded corr (k none) ∧
        ∀ st, TargetFsGuarded (Function.update corr i true) (k (some st))
    | .inr (.inr ⟨i, .inl _⟩) =>
      corr i = false ∧ ∀ r, TargetFsGuarded corr (k r)
    | _ => ∀ r, TargetFsGuarded corr (k r)

/-! ## 3. HNDL CLI & binary-harness drivers -/

/-- HNDL admissibility filter on `KeyIndQuery`: identical to `bhDrvKiQueryOk` except
`.revealDhSecrets` is permitted (`true`). -/
@[expose] def bhHndlDrvKiQueryOk {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (ds : ModelDriverBase S) : SignalPqxdh.KeyIndQuery S → Bool
  | .testSession _ => false
  | .revealDhSecrets => true
  | .initiateOPK _ _ bnd => bnd.opkB?.isSome && bhDrvInitiateIkOk P ds bnd
  | .initiateNoOPK _ _ bnd => bnd.opkB?.isNone && bhDrvInitiateIkOk P ds bnd
  | .acceptOPK _ _ _ hdr | .acceptNoOPK _ _ _ hdr => bhDrvAcceptIkOk ds hdr
  | _ => true

/-- HNDL `KeyInd` oracle handler for the composed CLI driver: identical to `bhDrvKeyInd` except
`.revealDhSecrets` delegates to `SignalPqxdh.pqxdhKeyIndImpl useRo S P .revealDhSecrets`,
exposing all classical X25519 handshake secret scalars. -/
@[expose] def bhHndlDrvKeyInd (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (useRo : Bool := false) : QueryImpl (SignalPqxdh.keyIndSpec S) (BHDrvM S ℓ) := QueryImpl.mk fun q =>
  match q with
  | .revealDhSecrets => StateT.lift (SignalPqxdh.pqxdhKeyIndImpl useRo S P .revealDhSecrets)
  | q => bhDrvKeyInd S ℓ P useRo q

/-- Per-instance SM oracle handler for the zero-DDH HNDL CLI game: permits real Double Ratchet
`corr-P` queries on `cliRun` (returning the actual party `BinState` under standard `SM.corrR`
freshness/R1 rules and preserving full Forward Secrecy across state compromises!). Once a session
instance `i` has been compromised (`gs.tL.isSome = true`), all subsequent non-`corr` SM queries on
THAT already-compromised instance `i` permanently return `bhSmDefaultWithSpqr q` (modeling
FS-only lockout, since zero-DDH in-game SPQR epoch healing is not wired into the Double Ratchet
driver and is instead proved standalone in `Hndl/Spqr/AdapterSeam.lean`); further
`corr-P` queries on `i` and all queries on every other session instance `j ≠ i` continue normally. -/
@[expose] def cliHndlDrvSMM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvMT S l M)) :
    QueryImpl (cliGameDrSpec l (BitVec 512)) (CliDrvMT S l M) := QueryImpl.mk fun ⟨i, q⟩ => do
  let ds ← get
  match ds.instGs[i]? with
  | some (some gs) =>
    if gs.tL.isSome && !(q matches .inr _) then return bhSmDefaultWithSpqr q
    else if !bhDrvInstClean ds.toModelDriverState i then return bhSmDefaultWithSpqr q
    else
      match ds.bhInsts[i]?, ds.instMeta[i]? with
      | some bi, some im =>
        if !im.bobAccepted && bhIsBobRecvSMQuery q && bhInstIkACorrupted ds.toModelDriverState bi then
          let imCorr : ModelDriverInstanceMeta S := { im with bobAccepted := true, ikACorrAtAccept := true }
          set { ds with instMeta := ds.instMeta.set i imCorr }; return bhSmDefaultWithSpqr q
        else
          cliStepLocalSMM S l runM qep decT encT ds i bi im gs q
      | _, _ => return bhSmDefaultWithSpqr q
  | _ =>
    if !bhDrvInstClean ds.toModelDriverState i then return bhSmDefaultWithSpqr q
    else
      match ds.bhInsts[i]?, ds.instMeta[i]? with
      | some bi, some im =>
        if !im.bobAccepted && bhIsBobRecvSMQuery q && bhInstIkACorrupted ds.toModelDriverState bi then
          let imCorr : ModelDriverInstanceMeta S := { im with bobAccepted := true, ikACorrAtAccept := true }
          set { ds with instMeta := ds.instMeta.set i imCorr }; return bhSmDefaultWithSpqr q
        else
          let r ← ext q
          set { ds with instMeta := ds.instMeta.set i (bhMetaAfterSM ds.toModelDriverState bi im q r) }
          return r
      | _, _ => return bhSmDefaultWithSpqr q

/-- Full monadic HNDL CLI driver oracle handler combining uniform coins, `bhHndlDrvKeyInd`,
`cliDrvCtlM`, and `cliHndlDrvSMM`. -/
@[expose] def cliHndlDrvImplM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvMT S l M)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (CliDrvMT S l M) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvMT S l M) +
    QueryImpl.mk (fun q => bhLiftCliM (M := M) (bhHndlDrvKeyInd S l P false q)) +
    cliDrvCtlM S l P runM W mode + cliHndlDrvSMM S l runM qep decT encT ext

/-- `ProbComp` specialization of `cliHndlDrvImplM`. -/
@[expose] def cliHndlDrvImpl (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvM S l)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (CliDrvM S l) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvM S l) +
    QueryImpl.mk (fun q => bhLiftCli (bhHndlDrvKeyInd S l P false q)) +
    cliDrvCtlM S l P (cliRunPure run) W mode + cliHndlDrvSMM S l (cliRunPure run) qep decT encT ext

/-- Run `A` against `cliHndlDrvImpl` from the empty `CliDriverState`. -/
@[expose] def runCliHndlDriver (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvM S l)) (mode : BHDrvMode S)
    (A : CliGameAdversary S l (BitVec 512)) :
    StateT (SignalPqxdh.KeyIndState S) ProbComp (Bool × CliDriverState S l) :=
  (simulateQ (cliHndlDrvImpl S l P run W qep decT encT ext mode) A.run).run {}

/-- Run `A` against `cliHndlDrvImplM` over `WriterT (List Inputs) ProbComp` logging every `Inputs`
passed to `run`. -/
@[expose] def runCliHndlDriverLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvM S l)) (mode : BHDrvMode S)
    (A : CliGameAdversary S l (BitVec 512)) :
    StateT (SignalPqxdh.KeyIndState S) (WriterT (List Inputs) ProbComp)
      (Bool × CliDriverState S l) :=
  (simulateQ (cliHndlDrvImplM S l P (cliRunLogged run) W qep decT encT
    (liftQueryImplStateT2 (n := WriterT (List Inputs) ProbComp) ext) mode) A.run).run {}

/-- Multi-session HNDL CLI security experiment: exposes all X25519 handshake scalars via
`.revealDhSecrets` (keeping PQ-fresh sessions live), permits real Double Ratchet `corr-P` queries
returning the actual party `BinState` (preserving full Forward Secrecy with zero DDH while
permanently locking out subsequent non-`corr` SM queries on that already-compromised instance;
zero-DDH SPQR epoch healing is proved standalone in `Hndl/Spqr/AdapterSeam.lean`), and evaluates HNDL
freshness `allTestedSessionsFreshHndl`. -/
@[expose] def cliPqHndlExp (S : SignalPqxdh.Setup) (run : CliRun) (X : UnreachedPqxdhPrimitives)
    (W : PEParams) (l qep : Nat) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512)) : ProbComp Bool := do
  let P := modelPrims X W
  let b ← $ᵗ Bool
  let ((b', ds), st) ←
    (runCliHndlDriver S l P run W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b) A).run
      (SignalPqxdh.KeyIndState.empty S true)
  if !allTestedSessionsFreshHndl P st then $ᵗ Bool
  else return (b' == b || driverSomeInstanceWon ds.toModelDriverState b)

/-- Input-logged counterpart of `cliPqHndlExp` in `ProbComp (Bool × List Inputs)`. -/
@[expose] def cliPqHndlExpFlagged (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ProbComp (Bool × List Inputs) :=
  WriterT.run do
    let P := modelPrims X W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (runCliHndlDriverLogged S l P run W qep decT encT bhNoExtWithSpqr
        (fun _ _ _ _ _ => some b) A).run (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || driverSomeInstanceWon ds.toModelDriverState b)

/-- Distinguishing advantage (`boolBias`) of `A` in `cliPqHndlExp`. -/
@[expose] noncomputable def CliPqxdhHndlAdvantage (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ℝ≥0∞ :=
  𝒟[cliPqHndlExp S run X W l qep decT encT A].boolBias

/-- Probability in `cliPqHndlExpFlagged` that some logged `run` input satisfies `bad`. -/
@[expose] noncomputable def CliPqxdhHndlFlagProb (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) (bad : Inputs → Prop) : ℝ≥0∞ :=
  Pr{let z ← cliPqHndlExpFlagged S run X W l qep decT encT A}[∃ i ∈ z.2, bad i]

/-- Probability in `cliPqHndlExpFlagged` that some pair of logged 64-byte send-coins tapes forms
a failing honest ML-KEM-768 exchange (`MlKem.KemFailBad`). -/
@[expose] noncomputable def CliKemFailProbHndl (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ℝ≥0∞ :=
  Pr{let z ← cliPqHndlExpFlagged S run X W l qep decT encT
      A}[W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true]

/-- Adds `2 * CliPqxdhHndlFlagProb ... (CliPqxdhExcusedAbort exc run W)` when `exc? = some exc`,
and leaves `bound` unchanged when `exc? = none`. -/
@[expose] noncomputable def withExcusedAbortTermHndl (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) (exc? : Option (Inputs → Prop))
    (bound : ℝ≥0∞) : ℝ≥0∞ :=
  match exc? with
  | none => bound
  | some exc =>
    bound + 2 * CliPqxdhHndlFlagProb S run X W l qep decT encT A
      (CryptoVerification.E2E.CliPqxdhExcusedAbort exc run W)

/-- Full-PCS HNDL-handshake CLI driver (`Dir.cliDrvSMM` with zero post-corruption restriction and
`bhHndlDrvKeyInd` exposing `.revealDhSecrets` on the handshake phase). -/
@[expose] def cliHndlFullPcsDrvImplM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvMT S l M)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (CliDrvMT S l M) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvMT S l M) +
    QueryImpl.mk (fun q => bhLiftCliM (M := M) (bhHndlDrvKeyInd S l P false q)) +
    cliDrvCtlM S l P runM W mode + cliDrvSMM S l runM qep decT encT ext

/-- Full-PCS HNDL-handshake CLI experiment: `.revealDhSecrets` enabled on the handshake phase AND
unmodified `Dir.cliDrvSMM` (full FS + `Δ = 3` PCS with zero post-corruption guard). -/
@[expose] def cliPqHndlFullPcsExp (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ProbComp Bool := do
  let P := modelPrims X W
  let b ← $ᵗ Bool
  let ((b', ds), st) ←
    ((simulateQ (cliHndlFullPcsDrvImplM S l P (cliRunPure run) W qep decT encT bhNoExtWithSpqr
        (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true)
  if !allTestedSessionsFreshHndl P st then $ᵗ Bool
  else return (b' == b || driverSomeInstanceWon ds.toModelDriverState b)

/-- Input-logged counterpart of `cliPqHndlFullPcsExp`. -/
@[expose] def cliPqHndlFullPcsExpFlagged (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ProbComp (Bool × List Inputs) :=
  WriterT.run do
    let P := modelPrims X W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      ((simulateQ (cliHndlFullPcsDrvImplM (M := WriterT (List Inputs) ProbComp) S l P
          (cliRunLogged run) W qep decT encT
          (liftQueryImplStateT2 (m := ProbComp) (n := WriterT (List Inputs) ProbComp)
            (bhNoExtWithSpqr : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvM S l)))
          (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || driverSomeInstanceWon ds.toModelDriverState b)

/-- Distinguishing advantage (`boolBias`) of `A` in `cliPqHndlFullPcsExp`. -/
@[expose] noncomputable def CliPqxdhHndlFullPcsAdvantage (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ℝ≥0∞ :=
  𝒟[cliPqHndlFullPcsExp S run X W l qep decT encT A].boolBias

/-- Flag probability in `cliPqHndlFullPcsExpFlagged`. -/
@[expose] noncomputable def CliPqxdhHndlFullPcsFlagProb (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) (bad : Inputs → Prop) : ℝ≥0∞ :=
  Pr{let z ← cliPqHndlFullPcsExpFlagged S run X W l qep decT encT A}[∃ i ∈ z.2, bad i]

/-- Send-tape KEM failure probability in `cliPqHndlFullPcsExpFlagged`. -/
@[expose] noncomputable def CliKemFailProbHndlFullPcs (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ℝ≥0∞ :=
  Pr{let z ← cliPqHndlFullPcsExpFlagged S run X W l qep decT encT
      A}[W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true]

/-- HNDL projected CLI driver (`BHDrvM S ℓ`, mirroring `cliDrvImpl` with `bhHndlDrvKeyInd`). -/
@[expose] def cliHndlDrvImplProj (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S ℓ (BitVec 512)) (BHDrvM S ℓ) :=
  QueryImpl.mk fun q => match q with
  | .inl (.inl (.inr .revealDhSecrets)) =>
    StateT.lift (SignalPqxdh.pqxdhKeyIndImpl false S P .revealDhSecrets)
  | q => cliDrvImpl S ℓ P run W qep decT encT ext mode q

/-- Send-coin-logged HNDL projected CLI driver (`StateT ModelDriverState (StateT KeyIndState CoinLogM)`). -/
@[expose] def cliHndlDrvImplCoinLogged (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S ℓ (BitVec 512))
      (StateT (ModelDriverState S ℓ) (StateT (SignalPqxdh.KeyIndState S) CoinLogM)) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (ModelDriverState S ℓ) (StateT (SignalPqxdh.KeyIndState S) CoinLogM)) +
    liftQueryImplStateT2 (n := CoinLogM) (bhHndlDrvKeyInd S ℓ P false) +
    liftQueryImplStateT2 (n := CoinLogM) (cliDrvCtl S ℓ P run W mode) +
    cliDrvSMCoinLogged S ℓ run W qep decT encT (liftQueryImplStateT2 (n := CoinLogM) ext)

/-- Send-coin-logged HNDL projected CLI experiment (evaluated on `guardPostCorrCli A`, permitting
real `corr-P` Forward Secrecy). -/
@[expose] def cliPqHndlExpProjCoinLogged (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let P := modelPrims X W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      ((simulateQ (cliHndlDrvImplCoinLogged S ℓ P run W qep decT encT bhNoExtWithSpqr
          (fun _ _ _ _ _ => some b)) (guardPostCorrCli A).run).run {}).run
        (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || driverSomeInstanceWon ds b)

/-- Send-coin-logged full-PCS HNDL projected CLI experiment (evaluated directly on `A`). -/
@[expose] def cliPqHndlFullPcsExpProjCoinLogged (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let P := modelPrims X W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      ((simulateQ (cliHndlDrvImplCoinLogged S ℓ P run W qep decT encT bhNoExtWithSpqr
          (fun _ _ _ _ _ => some b)) A.run).run {}).run
        (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || driverSomeInstanceWon ds b)

/-- HNDL Clause-2 bad-KEM event experiment on `cliHndlDrvImplProj` (at `guardPostCorrCli A`). -/
@[expose] def cliHndlRunBadKemExp (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (run : CliRun) (W : PEParams) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let ((_, ds), st) ←
    ((simulateQ (cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr
        (fun _ _ _ _ _ => some b)) (guardPostCorrCli A).run).run {}).run
      (SignalPqxdh.KeyIndState.empty S true)
  return cliClause2BadKemBool S P st ds

/-- Full-PCS HNDL Clause-2 bad-KEM event experiment on `cliHndlDrvImplProj` (directly on `A`). -/
@[expose] def cliHndlFullPcsRunBadKemExp (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (run : CliRun) (W : PEParams) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let ((_, ds), st) ←
    ((simulateQ (cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr
        (fun _ _ _ _ _ => some b)) A.run).run {}).run
      (SignalPqxdh.KeyIndState.empty S true)
  return cliClause2BadKemBool S P st ds

/-! ## 4. Model-side HNDL drivers, tracked experiments, and shallow reductions -/

/-- Model-state HNDL E2E driver over `BHE2EDrvState S ℓ` with `bhHndlDrvKiQueryOk`. -/
@[expose] def cliHndlE2EDrvImplWith {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ) ProbComp) := QueryImpl.mk fun q =>
  match q with
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σ ← get
    if !bhHndlDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← liftM ((ki kq).run σ.st)
      set (bhE2EMirror { σ with st := st' } kq kr)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σ ← get
    let (idx?, σ') ← liftM (compositionLocalStart ki C K (some σ.b) σ sid)
    set σ'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σ ← get
    let (sr, σ') ← liftM (bhE2EStepLocalSm C K qep decT encT σ i sq)
    set σ'
    return bhUnpackSmResp sq sr

/-- Send-coin-logged model-state HNDL E2E driver. -/
@[expose] def cliHndlE2EDrvImplWithCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ) CoinLogM) := QueryImpl.mk fun q =>
  match q with
  | .inl n => liftM (liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) : CoinLogM _)
  | .inr (.inl (.inl kq)) => do
    let σ ← get
    if !bhHndlDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← StateT.lift (liftM ((ki kq).run σ.st))
      set (bhE2EMirror { σ with st := st' } kq kr)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σ ← get
    let (idx?, σ') ← StateT.lift (liftM (compositionLocalStart ki C K (some σ.b) σ sid))
    set σ'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σ ← get
    let (sr, σ') ← StateT.lift (bhE2EStepLocalSmCoinLogged C K qep decT encT σ i sq)
    set σ'
    return bhUnpackSmResp sq sr

/-- Send-coin-logged model-state HNDL E2E experiment with HNDL freshness. -/
@[expose] def cliHndlE2EExpWithKiCoinLogged (secb : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let (b', σ) ←
      (simulateQ (cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT) B).run
        { b := b, st := SignalPqxdh.KeyIndState.empty S secb }
    if !allTestedSessionsFreshHndl P σ.st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || bhE2EDrvWon σ b)

/-- Session-tracked HNDL model driver over `BHE2EDrvState S ℓ × List τ`. -/
@[expose] def bhE2EHndlDrvImplWithSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ × List τ) ProbComp) := QueryImpl.mk fun q =>
  match q with
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σH ← get
    let σ := σH.1
    if !bhHndlDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← liftM ((ki kq).run σ.st)
      set (bhE2EMirror { σ with st := st' } kq kr, σH.2)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σH ← get
    let (idx?, σH') ← liftM (bhE2ELocalStartSessionTracked T.init ki C K (some σH.1.b) σH sid)
    set σH'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σH ← get
    let (sr, σH') ← liftM (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)
    set σH'
    return bhUnpackSmResp sq sr

/-- Session-tracked HNDL model experiment with HNDL freshness. -/
@[expose] def bhE2EHndlExpWithKiSessionTracked {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (b', σH) ←
    (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) B).run
      ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])
  if !allTestedSessionsFreshHndl P σH.1.st then $ᵗ Bool
  else return (b' == b || bhE2EDrvWon σH.1 b)

/-- Finish helper for `bhHndlPrefixRedWithSessionTracked` using `allTestedSessionsFreshHndl`. -/
@[expose] def bhHndlShallowFinishPrefix {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (σ : BHE2EDrvState S ℓ) (b' flip : Bool) : ProbComp Bool := do
  if !σ.paused then return false
  else if !allTestedSessionsFreshHndl P σ.st then
    let coin ← ($ᵗ Bool : ProbComp Bool)
    return (coin ^^ flip)
  else
    let out := if bhE2EDrvWon σ true then true else if bhE2EDrvWon σ false then false else b'
    return (out ^^ flip)

/-- Shallow HNDL `KeyInd` reduction handler forwarding admissible queries (including
`.revealDhSecrets`) to the external `KeyInd` oracle. -/
@[expose] def bhHndlKindHandleWithSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (q : BHTargetQuery S ℓ (BitVec 512)) :
    OracleComp (unifSpec + SignalPqxdh.keyIndSpec S)
      (BHTargetResp ℓ × (BHE2EDrvState S ℓ × List τ)) :=
  match q with
  | .inl (.inl kq) =>
    if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then
      return (.inl (.inl .noneResp), σH)
    else if bhKiRefusedByInstMeta σH.1.instMeta kq then
      return (.inl (.inl .noneResp), σH)
    else do
      let kr ← (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr kq)) :
        OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _)
      return (.inl (.inl kr), (bhE2EMirror σH.1 kq kr, σH.2))
  | .inl (.inr sid) =>
    match bhE2EGuard σH.1 sid with
    | none => return (.inl (.inr none), σH)
    | some (_, _, (u, j)) => do
      let ts ← (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr (.testSession sid))) :
        OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _)
      match ts with
      | .drKeyResp dk =>
        let sk ← (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr (.revealSpkSk u j))) :
          OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _)
        let bv ← bhLiftP (G := SignalPqxdh.keyIndSpec S) ($ᵗ BitVec 256 : ProbComp (BitVec 256))
        let (idx?, σ') := bhE2EFinishStartSpk C K (some σH.1.b) σH.1 sid (.drKeyResp dk) sk bv
        let tracks' := match idx? with
          | some _ => σH.2 ++ [T.init (bhKeySOf dk bv)]
          | none => σH.2
        return (.inl (.inr idx?), (σ', tracks'))
      | _ => return (.inl (.inr none), σH)
  | .inr (i, sq) => do
    let res ← bhLiftP (G := SignalPqxdh.keyIndSpec S)
      (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)
    return (.inr res.1, res.2)

/-- Shallow HNDL `KeyInd` reduction for Hop 1 (`secb = true` vs `secb = false`). -/
@[expose] def bhHndlKindRedWithSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    BhShallowRed (bhTargetGameSpec S ℓ (BitVec 512))
      (unifSpec + SignalPqxdh.keyIndSpec S)
      Unit Bool Unit Bool (BHE2EDrvState S ℓ × List τ) where
  init _ := do
    let drvH ← bhLiftP (G := SignalPqxdh.keyIndSpec S)
      (do let b ← ($ᵗ Bool : ProbComp Bool)
          return (({ b := b } : BHE2EDrvState S ℓ), ([] : List τ)))
    return ((), drvH)
  impl := bhShallowImplOfHandle bhTargetQenc bhTargetRdec
    (bhHndlKindHandleWithSessionTracked T P C K qep decT encT)
  finish drvH aOut := pure (aOut == drvH.1.b || bhE2EDrvWon drvH.1 drvH.1.b)

/-- Stage-1 non-control step for the HNDL prefix reduction. -/
@[expose] def bhHndlShallowStepPreNonCtlSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (q : BHTargetQuery S ℓ (BitVec 512)) :
    ProbComp (BHTargetResp ℓ × (BHE2EDrvState S ℓ × List τ)) := do
  match q with
  | .inl (.inl kq) =>
    let σ := σH.1
    if !bhHndlDrvKiQueryOk P σ.toModelDriverBase kq then
      return (.inl (.inl .noneResp), σH)
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return (.inl (.inl .noneResp), σH)
    else
      let (kr, st') ← (ki kq).run σ.st
      return (.inl (.inl kr), (bhE2EMirror { σ with st := st' } kq kr, σH.2))
  | .inl (.inr _) => return (.inl (.inr none), σH)
  | .inr (i, sq) =>
    let (sr, σH') ← bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq
    return (.inr sr, σH')

/-- Stage-2 local step for the HNDL prefix reduction. -/
@[expose] def bhHndlShallowStepPostLocalSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (q : BHTargetQuery S ℓ (BitVec 512)) :
    ProbComp (BHTargetResp ℓ × (BHE2EDrvState S ℓ × List τ)) := do
  match q with
  | .inl (.inl kq) =>
    let σ := σH.1
    if !bhHndlDrvKiQueryOk P σ.toModelDriverBase kq then
      return (.inl (.inl .noneResp), σH)
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return (.inl (.inl .noneResp), σH)
    else
      let (kr, st') ← (ki kq).run σ.st
      return (.inl (.inl kr), (bhE2EMirror { σ with st := st' } kq kr, σH.2))
  | .inl (.inr sid) =>
    let (idx?, σH1) ← bhE2ELocalStartSessionTracked T.init ki C K (some false) σH sid
    return (.inl (.inr idx?), σH1)
  | .inr (i, sq) =>
    let (sr, σH') ← bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq
    return (.inr sr, σH')

/-- Stage-1 handler of `bhHndlPrefixRedWithSessionTracked`. -/
@[expose] def bhHndlPrefixHandlePreWithSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ)
    (drv : BHE2EDrvState S ℓ × List τ) (q : BHTargetQuery S ℓ (BitVec 512)) :
    OracleComp (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      ((BHTargetResp ℓ × (BHE2EDrvState S ℓ × List τ)) ⊕
        (BHPrefixCtx × (Option ℕ × (BHE2EDrvState S ℓ × List τ)))) :=
  match q with
  | .inl (.inl kq) => do
    let res ← bhLiftP (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (bhHndlShallowStepPreNonCtlSessionTracked T P ki C K qep decT encT drv (.inl (.inl kq)))
    return .inl res
  | .inl (.inr sid) => do
    let res ← bhLiftP (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (bhShallowStepPreCtlSessionTracked T.init ki C K k drv sid)
    match res with
    | .inl ans => return .inl (.inl (.inr ans.1), ans.2)
    | .inr ctxAndDrv => return .inr ctxAndDrv
  | .inr iSq => do
    let res ← bhLiftP (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (bhHndlShallowStepPreNonCtlSessionTracked T P ki C K qep decT encT drv (.inr iSq))
    return .inl res

/-- Stage-2 handler of `bhHndlPrefixRedWithSessionTracked`. -/
@[expose] def bhHndlPrefixHandlePostWithSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ)
    (drv : BHE2EDrvState S ℓ × List τ) (q : BHTargetQuery S ℓ (BitVec 512)) :
    OracleComp (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (BHTargetResp ℓ × (BHE2EDrvState S ℓ × List τ)) :=
  match q with
  | .inl kiOrCtl =>
    bhLiftP (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (bhHndlShallowStepPostLocalSessionTracked T P ki C K qep decT encT drv (.inl kiOrCtl))
  | .inr (i, sq) =>
    match bhShallowCheckExtSm k drv.1 i sq with
    | .inl _ =>
      bhLiftP (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (bhHndlShallowStepPostLocalSessionTracked T P ki C K qep decT encT drv (.inr (i, sq)))
    | .inr sq' => do
      let r ← (liftM
        ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).query
          (.inr sq')) :
        OracleComp (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) _)
      let (resp, σ1) := bhShallowCommitExtSm k drv.1 sq' (bhPackSmResp sq' r)
      return (resp, (σ1, drv.2))

/-- Shallow two-stage HNDL session-tracked prefix reduction over `T` and `ki`. -/
@[expose] def bhHndlPrefixRedWithSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) :
    BhShallowTwoStageRed (bhTargetGameSpec S ℓ (BitVec 512))
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (BHTargetQuery S ℓ (BitVec 512)) (BHTargetResp ℓ)
      Unit Unit Bool BHPrefixCtx Bool Bool (BHE2EDrvState S ℓ × List τ) (Option ℕ) where
  qenc := bhTargetQenc
  rdec := bhTargetRdec
  init _ := pure ((), ({}, []))
  handlePre := bhHndlPrefixHandlePreWithSessionTracked T P ki C K qep decT encT k
  chDone _ _ := pure { idA := bhIdKeyOf [], idB := bhIdKeyOf [], spkCoins := 0 }
  resume σH p flip := pure (.inl (.inr p), ({ σH.1 with b := flip }, σH.2))
  handlePost := bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k
  finish σH b' flip :=
    bhLiftP (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (bhHndlShallowFinishPrefix P σH.1 b' flip)

/-! ## 5. Zero-DDH pre-compromise session security bounds -/

/-- Zero-DDH Figure 8 authentication mixture bound (only `tL = none`, no `CKA.advantage`). -/
@[expose] noncomputable def fig8MixHndlAuthV1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (Z : Crypto) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (oa : ProbComp α)
    (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv := fun o => (R o).simFig8.eval (fun _ => A o) ()
  let challAdv := fun o => (R o).fig8.challSim.eval (fun _ => simAdv o) ()
  2 * ((∑ t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
      (2 * (rootPRNG Z.F encPt).advantage
          (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGAuth none t).eval (fun _ => challAdv o) ())
        + ∑ j ∈ Finset.range (q + 1),
            fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
              (fun stage la o =>
                ((R o).fig8.redFSAuth stage la j none t).eval (fun _ => challAdv o) ())))
    + 8 * macForgeryTerm Z q)

/-- Zero-DDH Figure 8 privacy mixture bound (only `tL = none`, no `CKA.advantage`). -/
@[expose] noncomputable def fig8MixHndlPrivV1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (Z : Crypto) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (oa : ProbComp α)
    (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv := fun o => (R o).simFig8.eval (fun _ => A o) ()
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    let privAdv := fun o => ((R o).fig8.privRedB i).eval (fun _ => simAdv o) ()
    (2 * (rootPRNG Z.F encPt).advantage
        (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGPriv none i).eval (fun _ => privAdv o) ())
      + fsAeadMixtureBound Z protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
          (fun o => ((R o).fig8.redFSPriv i).eval (fun _ => privAdv o) ())
      + 2 * fsAeadMixtureBound Z protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
          (fun o => ((R o).fig8.redFSPrivCoin i).eval (fun _ => privAdv o) ()))

/-- Zero-DDH uniform-start mixture bound (no `CKA.advantage` and no `hiddenSaltMixtureBound`). -/
@[expose] noncomputable def uniformStartHndlMixtureBound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (Z : Crypto) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α)
    (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  2 * fig8MixHndlAuthV1 Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
      (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
    + fig8MixHndlPrivV1 Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
      (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
    + 2 * refineConst Z Dh encPt q qep δ
    + 2 * ((rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prefixPrgAvg oa fun o =>
            (R o).epoch0Red.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)))
        + q * eps0IdealUnit Z.F)
    + 2 * (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
        (prefixPrgAvg oa fun o =>
          (R o).uniformStartRed.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)))

/-- Zero-DDH single-session pre-compromise security bound (using `rootPRNG`, `lChainPRG`,
`lSaltPRF32`, `lWire`, `rootKdfAsPrg`, `extractPRF`, `expandPRG` and statistical terms only). -/
@[expose] noncomputable def sessionHndlAdvantageBound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let R := fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  let Rspk := fun o => (R o).spk
  uniformStartHndlMixtureBound C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R A
    + 2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => evalSpkLeakRed (Rspk o).spkLeakRed (s o) (A o)))
    + 2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          evalSpkLeakRedU (Rspk o).spkLeakRedU
            (fun x => evalSpkLeakRed (Rspk o).spkLeakRed x (A o))))
    + 2 * (epoch0ChainForgeryTerm C.F q
        + (∑ j ∈ Finset.range spkSwapHybridCount,
            ((expandPRG C.F).prgAdvantage
                (prefixPrgAvg oa (fun o => evalSpkSwapPrgHybrid ((Rspk o).hop2PrgRedK j) (s o) (A o)))
              + (extractPRF C.F encPt).prfAdvantage
                (prefixPrfAvg oa (fun o => evalSpkSwapPrfHybrid ((Rspk o).hop2PrfRedK j) (s o) (A o)))))
        + hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q
        + spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

/-- The 7 symmetric/KDF primitive insecurity bounds for pre-compromise HNDL sessions —
intentionally omitting any `cka` (DDH) field! -/
structure SessHndlInSecValues where
  prng : ℝ≥0∞
  chainPrg : ℝ≥0∞
  saltPrf : ℝ≥0∞
  wireOtcca : ℝ≥0∞
  rootPrg : ℝ≥0∞
  extractPrf : ℝ≥0∞
  expandPrg : ℝ≥0∞

/-- Bundle of adversary-class / resource predicates restricting the 7 symmetric/KDF primitives
entering `sessionHndlAdvantageBound`.

Parameterizing `SessHndlPrimitiveBounds` by `cls : SessHndlAdvClasses Pt ℓ` eliminates unbounded
`∀ B` quantification over arbitrary `OracleComp` adversaries: on concrete deterministic primitives
(such as `realPEParams.C`: SHA-256, SHA-512, AES-256), an unbounded `OracleComp` adversary can
brute-force 256-bit keys with zero oracle queries, forcing every field of `E : SessHndlInSecValues`
to `≈ 1` and rendering concrete scalar headlines vacuous. Concrete instantiations can populate
`cls` either with Word-RAM `(w, T, D, q)` resource classes (aligning directly with
`SessMPrimOracleAdvRAMWithin` / `SessMPrimPrgAdvRAMWithin` cost lifting) or with the exact finite
family of reductions constructed in `sessionHndlAdvantageBound`. -/
structure SessHndlAdvClasses (Pt : Type) (ℓ : ℕ) where
  prng : PRFPRNG.Adversary (BitVec 256) Pt (BitVec 256) → Prop
  chainPrg : ℕ → PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop
  saltPrf : MACScheme.PRFAdversary Salt32 DerivedMessageKeys → Prop
  wireOtcca : WireAEAD.WireAdversary SerializedIdentityKeys SignalHeader (Plain ℓ)
    (List (BitVec 8)) (BitVec 64) → Prop
  rootPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop
  extractPrf : MACScheme.PRFAdversary Pt (BitVec 256) → Prop
  expandPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop

/-- Predicate asserting that `E` dominates the 7 symmetric/KDF primitive advantages on
`(C, encPt, ℓ)` restricted to the adversary classes `cls : SessHndlAdvClasses Pt ℓ`.
Every quantifier is guarded by `cls.<prim>` — there is no unbounded `∀ B` quantification over
arbitrary `OracleComp` adversaries. -/
@[expose] def SessHndlPrimitiveBounds {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (encPt : Pt → Bytes) (ℓ : ℕ)
    (cls : SessHndlAdvClasses Pt ℓ) (E : SessHndlInSecValues) : Prop :=
  (∀ B, cls.prng B → (rootPRNG C.F encPt).advantage B ≤ E.prng) ∧
  (∀ n B, cls.chainPrg n B → (lChainPRG C.F n).prgAdvantage B ≤ E.chainPrg) ∧
  (∀ B, cls.saltPrf B → (lSaltPRF32 C.F).prfAdvantage B ≤ E.saltPrf) ∧
  (∀ B, cls.wireOtcca B → (lWire C protoSignalCodec ℓ).wireOtccaAdvantage B ≤ E.wireOtcca) ∧
  (∀ B, cls.rootPrg B → (rootKdfAsPrg C.F (encPt 0)).prgAdvantage B ≤ E.rootPrg) ∧
  (∀ B, cls.extractPrf B → (extractPRF C.F encPt).prfAdvantage B ≤ E.extractPrf) ∧
  (∀ B, cls.expandPrg B → (expandPRG C.F).prgAdvantage B ≤ E.expandPrg)

/-- Membership of all FS-AEAD authentication mixture reductions (at fuel `qR`) in `cls`. -/
@[expose] def FsAuthRedsInClasses {Pt : Type} [DecidableEq Pt] {α : Type} (C : Crypto)
    (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (qR : ℕ)
    (Rfs : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idOf o))
    (F : Bool → Bool → α → FsAdv Pt ℓ)
    (cls : SessHndlAdvClasses Pt ℓ) : Prop :=
  ∀ j < fsSlotCount qR,
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    cls.chainPrg (m / 2)
      (prefixPrgAvg oa fun o =>
        fun mt =>
          evalTwoStage1 ((Rfs o).prgRedAuth m) qR false
            (fun _ => pubToADCosted (Rfs o) (F false la o)) mt) ∧
    cls.saltPrf
      (prefixPrfAvg oa fun o =>
        (Rfs o).lSaltRed.eval
          (fun _ => ((Rfs o).slotSaltRed m).eval
            (fun _ => multiSlotAdvAuthCosted qR (Rfs o) la (F false la o)) ()) ()) ∧
    cls.wireOtcca
      (prefixWireAvg oa fun o =>
        (Rfs o).lWireRed.eval
          (fun _ => ((Rfs o).slotWireRed m).eval
            (fun _ => multiSlotAdvAuthCosted qR (Rfs o) la (F true la o)) ()) ())

/-- Membership of all FS-AEAD privacy mixture reductions (at fuel `qR`) in `cls`. -/
@[expose] def FsMixRedsInClasses {Pt : Type} [DecidableEq Pt] {α : Type} (C : Crypto)
    (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (qR : ℕ)
    (Rfs : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idOf o))
    (F : α → FsAdv Pt ℓ)
    (cls : SessHndlAdvClasses Pt ℓ) : Prop :=
  ∀ j < fsSlotCount qR,
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    cls.chainPrg (m / 2)
      (prefixPrgAvg oa fun o =>
        fun mt =>
          evalTwoStage1 ((Rfs o).prgRedZero m) qR false
            (fun _ => pubToADCosted (Rfs o) (F o)) mt) ∧
    cls.saltPrf
      (prefixPrfAvg oa fun o =>
        (Rfs o).lSaltRed.eval
          (fun _ => ((Rfs o).slotSaltRed m).eval
            (fun _ => multiSlotAdvCosted qR (Rfs o) la (F o)) ()) ()) ∧
    cls.wireOtcca
      (prefixWireAvg oa fun o =>
        (Rfs o).lWireRed.eval
          (fun _ => ((Rfs o).slotWireRed m).eval
            (fun _ => multiSlotAdvCosted qR (Rfs o) la (F o)) ()) ())

/-- Membership of every explicit symmetric/KDF reduction appearing in
`sessionHndlAdvantageBound` in the adversary classes `cls : SessHndlAdvClasses Pt ℓ`.

Together with `SessHndlPrimitiveBounds C encPt ℓ cls E`, this avoids unbounded `∀ B`
quantification on concrete deterministic primitives and aligns directly with both Word-RAM
`(w, T, D, q)` cost lifting and exact finite-reduction instantiation. -/
@[expose] def SessHndlRedsInClasses {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (cls : SessHndlAdvClasses Pt ℓ) : Prop :=
  let R := fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  let Rspk := fun o => (R o).spk
  let A' := fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)
  let qR := min (2 * q) (q + 2)
  let simAdv := fun o => (R o).simFig8.eval (fun _ => A' o) ()
  let challAdv := fun o => (R o).fig8.challSim.eval (fun _ => simAdv o) ()
  (∀ t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
    cls.prng
      (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGAuth none t).eval (fun _ => challAdv o) ()) ∧
    ∀ j < q + 1,
      FsAuthRedsInClasses C ℓ oa qR (fun o => (R o).fs)
        (fun stage la o => ((R o).fig8.redFSAuth stage la j none t).eval (fun _ => challAdv o) ())
        cls) ∧
  (∀ i < (qep + 1) + 1,
    let privAdv := fun o => ((R o).fig8.privRedB i).eval (fun _ => simAdv o) ()
    cls.prng
      (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGPriv none i).eval (fun _ => privAdv o) ()) ∧
    FsMixRedsInClasses C ℓ oa qR (fun o => (R o).fs)
      (fun o => ((R o).fig8.redFSPriv i).eval (fun _ => privAdv o) ()) cls ∧
    FsMixRedsInClasses C ℓ oa qR (fun o => (R o).fs)
      (fun o => ((R o).fig8.redFSPrivCoin i).eval (fun _ => privAdv o) ()) cls) ∧
  cls.rootPrg
    (prefixPrgAvg oa fun o => (R o).epoch0Red.eval (fun _ => A' o)) ∧
  cls.rootPrg
    (prefixPrgAvg oa fun o => (R o).uniformStartRed.eval (fun _ => A' o)) ∧
  cls.extractPrf
    (prefixPrfAvg oa fun o => evalSpkLeakRed (Rspk o).spkLeakRed (s o) (A o)) ∧
  cls.extractPrf
    (prefixPrfAvg oa fun o =>
      evalSpkLeakRedU (Rspk o).spkLeakRedU
        (fun x => evalSpkLeakRed (Rspk o).spkLeakRed x (A o))) ∧
  (∀ j < spkSwapHybridCount,
    cls.expandPrg
      (prefixPrgAvg oa fun o => evalSpkSwapPrgHybrid ((Rspk o).hop2PrgRedK j) (s o) (A o)) ∧
    cls.extractPrf
      (prefixPrfAvg oa fun o => evalSpkSwapPrfHybrid ((Rspk o).hop2PrfRedK j) (s o) (A o)))

/-- Multi-session reduction-membership predicate: asserts that for every session slot `k < qStart`
and challenge bit `flip : Bool`, every explicit symmetric/KDF reduction extracted around the
`k`-th HNDL prefix reduction `bhHndlPrefixRedWithSessionTracked` lies in `cls`. -/
@[expose] def MultiSessHndlRedsInClasses {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (cls : SessHndlAdvClasses Pt ℓ) : Prop :=
  let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
  let ki := pqxdhKeyIndImpl1KeyHndl S P
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  ∀ k < qStart, ∀ flip : Bool,
    SessHndlRedsInClasses ℓ D C K Dh encPt encT decT (min qep (qs k + 4)) (qs k)
      (stageOneAsProbComp
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
          (fun _ => B) () qTot false))
      (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
      (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
        o.2 flip qTot false)
      cls

/-- Scalar FS-AEAD slot-sum bound using only `chainPrg`, `saltPrf`, and `wireOtcca`. -/
@[expose] noncomputable def fsSlotScalarBoundHndl (qR : ℕ) (E : SessHndlInSecValues) : ℝ≥0∞ :=
  2 * ∑ _k ∈ Finset.range (fsSlotCount qR), (E.chainPrg + 2 * E.saltPrf + E.wireOtcca)

/-- Scalar FS-AEAD privacy bound (`fsSlotScalarBoundHndl` + `4 * qd * macForgeryProb`). -/
@[expose] noncomputable def fsPrivScalarBoundHndl (C : Crypto) (qR qd : ℕ)
    (E : SessHndlInSecValues) : ℝ≥0∞ :=
  fsSlotScalarBoundHndl qR E + 4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

/-- Scalar zero-DDH Figure 8 authentication bound (`tL = none` only, zero CKA). -/
@[expose] noncomputable def fig8AuthHndlScalarBound (C : Crypto) (qep q : ℕ)
    (E : SessHndlInSecValues) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ((∑ _t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
      (2 * E.prng + ∑ _j ∈ Finset.range (q + 1), fsSlotScalarBoundHndl qR E))
    + 8 * macForgeryTerm C q)

/-- Scalar zero-DDH Figure 8 privacy bound (`tL = none` only, zero CKA). -/
@[expose] noncomputable def fig8PrivHndlScalarBound (C : Crypto) (qep q : ℕ)
    (E : SessHndlInSecValues) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ∑ _i ∈ Finset.range ((qep + 1) + 1),
    (2 * E.prng + fsPrivScalarBoundHndl C qR q E + 2 * fsPrivScalarBoundHndl C qR q E)

/-- Closed-form zero-DDH pre-compromise scalar session bound over the 7 symmetric/KDF bounds `E`. -/
@[expose] noncomputable def sessionHndlScalarBound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (E : SessHndlInSecValues) : ℝ≥0∞ :=
  (2 * fig8AuthHndlScalarBound C qep q E +
      fig8PrivHndlScalarBound C qep q E +
      2 * refineConst C Dh encPt q qep δ +
      2 * (E.rootPrg + q * eps0IdealUnit C.F) +
      2 * E.rootPrg) +
    2 * E.extractPrf +
    2 * E.extractPrf +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ _j ∈ Finset.range spkSwapHybridCount, (E.expandPrg + E.extractPrf)) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

end Computational.Proofs.Hndl.CompCli.Defs
