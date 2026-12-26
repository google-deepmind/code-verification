/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.HeadlineKeygenClean
public import Computational.Specifications.LibsignalCli.HndlKeygenBudgets
public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Specifications.Assumptions.KemCorrect

/-!
# Deployment Parameters, Primitive Bounds, and Process Well-Behavedness for `libsignal-cli`

**Trusted: the statement.**

Shared definitions for the `libsignal-cli` computational security statements in
`Computational/Specifications/LibsignalCli/ReadableHeadlines.lean` and `ConcreteBenchmark.lean`:
1. **Deployment geometry (`KeygenDeployment`):** `keygen`-realizable setup parameters, message
   length, epoch depth, and query bounds, with no cryptographic or statistical assumptions.
2. **Word-RAM budgets and adversaries (`KeygenWordRAMBudget`, `KeygenWordRAMAdversary`,
   `KeygenHndlWordRAMBudget`, `KeygenHndlWordRAMAdversary`):** resource and query admissibility,
   keeping substantive threat-model restrictions (`CliHonestSendCoins` and Clause 2's wire-length
   cap `ramWireMax`) explicit on the statements. Note that `KeygenHndlWordRAMAdversary` uses the
   uniform per-query answer allowance `sessionGameAnsBound d.msgLen d.maxEpochs budget.n`
   (`≥ budget.n + 2 ^ 28` bits on every oracle query, charging `≥ 2 ^ 22` Word-RAM steps/query at
   `w = 64`), whereas `KeygenWordRAMAdversary` uses the tighter per-query `cliKeygenGameAnsBudget`.
3. **Advantage, divergence, and primitive aliases:** `CliAdvantage`, `SampleNttDivergenceProb`,
   `HkdfSharedRoSoundness_MPrim`, `AllSessionsBound`, and the `MPrim`-augmented PQXDH insecurity
   terms (plus their standard-model post-quantum HNDL counterparts `CliHndlAdvantage`,
   `SampleNttDivergenceProbHndl`, `InSec_Kyber1024_KemIndCca_MPrim`, `InSec_HKDF_Prf_MPrim`, and
   `AllSessionsHndlBound`).
4. **Process well-behavedness (`CliProcessWellBehaved`):** `keygen` totality, process-boundary
   silence and totality on game-reachable traces, and honest 5-call plaintext roundtrip liveness.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace CryptoVerification.LibsignalCli.Readable

open Arm64.Process (ElfImage)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ramLinkFactor ramWireMax)
open MainSecurity.Complexity (AdmissibleBudget CliAdvice)
open SignalPqxdh (KyberNoiseGap Primitives QueryBudget Setup kemHonestExchangeFails
  pqxdhKeyIndBoundActive sampleKemKeyGen)
open SignalPqxdh.Security (gdhPrimQueryBudget gdhQueryBudget kemDecapsFailureTermActive
  primQueryBudget)
open SignalPqxdh.Security.Abstract (pqxdhTimeH)
open CryptoGames (Party)
open CryptoGames.HMAC (ShaState keyToBytes32)
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalAead (SerializedIdentityKeys)
open CryptoGames.Ratchet (expandPRG)
open CryptoGames.Ratchet.LibsignalSim (wireMacVerifiesTest)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.SignalSession (CliReachesSampleNttStuckKeygen CliRun Cmd Inputs Outcome
  cliRun identityFile publicIdentityKeyFile realPEParamsWithKeygen)
open CryptoVerification.E2E (
  CliGameAdversary CliGameAdversaryPerInstanceBounded CliHonestSendCoins
  CliKeygenExcusedAbort CliPqxdhHndlWithKeygenAdvantage CliPqxdhHndlWithKeygenFlagProb
  CliPqxdhWithKeygenAdvantage CliPqxdhWithKeygenFlagProb
  SetupMatchesKeygen cliGameAdversaryReassoc cliKeygenDirInputs cliKeygenInitInp
  cliKeygenInputs cliKeygenPartyPaths cliKeygenReadBack cliKeygenTapeLen
  cliPqxdhExpFlaggedWithKeygen copyPublicBundle initiateKemCoins initiateTapeLen
  keygenDirLookup keygenPartyAddress partyAddressName vecU8
)
open SignalPqxdh.Hndl (hndlHkdfPrfQueryBudget hndlKemDecQueryBudget)
open CryptoVerification.E2E.Abstract (
  BhKeygenCliGA KeygenCliScenario MultiSessionQueryProfile SessInSecValues
  InSecGapDhMPrim InSecGapSigMPrim InSecHkdfPrfMPrim InSecKemIndCcaMPrim InSecKemShCrMPrim
  InSecKeyInd1KeyRealMPrim KeyIndRoSoundMPrimAt cliKeygenAddrBudget cliKeygenAdvKMPrimCap
  cliKeygenBitCodecDrSigma cliKeygenBitCodecX25519Pt cliKeygenGameAnsBudget
  cliKeygenInhabitedX25519Pt cliKeygenSessMPrimCap cliKeygenTimeKi cliKeygenTimeSess
  cliKeygenWireMin evalSessHndlMPrimInSecs evalSessMPrimInSecs hndlCliWireBound
  keygenModelPrimsBundle keygenPrimitives realMathOracles sessionAbstractBound
  sessionGameAnsBound sessionHndlScalarBoundMW sessionIOBound
)

attribute [local instance] cliKeygenBitCodecX25519Pt cliKeygenInhabitedX25519Pt
  cliKeygenBitCodecDrSigma

/-! ## 1. Deployment Parameters, Adversary Budget, and Admissible Adversaries -/

/-- Deployment and workload parameters for a multi-session `keygen`-backed `libsignal-cli` run
(Curve25519, Round-3 Kyber-1024 last-resort pre-key `id = 1`, and FIPS 203 ML-KEM-768 SPQR V1).
Contains only workload geometry; cryptographic and statistical premises are passed separately. -/
structure KeygenDeployment where
  /-- Principal, pre-key, and session replication capacities (`SetupFits32`, `N_recv = 1`,
  `N_opk ≤ 100`). -/
  setup : Setup
  /-- Realizable by stock `libsignal-cli keygen <address> <n>` from empty directories. -/
  hSetup : SetupMatchesKeygen setup
  /-- Fixed plaintext byte length `msgLen < 10 ^ 6` (ensuring honest ciphertexts fit `stdinCapBytes`). -/
  msgLen : ℕ
  hMsgLen : msgLen < 10 ^ 6
  /-- Maximum Double Ratchet epoch depth per promoted session. -/
  maxEpochs : ℕ
  /-- Handshake `QueryBudget`, promoted session count `qStart`, and per-session SM caps `qs`
  (with 32-bit ratchet counter headroom). -/
  queries : MultiSessionQueryProfile

namespace KeygenDeployment

/-- Word-RAM machine requirements for `d`. -/
def machineReq (d : KeygenDeployment) : MainSecurity.Complexity.MachineReq where
  minWire := cliKeygenWireMin
  bankCap := .single
  addrBudget := fun T_A n =>
    cliKeygenAddrBudget d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart d.queries.qs T_A n
  ioBound := fun n => sessionIOBound d.msgLen d.maxEpochs n
  reductionAdvice := CliAdvice.default.cli

/-- Handshake query budget after accounting for `testSession`/`revealSpkSk` calls per `startDR`:
`b_ki.q_on = b.q_on + 2 * min qStart N_send_tot`, `b_ki.q_total = b.q_total + 2 * min qStart N_send_tot`. -/
def b_ki (d : KeygenDeployment) : QueryBudget :=
  d.queries.b_ki d.setup

/-- Package `d` with the three statistical KEM premises into a `KeygenCliScenario`. -/
def toScenario (d : KeygenDeployment)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← sampleKemKeyGen keygenPrimitives; pure (pk == targetPk)] {true}
        ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (ε_kyber : ℝ≥0∞) (hKyberNoise : KyberNoiseGap ε_kyber)
    (δ_spqr : ℝ≥0∞) (hSpqrKem : realPEParamsWithKeygen.base.Q.K.CorrectWith δ_spqr) :
    KeygenCliScenario d.setup d.msgLen where
  hSetup := d.hSetup
  hℓ := d.hMsgLen
  qep := d.maxEpochs
  hKemColl := hKemColl
  ε := ε_kyber
  hGap := hKyberNoise
  δ_spqr := δ_spqr
  hSpqrKem := hSpqrKem

theorem machineReq_eq_scenario (d : KeygenDeployment) hKemColl ε_kyber hKyberNoise δ_spqr hSpqrKem :
    (d.toScenario hKemColl ε_kyber hKyberNoise δ_spqr hSpqrKem).machineReq
      CliAdvice.default d.queries = d.machineReq := rfl

/-- Minimum HNDL wire-bit floor `hndlCliWireBound d.setup d.queries.b d.queries.qStart cliKeygenWireMin`,
covering `.revealDhSecrets` answers across all active DH keys. -/
def hndlMinWire (d : KeygenDeployment) : ℕ :=
  hndlCliWireBound d.setup d.queries.b d.queries.qStart cliKeygenWireMin

/-- Word-RAM machine requirements for post-quantum HNDL execution of `d` (identical to
`d.machineReq` except the wire floor is raised to `d.hndlMinWire` to cover `.revealDhSecrets`
answers). -/
def hndlMachineReq (d : KeygenDeployment) : MainSecurity.Complexity.MachineReq where
  minWire := d.hndlMinWire
  bankCap := .single
  addrBudget := fun T_A n =>
    cliKeygenAddrBudget d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart d.queries.qs T_A n
  ioBound := fun n => sessionIOBound d.msgLen d.maxEpochs n
  reductionAdvice := CliAdvice.default.cli

end KeygenDeployment

/-- Concrete Word-RAM resource budget `(w, n, steps, advice)` admissible for `d : KeygenDeployment`
(definitionally identical to `AdmissibleBudget d.machineReq`). Here `advice` is the adversary's
preprocessing/advice tape size $D_A$ (distinct from compiled reduction code size `2^29..2^33`). -/
abbrev KeygenWordRAMBudget (d : KeygenDeployment) :=
  AdmissibleBudget d.machineReq

section
attribute [local irreducible] KeygenDeployment.machineReq

/-- Admissible multi-session `keygen`-backed CLI Word-RAM adversary obeying `d.queries` within
`budget`. Substantive threat-model restrictions (`CliHonestSendCoins` and Clause 2's `ramWireMax`
wire cap) stay explicit on the top-level statements. -/
structure KeygenWordRAMAdversary (d : KeygenDeployment) (budget : KeygenWordRAMBudget d) where
  adv : CliGameAdversary d.setup d.msgLen (BitVec 512)
  hQueryBounded : d.queries.BoundsKeygenCli adv
  hWordRAM :
    budget.RealizesBudget (BhKeygenCliGA d.setup d.msgLen)
      (cliKeygenGameAnsBudget d.setup d.msgLen d.maxEpochs)
      d.queries.qTot (cliGameAdversaryReassoc adv)

end

/-- Concrete Word-RAM resource budget `(w, n, steps, advice)` admissible for post-quantum HNDL
execution of `d : KeygenDeployment` (`AdmissibleBudget d.hndlMachineReq`). -/
abbrev KeygenHndlWordRAMBudget (d : KeygenDeployment) :=
  AdmissibleBudget d.hndlMachineReq

section
attribute [local irreducible] KeygenDeployment.hndlMachineReq

/-- Admissible multi-session `keygen`-backed CLI Word-RAM adversary for the post-quantum HNDL
game obeying `d.queries` within `budget`. Uses the uniform per-query answer allowance
`sessionGameAnsBound d.msgLen d.maxEpochs budget.n` (`≥ budget.n + 2 ^ 28` bits on every oracle
query, charging `≥ 2 ^ 22` Word-RAM steps/query at `w = 64`), which covers `.revealDhSecrets`
answers at `d.hndlMinWire ≤ budget.n` but is looser than the per-query `cliKeygenGameAnsBudget`
used by `KeygenWordRAMAdversary`. -/
structure KeygenHndlWordRAMAdversary (d : KeygenDeployment) (budget : KeygenHndlWordRAMBudget d) where
  adv : CliGameAdversary d.setup d.msgLen (BitVec 512)
  hQueryBounded : d.queries.BoundsKeygenCli adv
  hWordRAM :
    budget.Realizes (BhKeygenCliGA d.setup d.msgLen)
      (sessionGameAnsBound d.msgLen d.maxEpochs budget.n)
      d.queries.qTot (cliGameAdversaryReassoc adv)

end

/-! ## 2. Advantage, Divergence, RO-Soundness, and Primitive Aliases -/

/-- Multi-session `keygen`-backed distinguishing advantage of `A` against `cliRun elf` (unpatched
`Program.pureMem` execution; see `Computational/docs/TRUSTED_BASE.md`). -/
noncomputable def CliAdvantage (elf : ElfImage) (d : KeygenDeployment)
    (A : CliGameAdversary d.setup d.msgLen (BitVec 512)) : ℝ≥0∞ :=
  CliPqxdhWithKeygenAdvantage d.setup (cliRun elf) realMathOracles realPEParamsWithKeygen
    d.msgLen d.maxEpochs x25519DecT x25519EncT A

/-- Probability that an execution of `A` against `cliRun elf` invokes one of the 6 `libcrux_ml_kem`
`SampleNTT` loops on a non-terminating SHAKE-128 seed (`DEV-CLI22`). Adversary-dependent because
the adversary supplies ciphertexts/keys to `recv`/`inject`. -/
noncomputable def SampleNttDivergenceProb (elf : ElfImage) (d : KeygenDeployment)
    (A : CliGameAdversary d.setup d.msgLen (BitVec 512)) : ℝ≥0∞ :=
  CliPqxdhWithKeygenFlagProb d.setup (cliRun elf) realMathOracles realPEParamsWithKeygen
    d.msgLen d.maxEpochs x25519DecT x25519EncT A
    (CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf))

/-- Shared-lazy-RO soundness gap over domain-separated `MPrimGA` (`DEV-CLI16`): replacing real
HKDF-SHA256 with a shared lazy random oracle across the PQXDH handshake and filtered `MPrimGA`
queries (`mprimKeyIndSharedImpl`, excluding raw HMAC/group ops) shifts adversary advantage by at
most `ε_ro` for any `(w, n, T_ki, D_ki, d.b_ki, cAdvK)`-bounded adversary.
(Caveat: for a fixed concrete HKDF-SHA256 and non-uniform advice `D_ki ≥ 768` bits, `ε_ro` is an
idealized/random-function heuristic rather than a standard-model property.) -/
def HkdfSharedRoSoundness_MPrim (d : KeygenDeployment) (w n T_ki D_ki cAdvK : ℕ)
    (ε_ro : ℝ≥0∞) : Prop :=
  KeyIndRoSoundMPrimAt d.msgLen X25519Pt d.setup (keygenModelPrimsBundle d.msgLen)
    w n T_ki D_ki d.b_ki cAdvK ε_ro

/-- Standard-model protocol-level real-HKDF PQXDH handshake insecurity (over `MPrimGA`-augmented
Word-RAM, classical `-D DH` regime). -/
noncomputable def InSec_PQXDH_RealHKDF_MPrim (d : KeygenDeployment)
    (w n T_ki D_ki cAdvK : ℕ) : ℝ≥0∞ :=
  InSecKeyInd1KeyRealMPrim d.msgLen X25519Pt d.setup (keygenModelPrimsBundle d.msgLen)
    w n T_ki D_ki d.b_ki cAdvK

/-- XEdDSA Gap-EUF-CMA signature insecurity (Clause 2, `MPrimGA`-augmented Word-RAM). -/
noncomputable def InSec_XEdDSA_GapSig_MPrim (d : KeygenDeployment)
    (w T_prim D_prim cAdvK : ℕ) : ℝ≥0∞ :=
  InSecGapSigMPrim d.msgLen X25519Pt (keygenModelPrimsBundle d.msgLen) w T_prim D_prim
    (2 * min d.setup.N_spk_tot d.setup.N_recv) (gdhQueryBudget d.setup d.b_ki)
    (gdhPrimQueryBudget d.setup d.b_ki + cAdvK) cAdvK

/-- Round-3 Kyber-1024 shared-key collision resistance (`KemShCr`, `MPrimGA`-augmented Word-RAM,
2-stage step budget `2 * T_prim`). -/
noncomputable def InSec_Kyber1024_KemShCr_MPrim (d : KeygenDeployment)
    (w T_prim D_prim cAdvK : ℕ) : ℝ≥0∞ :=
  InSecKemShCrMPrim d.msgLen X25519Pt (keygenModelPrimsBundle d.msgLen) w (2 * T_prim) D_prim
    (primQueryBudget d.setup d.b_ki + cAdvK) cAdvK

/-- Curve25519 Gap-DH-with-Sign insecurity (Clause 2, `MPrimGA`-augmented Word-RAM). -/
noncomputable def InSec_X25519_GapDH_MPrim (d : KeygenDeployment)
    (w T_prim D_prim cAdvK : ℕ) : ℝ≥0∞ :=
  InSecGapDhMPrim d.msgLen X25519Pt (keygenModelPrimsBundle d.msgLen) w T_prim D_prim
    (gdhQueryBudget d.setup d.b_ki) (2 * min d.setup.N_spk_tot d.setup.N_recv)
    (gdhPrimQueryBudget d.setup d.b_ki + cAdvK) cAdvK

/-- Sum of the closed-form 8-primitive Double Ratchet + SPQR session bounds across all
`d.queries.qStart` promoted sessions at `(w, T_sess, D_sess, cSess)`. -/
noncomputable def AllSessionsBound (d : KeygenDeployment) (w T_sess D_sess cSess : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range d.queries.qStart,
    sessionAbstractBound realPEParamsWithKeygen.base.C x25519Dh x25519EncPt
      d.maxEpochs (d.queries.qs k) x25519Delta
      (evalSessMPrimInSecs d.msgLen X25519Pt (keygenModelPrimsBundle d.msgLen)
        d.maxEpochs (d.queries.qs k) w T_sess D_sess cSess)

/-- Multi-session `keygen`-backed post-quantum HNDL distinguishing advantage of `A` against
`cliRun elf` (`.revealDhSecrets` enabled, real Double Ratchet `corr-P` Forward Secrecy preserved,
post-quantum freshness `allTestedSessionsFreshHndl`). -/
noncomputable def CliHndlAdvantage (elf : ElfImage) (d : KeygenDeployment)
    (A : CliGameAdversary d.setup d.msgLen (BitVec 512)) : ℝ≥0∞ :=
  CliPqxdhHndlWithKeygenAdvantage d.setup (cliRun elf) realMathOracles realPEParamsWithKeygen
    d.msgLen d.maxEpochs x25519DecT x25519EncT A

/-- Probability that a post-quantum HNDL execution of `A` against `cliRun elf` invokes one of the 6
`libcrux_ml_kem` `SampleNTT` loops on a non-terminating SHAKE-128 seed (`DEV-CLI22`). -/
noncomputable def SampleNttDivergenceProbHndl (elf : ElfImage) (d : KeygenDeployment)
    (A : CliGameAdversary d.setup d.msgLen (BitVec 512)) : ℝ≥0∞ :=
  CliPqxdhHndlWithKeygenFlagProb d.setup (cliRun elf) realMathOracles realPEParamsWithKeygen
    d.msgLen d.maxEpochs x25519DecT x25519EncT A
    (CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf))

/-- Standard-model Round-3 Kyber-1024 IND-CCA2 insecurity (`MPrimGA`-augmented Word-RAM) for
post-quantum HNDL handshake security. -/
noncomputable def InSec_Kyber1024_KemIndCca_MPrim (d : KeygenDeployment)
    (w T_prim D_prim cAdvK : ℕ) : ℝ≥0∞ :=
  InSecKemIndCcaMPrim d.msgLen X25519Pt (keygenModelPrimsBundle d.msgLen) w T_prim D_prim
    (hndlKemDecQueryBudget d.setup d.b_ki) (primQueryBudget d.setup d.b_ki + cAdvK) cAdvK

/-- Standard-model handshake HKDF-SHA256 PRF insecurity (`MPrimGA`-augmented Word-RAM, zero
random oracle) for post-quantum HNDL handshake security. -/
noncomputable def InSec_HKDF_Prf_MPrim (d : KeygenDeployment)
    (w T_prim D_prim cAdvK : ℕ) : ℝ≥0∞ :=
  InSecHkdfPrfMPrim d.msgLen X25519Pt (keygenModelPrimsBundle d.msgLen) w T_prim D_prim
    (hndlHkdfPrfQueryBudget d.setup d.b_ki) (primQueryBudget d.setup d.b_ki + cAdvK) cAdvK

/-- Sum of the closed-form 7-primitive zero-DDH Forward-Secrecy Double Ratchet + SPQR session
bounds across all `d.queries.qStart` promoted sessions at `(w, T_sess, D_sess, cSess)` (zero
CKA / DDH / hidden-salt terms). -/
noncomputable def AllSessionsHndlBound (d : KeygenDeployment) (w T_sess D_sess cSess : ℕ) :
    ℝ≥0∞ :=
  ∑ k ∈ Finset.range d.queries.qStart,
    sessionHndlScalarBoundMW realPEParamsWithKeygen.base.C x25519Dh x25519EncPt
      (min d.maxEpochs (d.queries.qs k + 4)) (d.queries.qs k) x25519Delta
      (evalSessHndlMPrimInSecs d.msgLen X25519Pt (keygenModelPrimsBundle d.msgLen)
        (d.queries.qs k) w T_sess D_sess cSess)

/-- Per-query worst-case spurious DH-step acceptance unit in hop 2 (unfolding
`spkSwapSpuriousStepTerm F q = (q : ℝ≥0∞) * spkSwapSpuriousStepUnit F` by `rfl`). -/
noncomputable def spkSwapSpuriousStepUnit (F : ShaState → List (BitVec 8) → ShaState) : ℝ≥0∞ :=
  ⨆ (c : ℕ) (_ : c < 2 ^ 32) (salt : Salt) (ids : SerializedIdentityKeys)
    (ser : List (BitVec 8)) (_ : ser.length < 2 ^ 32) (tag : BitVec 64),
    ((expandPRG F).prgAdvantage (wireMacVerifiesTest F c salt ids ser tag) +
      𝒟[PRGScheme.prgIdealExperiment (wireMacVerifiesTest F c salt ids ser tag)] {true})

/-! ## 3. Process Well-Behavedness and Plaintext Roundtrip Liveness -/

/-- Extract the 64-byte last-resort Kyber-1024 keygen seed from a `keygen <addr> 0` coin tape
(bytes `132 + 4 * i`, matching `rand 0.9.5` `next_u32() as u8`). -/
def keygenLastResortSeed (t : List.Vector (BitVec 8) (cliKeygenTapeLen 0)) :
    List.Vector (BitVec 8) 64 :=
  List.Vector.ofFn fun i : Fin 64 =>
    t.get ⟨132 + 4 * i.val, by unfold cliKeygenTapeLen; omega⟩

/-- Per-call process-boundary silence and totality: `run i` terminates with a recognized process
outcome (`stderr = []` on exit; empty `stdout` and allowlisted `stderr` on `SIGABRT`; no OOM or
faults), and `stdout` is empty on any non-zero exit as well as on every `keygen` or `init` call. -/
def CliRunCallSilentAndTotal (run : CliRun) (i : Inputs) : Prop :=
  match run i with
  | none => False
  | some .aborted => True
  | some (.exited c out _) =>
      (c ≠ 0 → out = []) ∧
      (i.argv.head? = some "keygen" ∨ i.argv.head? = some "init" → out = [])

/-- Process-boundary well-behavedness and functional liveness for `elf`:
1. `keygenTotal`: every `keygen` call (`n ≤ 100`) exits `0` with empty `stdout`/`stderr`, up to
   `SampleNTT` divergence.
2. `gameTraceSilentAndTotal`: on every trace in the support of the `keygen`-backed security game,
   either a call hits an excused `SampleNTT` abort or every call satisfies
   `CliRunCallSilentAndTotal`.
3. `honestRoundtrip`: an honest 5-call roundtrip (`keygen A`, `keygen B`, `init A`, `send A m`,
   `recv B`) exits `0` and recovers `m` verbatim, up to `SampleNTT` divergence and Kyber-1024
   decapsulation failure. -/
structure CliProcessWellBehaved (elf : ElfImage) : Prop where
  /-- Every `keygen` call (`n ≤ 100`) exits `0` with empty `stdout`/`stderr`, up to `SampleNTT`. -/
  keygenTotal :
    ∀ (P : Party) (n : ℕ), n ≤ 100 →
      ∀ (t : List.Vector (BitVec 8) (cliKeygenTapeLen n)),
        let i := cliKeygenInputs (keygenPartyAddress P) n t
        (∃ fs, cliRun elf i = some (.exited 0 [] fs)) ∨
          CliReachesSampleNttStuckKeygen elf i
  /-- Every game-reachable trace satisfies `CliRunCallSilentAndTotal` on all calls unless some call
  hits an excused `SampleNTT` abort. -/
  gameTraceSilentAndTotal :
    ∀ (S : Setup) (ℓ qep : ℕ) (A : CliGameAdversary S ℓ (BitVec 512)),
      SetupMatchesKeygen S →
      ℓ < 10 ^ 6 →
      ∀ z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
          realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A),
        (∃ i ∈ z.2, CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i) ∨
          ∀ i ∈ z.2, CliRunCallSilentAndTotal (cliRun elf) i
  /-- Honest 5-call roundtrip (`keygen A`, `keygen B`, `init A`, `send A m`, `recv B`) exits `0`
  and recovers `m` verbatim, up to `SampleNTT` divergence and Kyber-1024 decapsulation failure. -/
  honestRoundtrip :
    ∀ (tA tB : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
      (tInit : List.Vector (BitVec 8) initiateTapeLen)
      (rSend : List.Vector (BitVec 8) 64) (rc : BitVec 256)
      (m : List (BitVec 8)),
      m.length < 10 ^ 6 →
      let iKgA := cliKeygenInputs (keygenPartyAddress .A) 0 tA
      let iKgB := cliKeygenInputs (keygenPartyAddress .B) 0 tB
      CliReachesSampleNttStuckKeygen elf iKgA ∨
      CliReachesSampleNttStuckKeygen elf iKgB ∨
      ∃ fsA fsB,
        cliRun elf iKgA = some (.exited 0 [] fsA) ∧
        cliRun elf iKgB = some (.exited 0 [] fsB) ∧
        let dirA := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA
        let dirB := cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB
        ∃ ikA ikB bundleFiles,
          keygenDirLookup dirA publicIdentityKeyFile = some ikA ∧
          keygenDirLookup dirB publicIdentityKeyFile = some ikB ∧
          copyPublicBundle dirB none = some bundleFiles ∧
          let dirA0 := dirA ++ [(identityFile (partyAddressName .B), ikB)]
          let dirB0 := dirB ++ [(identityFile (partyAddressName .A), ikA)]
          let iInit := cliKeygenInitInp dirA0 bundleFiles tInit
          CliReachesSampleNttStuckKeygen elf iInit ∨
          ∃ fsInit,
            cliRun elf iInit = some (.exited 0 [] fsInit) ∧
            let dirA1 := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit
            let iSend := cliKeygenDirInputs dirA1 (.send (keygenPartyAddress .B)) [] rSend.toList m
            CliReachesSampleNttStuckKeygen elf iSend ∨
            ∃ wire fsSend,
              cliRun elf iSend = some (.exited 0 wire fsSend) ∧
              let iRecv := cliKeygenDirInputs dirB0 (.recv (keygenPartyAddress .A)) []
                (keyToBytes32 rc) wire
              CliReachesSampleNttStuckKeygen elf iRecv ∨
              (kemHonestExchangeFails keygenPrimitives
                  (vecU8 (keygenLastResortSeed tB)) (vecU8 (initiateKemCoins tInit)) = false →
                ∃ fsRecv, cliRun elf iRecv = some (.exited 0 m fsRecv))

end CryptoVerification.LibsignalCli.Readable
