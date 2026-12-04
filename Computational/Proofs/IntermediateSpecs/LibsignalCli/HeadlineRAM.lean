/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ElfNative
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import Computational.Specifications.Assumptions.Kyber1024Correct
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen

/-!
# Word-RAM ("form 1") ELF-direct security statement for the PQXDH CLI

**Checked by Lean.** Retained intermediate Form-1 word-RAM specification (superseded as a promoted
headline by `Computational/Specifications/LibsignalCli/HeadlineAbstract.lean`). Its import closure
contains nothing from `Reductions/ReductionDsl/` (checked by `scripts/check_dsl_free_closure.py`).

Scope: in `CliRAMConclusion`, Clause 1 bounds `CliPqxdhAdvantage` against standard-model
`KeyInd1KeyRealAdvantage`, while Clause 2 reduces under `KeyIndRoGap` (`Assumptions/KeyInd1KeyRo.lean`)
to the classical `-D DH` + random-oracle HKDF bound `pqxdhKeyIndAdvantageBoundActiveδ` (with
`sessionAdvantageBoundG` classical DH CKA; no `KemIndCca` or post-quantum / HNDL confidentiality claim).

`CliPqxdhSecurityForRAM S ℓ ForRuns` is the word-RAM counterpart of
`CliPqxdhSecurityFor S ℓ ForRuns` (`StatementPqElf.lean`), and `CliPqxdhSecurityForAnyKemRAM` of
`CliPqxdhSecurityForAnyKem` (`StatementPqElfAnyKem.lean`). Same runs, hypotheses, and two bounds,
with each of the four `ReductionDsl` families replaced by word-RAM transducers
(`OracleRAMTransducer` / `TwoStageRAMTransducer`, `MainSecurity/OracleWordRAM.lean`):

| DSL (`StatementPqElf`)                         | word RAM (this file)                                   |
|------------------------------------------------|--------------------------------------------------------|
| `L_cli : CliToModelAdapterProg …`              | `R.adapter b qStart qDR` (`CliAdapterRAMOK`)            |
| `RK : KeyIndCostedReductionFamily S`           | `R.keyInd b'` (`KeyIndRAMRedsOK`, the PQXDH form-1 caps) |
| `D : SessionCostedReductionFamily X25519Pt ℓ`  | `R.session` (`SessionRAMRedsOK` + `SessionMapsCaps`)    |
| `reds P qep : CompositionCostedReductionFamily`| `R.model P qep` (`ModelRAMRedsOK`)                     |

The prefix sum `bhPrefixFullBoundMixV1With` (whose body is `sessionAdvantageBound` at the
stage-1 mixture of `prefixRed k`, `lam = 0`) is written as `sessionAdvantageBoundG` at the maps
of `R.session` (`SessionRAMReds.toMaps`), the same expression as the RHS of `SessionSecureRAM`.

Adapter: a word-RAM transducer from the wire-byte game `bhGameSpec S ℓ (BitVec 512)` (native game
codec `cliBhGame`, kinds by `bhQueryKind`) to the model game `bhTargetGameSpec` and the primitive
oracles `MPrimG` (`adapterWire`, routed unchanged by `unifBridge`); `adapterRun` caps its
model-game queries at `qTot` and its primitive queries at its cost budget (`capQ`) and answers the
primitive queries at the statement's primitives. Budgets: query fuel `qTot = b.q_total + qStart +
qDR`, uniform time `ramTime (bhAdapterCostBudget …) qTot n`, per-kind time
`ramTime (bhAdapterCostBudgetByKind …) qTot n` over `bhKindCounts`, and kind preservation (the RAM
form of `CliAdapterForwardsKinds`). Unlike the DSL's single `L_cli`, the adapter is a family
indexed by `(b, qStart, qDR)`, as are the composition transducers.

Wire bound of the `KeyInd` adversary: the `KeyInd` transducers `R.keyInd b_ki` are applied to
`advK = kindRed ∘ adapter ∘ A`, whose game queries are emitted by `kindRed`. The statement
therefore concludes (rather than assumes) `AllGameQueriesFit n advK.run`.

Primitives as oracles: no transducer has a macro table (all run at `RAMMacros.none`). The adapter,
session, and composition transducers reach the primitives through `primSpec` and
`sessPrimSpec ℓ X25519Pt` (curve checks and point decoding included), answered at the concrete
primitives `cliPrims P` (`realPEParams.C`, `realPEParams.Q.K`, `x25519Dh`, `x25519EncPt`,
`x25519EncT`, `x25519DecT`, `lam = 0`), as in `SessionSecureRAM` / `ModelSecureRAM`. The `KeyInd`
transducers are those of `PqxdhKeyIndRAMδ`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E.RAM

open MainSecurity
open CryptoGames CryptoGames.RFC7748 CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.SignalSession
  CryptoVerification.E2E

/-! ## 1. Native codecs -/

/-- Points of the concrete Curve25519 subgroup: through their public-key encoding
(`bitCodecPt x25519EncT x25519DecT`). -/
instance instBitCodecX25519Pt : BitCodec X25519Pt := bitCodecPt x25519EncT x25519DecT

/-- Fallback point `0`. -/
instance instInhabitedX25519Pt : Inhabited X25519Pt := ⟨0⟩

/-- The wire-byte multi-session game spec (non-coin oracles: `KeyInd`, `startDR`, indexed `SM`
over `BinState`). -/
abbrev BhCliG (S : SignalPqxdh.Setup) (ℓ : ℕ) := bhGameSpec S ℓ (BitVec 512)

/-- Indexed wire-byte `SM` answers: the `SM.spec` answer codec of the inner query. -/
instance instOracleRangeCodecCliDr (ℓ : ℕ) :
    OracleRangeCodec (cliGameDrSpec ℓ (BitVec 512)) where
  codec x := OracleRangeCodec.codec (G := cliGameSmSpec ℓ (BitVec 512)) x.2
  dflt x := OracleRangeCodec.dflt (G := cliGameSmSpec ℓ (BitVec 512)) x.2

/-- `startDR` transcript entries `(query, answer)`. -/
instance instBitCodecDrCtlSigma (S : SignalPqxdh.Setup) :
    BitCodec (Σ q : (bhDrCtlSpec S).Domain, (bhDrCtlSpec S).Range q) :=
  instBitCodecSingleOracleSigma (Q := BHDRCtlQuery S) (R := Option ℕ)

/-- Indexed model `SM` transcript entries `⟨(i, q), r⟩`: as `(i, ⟨q, r⟩)`. -/
instance instBitCodecModelDrSigma (ℓ : ℕ) :
    BitCodec (Σ q : (bhModelDrSpecWithSpqr ℓ (BitVec 512)).Domain,
      (bhModelDrSpecWithSpqr ℓ (BitVec 512)).Range q) :=
  BitCodec.via
    (α := ℕ × (Σ q : (SessG ℓ).Domain, (SessG ℓ).Range q))
    (fun e => (e.1.1, ⟨e.1.2, e.2⟩))
    (fun p => ⟨(p.1, p.2.1), p.2.2⟩)

/-- Native game codec of the wire-byte game: structural answer codecs, kinds by `bhQueryKind`. -/
def cliBhGame (S : SignalPqxdh.Setup) (ℓ : ℕ) : GameWireCodec (BhCliG S ℓ) :=
  nativeGameCodecR (BhCliG S ℓ) (fun t => (bhQueryKind t).val)

/-! ## 2. Wire of the adapter -/

/-- Wire of the adapter: source the wire-byte game, target
`unifSpec + (MPrimG ℓ X25519Pt + bhTargetGameSpec)` (routed unchanged), no input, Boolean output. -/
def adapterWire (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    TransducerWireSpec (BhCliG S ℓ) (MPrimG ℓ X25519Pt + BhG S ℓ)
      (unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)) Unit Unit Bool Bool where
  cIn := nativeWire ()
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := cliBhGame S ℓ
  bridge := unifBridge (MPrimG ℓ X25519Pt + BhG S ℓ)

/-- The concrete primitives of the CLI statement at handshake primitives `P`: session primitives
`realPEParams.C`, `realPEParams.Q.K`, `x25519Dh`, `x25519EncPt`, `x25519EncT`, `x25519DecT`,
`lam = 0`. -/
noncomputable def cliSessPrims (ℓ : ℕ) : SessPrimArgs ℓ X25519Pt :=
  ⟨realPEParams.C, realPEParams.Q.K, x25519Dh, x25519EncPt, x25519EncT, x25519DecT, 0⟩

/-- `cliSessPrims` together with the handshake primitives `P`. -/
noncomputable def cliPrims (ℓ : ℕ) (P : SignalPqxdh.Primitives) : ModelPrimArgs ℓ X25519Pt :=
  ⟨P, cliSessPrims ℓ⟩

/-- The adapter applied to `A` (word size `w`, fuel `qTot`): model-game queries capped at `qTot`
(over-cap answers `OracleRangeCodec.dflt`), primitive queries at `c`, primitives answered by
`MP`. -/
noncomputable def adapterRun (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ X25519Pt)
    (w qTot c : ℕ) (L : OracleRAMTransducer) (A : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool) :
    OracleComp (unifSpec + BhG S ℓ) Bool :=
  MP.run (BhG S ℓ) (OracleRangeCodec.dflt (G := BhG S ℓ)) qTot c
    (L.eval w RAMMacros.none (adapterWire S ℓ) A () qTot)

/-! ## 3. Transducer bundles -/

/-- Word-RAM transducers of the three `KeyInd` reductions (`KeyIndCostedReductions`). -/
structure KeyIndRAMReds where
  sig : OracleRAMTransducer
  gdh : OracleRAMTransducer
  shcr : TwoStageRAMTransducer

/-- All word-RAM transducers of the CLI statement: the adapter (indexed by `(b, qStart, qDR)`),
the `KeyInd` reductions (indexed by the `KeyInd` budget), the session family and the composition
families (indexed by primitives and `qep`). -/
structure CliRAMReds where
  adapter : SignalPqxdh.QueryBudget → ℕ → ℕ → OracleRAMTransducer
  keyInd : SignalPqxdh.QueryBudget → KeyIndRAMReds
  session : SessionRAMFamily X25519Pt
  model : SignalPqxdh.Primitives → ℕ → ModelRAMFamily

/-! ## 4. Resource bounds -/

/-- Uniform word-RAM time of the adapter at `(b, qStart, qDR)`. -/
def adapterRAMTime (S : SignalPqxdh.Setup) (ℓ : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart qDR n : ℕ) : ℕ :=
  ramTime (bhAdapterCostBudget S b qStart qDR ℓ) (b.q_total + qStart + qDR) n

/-- Per-kind word-RAM time of the adapter at `(b, qStart, qDR)`. -/
def adapterRAMTimeByKind (S : SignalPqxdh.Setup) (ℓ : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart qDR n : ℕ) : ℕ :=
  ramTime (bhAdapterCostBudgetByKind S b qStart qDR ℓ) (b.q_total + qStart + qDR) n

/-- Resource bounds of the adapter `L` at `(b, qStart, qDR)` (the RAM form of
`CliAdapterCostBounded`): query fuel `qTot`, uniform time `adapterRAMTime`, per-kind time
`adapterRAMTimeByKind` over `bhKindCounts`, and kind preservation: at any primitives, a source
adversary within the per-kind counts is mapped (`adapterRun`) to a target adversary within the
same counts. -/
def CliAdapterRAMOK (S : SignalPqxdh.Setup) (ℓ : ℕ) (w n : ℕ)
    (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ) (L : OracleRAMTransducer) : Prop :=
  let qTot := b.q_total + qStart + qDR
  let cnt := bhKindCounts b qStart qDR
  RAMTransducerBounded (adapterWire S ℓ) L RAMMacros.none qTot
      (ramBudget w n (adapterRAMTime S ℓ b qStart qDR n)) ∧
    RAMKindBudget L w n 2 cnt (adapterRAMTimeByKind S ℓ b qStart qDR n) ∧
    ∀ (MP : ModelPrimArgs ℓ X25519Pt) (A : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool),
      (∀ a i, (A a).IsQueryBoundP
        (fun t => SignalPqxdh.isGameQueryOfKind bhQueryKind i t = true) (cnt i)) →
      ∀ i, (adapterRun S ℓ MP w qTot (bhAdapterCostBudget S b qStart qDR ℓ) L A).IsQueryBoundP
        (fun t => SignalPqxdh.isGameQueryOfKind bhQueryKind i t = true) (cnt i)

/-- Resource bounds of the `KeyInd` transducers at budget `b`: exactly those of
`PqxdhKeyIndRAMδ` (`RAMRedOK` / `RAMRed2OK` at `pqxdhRAMTime S b n`, per kind over
`keyIndKindCounts b` at `q_off = b.q_ro`). -/
def KeyIndRAMRedsOK (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (w n : ℕ)
    (R : KeyIndRAMReds) : Prop :=
  SignalPqxdh.Security.RAM.RAMRedOK S b w n b.q_ro (SignalPqxdh.Security.keyIndKindCounts b)
      (SignalPqxdh.Security.RAM.sigWire (SignalPqxdh.Security.RAM.keyIndGame S)) R.sig ∧
    SignalPqxdh.Security.RAM.RAMRedOK S b w n b.q_ro (SignalPqxdh.Security.keyIndKindCounts b)
      (SignalPqxdh.Security.RAM.gdhWire (SignalPqxdh.Security.RAM.keyIndGame S)) R.gdh ∧
    SignalPqxdh.Security.RAM.RAMRed2OK S b w n b.q_ro (SignalPqxdh.Security.keyIndKindCounts b)
      (SignalPqxdh.Security.RAM.shcrWire (SignalPqxdh.Security.RAM.keyIndGame S)) R.shcr

/-- Resource bounds of all members of `R`, each under its own addressability side condition
(twice its time budget): the adapter (`CliAdapterRAMOK`), the `KeyInd` transducers
(`KeyIndRAMRedsOK`), the session family (`SessionRAMRedsOK` + `SessionMapsCaps`, as in
`SessionSecureRAM`, at `X25519Pt`) and the composition families (`ModelRAMRedsOK`, as in
`ModelSecureRAM`, at `X25519Pt`). -/
def CliRAMRedsOK (S : SignalPqxdh.Setup) (ℓ : ℕ) (w n : ℕ)
    (R : CliRAMReds) : Prop :=
  (∀ (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ),
    RAMWidthOK w (2 * (adapterRAMTime S ℓ b qStart qDR n + adapterRAMTimeByKind S ℓ b qStart qDR n))
        n →
      CliAdapterRAMOK S ℓ w n b qStart qDR (R.adapter b qStart qDR)) ∧
  (∀ (b : SignalPqxdh.QueryBudget),
    RAMWidthOK w (2 * SignalPqxdh.Security.RAM.pqxdhRAMTime S b n) n →
      KeyIndRAMRedsOK S b w n (R.keyInd b)) ∧
  (∀ (C : Crypto) (K : LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) X25519Pt) (encPt : X25519Pt → Bytes)
    (encT : X25519Pt → PublicKey) (decT : PublicKey → Option X25519Pt) (lam : X25519Pt)
    (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessionRAMRedsOK X25519Pt ℓ w n qep q (R.session C K idA idB Dh encPt encT decT lam qep q) ∧
        SessionMapsCaps qep q
          ((R.session C K idA idB Dh encPt encT decT lam qep q).toMaps (Pt := X25519Pt) (ℓ := ℓ)
            ⟨C, K, Dh, encPt, encT, decT, lam⟩ w q qep)) ∧
  (∀ (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ),
    RAMWidthOK w
        (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n →
      ModelRAMRedsOK S ℓ X25519Pt qep w n b qStart qs
        (R.model P qep b qStart (∑ k ∈ Finset.range qStart, qs k)
          (Finset.sup (Finset.range qStart) qs)))

/-- Addressability side condition of one adversary run at `(qep, b, qStart, qs)`: twice the time
budget of each transducer used (adapter, composition, session at each `qs k`, `KeyInd` at
`keyIndReductionBudget S qStart b`) is addressable. -/
def CliRAMWidthOK (S : SignalPqxdh.Setup) (ℓ qep : ℕ) (w n : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) : Prop :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  RAMWidthOK w (2 * (adapterRAMTime S ℓ b qStart qDR n + adapterRAMTimeByKind S ℓ b qStart qDR n))
      n ∧
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n ∧
    (∀ k < qStart, RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) n) n) ∧
    RAMWidthOK w (2 * SignalPqxdh.Security.RAM.pqxdhRAMTime S (keyIndReductionBudget S qStart b) n) n

/-- Smallest permitted wire-bit bound `n` for the CLI statement (`2 ^ 16`). -/
def cliWireMin : ℕ := 2 ^ 16

/-! ## 5. The per-run conclusion -/

/-- The conclusion of the CLI statement for one adversary `A` of run `run` (with optional
excused-abort predicate `exc?`), unreached primitives `X`, model primitives `P`, KEM
decapsulation-failure parameter `δ_kem`, at word size `w` and transducers `R`: with
`B_A = adapter ∘ A`, `advK = kindRed ∘ B_A` (with KeyInd queries over `n` bits answered
`noneResp`, `kindWireN`), the `KeyInd` assumption adversaries
`R.keyInd b_ki ∘ advK` and the stage-2 adversaries `prefixStage2`, all at the primitives
`cliPrims P`,
* `advK` is `b_ki`-bounded and its game queries fit in `n` bits;
* the `KeyInd` assumption adversaries respect the caps of `KeyIndCostedReductionFamily.eval`;
* each stage-2 adversary makes at most `qs k` queries;
* `CliPqxdhAdvantage` is at most the bound of `CliPqxdhSecurityFor` against
  `KeyInd1KeyRealAdvantage`, and (given `KeyIndRoGap`) against
  `pqxdhKeyIndAdvantageBoundActiveδ` at the assumption advantages, with the prefix sum written as
  `sessionAdvantageBoundG` at the maps of `R.session`. -/
def CliRAMConclusion (S : SignalPqxdh.Setup) (ℓ : ℕ) (w n : ℕ)
    (R : CliRAMReds) (run : CliRun) (X : UnreachedPqxdhPrimitives) (P : SignalPqxdh.Primitives)
    (exc? : Option (Inputs → Prop)) (δ_kem : ℝ≥0∞) (qep : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) : Prop :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let MP := cliPrims ℓ P
  let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
  let B_A := adapterRun S ℓ MP w qTot (bhAdapterCostBudget S b qStart qDR ℓ)
    (R.adapter b qStart qDR) (fun _ => cliGameAdversaryReassoc A)
  let Re := R.model P qep b qStart qDR qInst
  let b_ki := keyIndReductionBudget S qStart b
  let advK : SignalPqxdh.KeyIndAdversary S :=
    kindAdv MP w qTot c (kindWireN S ℓ X25519Pt n) Re.kindRed B_A
  let RK := R.keyInd b_ki
  let gK := SignalPqxdh.Security.RAM.keyIndGame S
  let sig := SignalPqxdh.Security.RAM.sigAdvOf w RK.sig gK advK.run b_ki.q_total
    (2 * min S.N_spk_tot S.N_recv) (SignalPqxdh.gdhQueryBudget S b_ki)
    (SignalPqxdh.gdhPrimQueryBudget S b_ki)
  let shcr := SignalPqxdh.Security.RAM.shcrAdvOf w RK.shcr gK advK.run b_ki.q_total
    (SignalPqxdh.primQueryBudget S b_ki)
  let gdh := SignalPqxdh.Security.RAM.gdhAdvOf w RK.gdh gK advK.run b_ki.q_total
    (SignalPqxdh.gdhQueryBudget S b_ki) (2 * min S.N_spk_tot S.N_recv)
    (SignalPqxdh.gdhPrimQueryBudget S b_ki)
  let prefixSum :=
    ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
      sessionAdvantageBoundG realPEParams.C x25519Dh x25519EncPt qep (qs k) x25519Delta
        (stageOneAsProbComp (prefixStage1 MP w qTot c (Re.prefixRed k) B_A))
        (fun o => o.1.2.2)
        (fun o => (R.session realPEParams.C realPEParams.Q.K o.1.1 o.1.2.1 x25519Dh x25519EncPt
          x25519EncT x25519DecT 0 qep (qs k)).toMaps (Pt := X25519Pt) (ℓ := ℓ)
            (cliSessPrims ℓ) w (qs k) qep)
        (fun o => prefixStage2 MP w qTot c (Re.prefixRed k) o.2 flip)
  SignalPqxdh.QueryBounded advK b_ki ∧
  AllGameQueriesFit n advK.run ∧
  sig.Bounded ∧ shcr.Bounded ∧ gdh.Bounded ∧
  (∀ k < qStart,
    ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (Re.prefixRed k) B_A)),
    ∀ flip,
    SM.MakesAtMostQueries (prefixStage2 MP w qTot c (Re.prefixRed k) o.2 flip) (qs k)) ∧
  CliPqxdhAdvantage S run X realPEParams ℓ qep x25519DecT x25519EncT A ≤
    withExcusedAbortTerm S run X realPEParams ℓ qep x25519DecT x25519EncT A exc?
      (2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P advK + prefixSum +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProb S run X realPEParams ℓ qep x25519DecT x25519EncT A) ∧
  (∀ ε_ro : ℝ≥0∞, SignalPqxdh.KeyIndRoGap S P advK ε_ro →
    CliPqxdhAdvantage S run X realPEParams ℓ qep x25519DecT x25519EncT A ≤
      withExcusedAbortTerm S run X realPEParams ℓ qep x25519DecT x25519EncT A exc?
        (2 * (SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ S b_ki.q_on δ_kem
                (SignalPqxdh.GapSigEufCma P P.isValidDhTriple sig)
                (SignalPqxdh.KemShCr P shcr)
                (SignalPqxdh.GapDhWithSign P P.isValidDhTriple P.pow8 gdh) + ε_ro)
          + prefixSum + SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem
          + 2 * CliKemFailProb S run X realPEParams ℓ qep x25519DecT x25519EncT A))

/-! ## 6. The statements -/

/-- Word-RAM CLI PQXDH security (form 1) at the concrete primitives of `CliPqxdhSecurityFor` (`realPEParams`, `X25519Pt`, round-3 Kyber-1024 key generation with
`δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε`): for every word size `w` in the window and
wire-bit bound `cliWireMin ≤ n ≤ ramWireMax`, on a setup within `SignalPqxdh.SetupFits32 S`,
there are word-RAM transducers `R`, every member resource-bounded (`CliRAMRedsOK`), such that for
the runs selected by `ForRuns`, under the hypotheses of `CliPqxdhSecurityFor` plus the
addressability side condition `CliRAMWidthOK`, every per-instance-bounded CLI adversary `A` whose
game queries fit in `n` bits satisfies `CliRAMConclusion`. -/
def CliPqxdhSecurityForRAM (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (ForRuns : (CliRun → Option (Inputs → Prop) → Prop) → Prop) : Prop :=
  ∀ (w n : ℕ), RAMWordWindow w → cliWireMin ≤ n → n ≤ ramWireMax →
    SignalPqxdh.SetupFits32 S →
  ∃ R : CliRAMReds,
    CliRAMRedsOK S ℓ w n R ∧
    ForRuns fun run exc? =>
      let X := realUnreachedPrims CryptoGames.MLKEM.kyber1024KemKeyGen
      let P := modelPrims X realPEParams
      ∀ (_hKemColl : ∀ targetPk,
            𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen P; pure (pk == targetPk)] {true}
              ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (_hW : CliRAMWidthOK S ℓ qep w n b qStart qs)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hfit : AllGameQueriesFit n (cliGameAdversaryReassoc A)),
        CliRAMConclusion S ℓ w n R run X P exc? (ε + 1 / 2 ^ 112) qep b qStart qs A

/-- Word-RAM CLI PQXDH security over an arbitrary KEM key generation (form 1): as
`CliPqxdhSecurityForRAM`, with the hypotheses of `CliPqxdhSecurityForAnyKem` (key-generation
wire lengths, public-key collision bound, `KemDeltaCorrect P δ_kem`). -/
def CliPqxdhSecurityForAnyKemRAM (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (ForRuns : (CliRun → (List UInt8 → List UInt8 × List UInt8) →
        Option (Inputs → Prop) → Prop) → Prop) : Prop :=
  ∀ (w n : ℕ), RAMWordWindow w → cliWireMin ≤ n → n ≤ ramWireMax →
    SignalPqxdh.SetupFits32 S →
  ∃ R : CliRAMReds,
    CliRAMRedsOK S ℓ w n R ∧
    ForRuns fun run kemKeyGen exc? =>
      let X := realUnreachedPrims kemKeyGen
      let P := modelPrims X realPEParams
      ∀ (_hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
            (kemKeyGen seed).2.length = 3168)
        (_hKemColl : ∀ targetPk,
            𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen P; pure (pk == targetPk)] {true}
              ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (δ_kem : ℝ≥0∞) (_hKemBin : SignalPqxdh.KemDeltaCorrect P δ_kem)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (_hW : CliRAMWidthOK S ℓ qep w n b qStart qs)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hfit : AllGameQueriesFit n (cliGameAdversaryReassoc A)),
        CliRAMConclusion S ℓ w n R run X P exc? δ_kem qep b qStart qs A

end CryptoVerification.E2E.RAM

namespace CryptoVerification.LibsignalCli

open Arm64 Arm64.Process
open CryptoGames.RFC7748 CryptoVerification.E2E CryptoVerification.E2E.RAM CryptoVerification.SignalSession

/-! ## 7. ELF-direct statements -/

/-- `CliPqxdhSecurityForRAM` at the hook-free, unpatched `Program.pureMem` ELF runner `cliRun elf`
with `exc? := some (CliReachesSampleNttStuck elf)` (as `CliPqxdhElfSecure`). -/
abbrev CliPqxdhElfSecureRAM (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (elf : ElfImage) : Prop :=
  CliPqxdhSecurityForRAM S ℓ fun Bound =>
    Bound (cliRun elf) (some (CliReachesSampleNttStuck elf))

/-- `CliPqxdhSecurityForAnyKemRAM` at the `Program.pureMem` ELF runner (as
`CliPqxdhElfSecureAnyKem`). -/
abbrev CliPqxdhElfSecureAnyKemRAM (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (elf : ElfImage) : Prop :=
  CliPqxdhSecurityForAnyKemRAM S ℓ fun Bound =>
    ∀ (kemKeyGen : List UInt8 → List UInt8 × List UInt8),
      Bound (cliRun elf) kemKeyGen (some (CliReachesSampleNttStuck elf))

/-- `bytes` parses as an `ElfImage` satisfying both `CliPqxdhElfCorrect elf` and
`CliPqxdhElfSecureRAM S ℓ elf` (the form-1 counterpart of `CliPqxdhBinaryCorrectAndSecure`). -/
def CliPqxdhBinaryCorrectAndSecureRAM (bytes : List (BitVec 8)) :
    Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliPqxdhElfCorrect elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliPqxdhElfSecureRAM S ℓ elf

/-- The form-1 counterpart of `CliPqxdhBinaryCorrectAndSecureAnyKem`. -/
def CliPqxdhBinaryCorrectAndSecureAnyKemRAM (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliPqxdhElfCorrect elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliPqxdhElfSecureAnyKemRAM S ℓ elf

end CryptoVerification.LibsignalCli
