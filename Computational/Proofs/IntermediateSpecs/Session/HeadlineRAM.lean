/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.BoundsNative
public import Computational.Proofs.IntermediateSpecs.Session.NativeCodecs
public import Computational.Specifications.Session.ComposedNative
public import Computational.Specifications.Session.PrimOracle
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative

/-!
# Word-RAM ("form 1") session security (Lemma 2)

**Checked by Lean.** Retained intermediate Form-1 word-RAM specification (superseded as a promoted
headline by `Computational/Specifications/Session/HeadlineAbstract.lean`). Its import closure
contains nothing from `Reductions/ReductionDsl/` (checked by `scripts/check_dsl_free_closure.py`).

Scope: bounds single-session `SM.gameR` bias on Double Ratchet + SPQR V1 via classical DH CKA
(`dhScheme Dh`), `PRF-PRNG`, and symmetric `FS-AEAD`/PRF/OT-CCA (`BoundsNative.lean`) plus
`2 * sessionKemFailProb`, with no post-quantum / `IND-CCA` confidentiality claim from SPQR's
ML-KEM-768 ratchet (`DEV-C8`).

`SessionSecureRAM ℓ` is the word-RAM counterpart of `SessionSecure ℓ` (`StatementSession.lean`).
It has the same quantifier structure, hypotheses, and bound (`sessionAdvantageBoundG` in
`BoundsNative.lean` plus `2 * sessionKemFailProb`), with the `ReductionDsl` family replaced by a
family of word-RAM transducer bundles (`SessionRAMReds`):

> for every word size `w` and wire-bit bound `n`, there is a family `D` of bundles of word-RAM
> transducers, indexed like `SessionCostedReductionFamily`, every member of which runs within the
> linear word-RAM budgets of §4 (`SessionRAMRedsOK`) and whose adversary maps respect the semantic
> query caps of `sessionCostedReductionsBounded` (`SessionMapsCaps`), such that for every mixture
> `oa` of contexts and `q`-query session adversaries `A o` whose game queries fit in `n` bits, the
> session bias is at most `sessionAdvantageBoundG` at the adversary maps of `D`
> (`SessionRAMReds.toMaps`), plus `2 * sessionKemFailProb`.

Primitives as oracles: a transducer has no macro table (it runs at `RAMMacros.none`). It reaches
the scheme's primitives (symmetric crypto, ML-KEM, the group, point/key conversions, curve checks)
by querying `sessPrimSpec ℓ Pt` (`PrimOracle.lean`). The adversary maps answer those queries with
`sessPrimImpl` at the statement's primitives (`SessPrimArgs.simAdv` / `simCoin`), so each primitive
call costs one query rather than RAM steps.

Caps: each map caps, with `capQ` (`MainSecurity/BitCodec.lean`), the transducer's challenger
queries at `qOut` from `sessionCostedReductionsBounded` and its primitive queries at cost budget
`c`; coins are never capped. Over-cap queries get a fixed default answer and cost nothing. The caps
are part of the adversary maps (hence of the bound), not of the RAM time.

Wires: every transducer talks to its source adversary through the native game codec of the source
game (`nativeGameCodecR`, one query kind) and to its target `unifSpec + (sessPrimSpec ℓ Pt + W)`
(or `unifSpec + sessPrimSpec ℓ Pt` for coins-only PRG targets) through `unifBridge`: coins,
primitive queries, and assumption queries are routed unchanged. Inputs and outputs use `nativeWire`.

Two-stage reductions: `prgRedZero`, `multiRed`, `prgRedAuth`, and `multiRedAuth` are two-stage in
`FsCostedReds`, and here they are `TwoStageRAMTransducer`s run stage 1 then stage 2 at the `unit`
mid-run challenge (both stages at fuel `qR`). The PRG challenge `rc` is a stage-1 input. They are
bounded by `RAMTwoStageBounded … (ramBudget2 w n T T) ∧ RAMTwoStageTotalTime R qR T` with
`T = ramTime fsRatchetCostBudgetN qR n`, as in the PQXDH statement.

Budgets (`ramTime c q n = 2 ^ 16 · c + 1024 · (q + 1)(n + 1) + 1024`): each one-stage transducer
at query fuel `qF` and cost budget `c` satisfies
`RAMTransducerBounded … (ramBudget w n (ramTime c qF n))`. The `(qF, qOut, c)` triples match
`sessionCostedReductionsBounded` via `ratchetCostBudgetN`, `ratchetFsAdapterBudgetN`,
`fsRatchetCostBudgetN`, `spkHopBudgetN`, and `spkLeakRedUBudgetN`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E.RAM

open MainSecurity
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
  CryptoVerification.E2E
  SessionPrim

/-! ## 1. Native game specifications -/

/-- Session game spec. -/
abbrev SessG (ℓ : ℕ) := SM.spec (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes

/-- Fig. 8 game spec. -/
abbrev Fig8G (Pt : Type) (ℓ : ℕ) :=
  SM.spec (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
    (LibsignalSim.Fig8C Pt)

/-- Fig. 8 `DeliverForge` game spec. -/
abbrev Fig8DFG (Pt : Type) (ℓ : ℕ) :=
  SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
    (LibsignalSim.Fig8C Pt)

/-- FS-AEAD game spec (`FsAdv`). -/
abbrev FsG (Pt : Type) (ℓ : ℕ) :=
  FSAEAD.spec (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LCt)

/-- FS-AEAD game spec on `(header, public part)` associated data (`FsPubAdv`). -/
abbrev FsPubG (Pt : Type) (ℓ : ℕ) :=
  FSAEAD.spec (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt)

/-- Indexed OT-CCA oracles (`SlotAdv` is `OracleComp (unifSpec + SlotG) Bool`). -/
abbrev SlotG (Pt : Type) (ℓ : ℕ) :=
  AEADScheme.otccaSpec (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt

/-- CKA game spec against `dhScheme Dh`. -/
abbrev CkaG (Pt : Type) := CKA.spec (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt

/-- PRF-PRNG game spec against `rootPRNG`. -/
abbrev PrngG (Pt : Type) := PRFPRNG.spec (BitVec 256) Pt (BitVec 256)

/-- Salt-PRF oracle. -/
abbrev SaltPrfG := MACScheme.prfSpec Salt32 DerivedMessageKeys

/-- Wire OT-CCA oracles. -/
abbrev WireG (ℓ : ℕ) :=
  WireAEAD.wireSpec SerializedIdentityKeys SignalHeader (Plain ℓ) (List (BitVec 8)) (BitVec 64)

/-- Point-PRF oracle (`extractPRF`). -/
abbrev PtPrfG (Pt : Type) := MACScheme.prfSpec Pt (BitVec 256)

/-! ## 2. Codecs, wires, primitive oracle, caps -/

/-- Native game codec of a source game: structural answer codecs, a single query kind. -/
def gameOf {ι : Type} (G : OracleSpec ι) [BitCodec G.Domain] [OracleRangeCodec G] :
    GameWireCodec G :=
  nativeGameCodecR G (fun _ => 0)

/-- The primitives of the session scheme. The transducers query them through `sessPrimSpec ℓ Pt`
and the adversary maps answer those queries with `sessPrimImpl` at these primitives. -/
structure SessPrimArgs (ℓ : ℕ) (Pt : Type) where
  C : Crypto
  K : LibsignalSpqrV1.MlKem
  Dh : DHFun (BitVec 256) Pt
  encPt : Pt → Bytes
  encT : Pt → PublicKey
  decT : PublicKey → Option Pt
  lam : Pt

section Wires

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
variable {ι ιW : Type} {G : OracleSpec ι}

/-- Wire of a transducer from source game `G` into the native target
`unifSpec + (sessPrimSpec ℓ Pt + W)`: its coins, the primitive oracle, and the assumption oracles
`W`, routed unchanged. Input `In`, source-adversary input `aIn`, Boolean source and target
outputs. -/
def advWire (W : OracleSpec ιW) (g : GameWireCodec G) {In aIn : Type} [BitCodec In]
    [BitCodec aIn] (dIn : In) (dA : aIn) :
    TransducerWireSpec G (sessPrimSpec ℓ Pt + W) (unifSpec + (sessPrimSpec ℓ Pt + W))
      In aIn Bool Bool where
  cIn := nativeWire dIn
  cAIn := nativeWire dA
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge := unifBridge (sessPrimSpec ℓ Pt + W)

/-- Wire of a transducer from source game `G` into the coins-plus-primitives target
`unifSpec + sessPrimSpec ℓ Pt`. -/
def coinWire (g : GameWireCodec G) {In aIn : Type} [BitCodec In] [BitCodec aIn] (dIn : In)
    (dA : aIn) : TransducerWireSpec G (sessPrimSpec ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt)
      In aIn Bool Bool where
  cIn := nativeWire dIn
  cAIn := nativeWire dA
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge := unifBridge (sessPrimSpec ℓ Pt)

/-- Two-stage version of `advWire`, with `unit` mid-run challenge and stage-2 input. -/
def advWire2 (W : OracleSpec ιW) (g : GameWireCodec G) {In aIn : Type} [BitCodec In]
    [BitCodec aIn] (dIn : In) (dA : aIn) :
    TwoStageWireSpec G (sessPrimSpec ℓ Pt + W) (sessPrimSpec ℓ Pt + W)
      (unifSpec + (sessPrimSpec ℓ Pt + W)) In Unit Unit aIn Bool Bool where
  cIn₁ := nativeWire dIn
  cCh := nativeWire ()
  cIn₂ := nativeWire ()
  cAIn := nativeWire dA
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge₁ := unifBridge (sessPrimSpec ℓ Pt + W)
  bridge₂ := unifBridge (sessPrimSpec ℓ Pt + W)

/-- Two-stage version of `coinWire`, with `unit` mid-run challenge and stage-2 input. -/
def coinWire2 (g : GameWireCodec G) {In aIn : Type} [BitCodec In] [BitCodec aIn] (dIn : In)
    (dA : aIn) :
    TwoStageWireSpec G (sessPrimSpec ℓ Pt) (sessPrimSpec ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt)
      In Unit Unit aIn Bool Bool where
  cIn₁ := nativeWire dIn
  cCh := nativeWire ()
  cIn₂ := nativeWire ()
  cAIn := nativeWire dA
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge₁ := unifBridge (sessPrimSpec ℓ Pt)
  bridge₂ := unifBridge (sessPrimSpec ℓ Pt)

/-- Query classes of an assumption-target run: class `0` = assumption queries (`W`), class `1` =
primitive queries. Coins are never capped. -/
def advCls (ιW : Type) : Fin 2 → ℕ ⊕ (SessPrimQuery ℓ Pt ⊕ ιW) → Bool
  | j, .inr (.inr _) => j == 0
  | j, .inr (.inl _) => j == 1
  | _, .inl _ => false

/-- Query class of a coins-target run: class `0` = primitive queries. -/
def coinCls : Fin 1 → ℕ ⊕ SessPrimQuery ℓ Pt → Bool
  | _, .inr _ => true
  | _, .inl _ => false

/-- Answers given by `capQ` to over-cap queries (never to coins, which are not capped). -/
def advDflt (W : OracleSpec ιW) [∀ t, Inhabited (W t)] :
    (i : ℕ ⊕ (SessPrimQuery ℓ Pt ⊕ ιW)) → (unifSpec + (sessPrimSpec ℓ Pt + W)) i
  | .inl _ => (0 : Fin _)
  | .inr (.inl _) => default
  | .inr (.inr _) => default

/-- `advDflt` for the coins-plus-primitives target. -/
def coinDflt : (i : ℕ ⊕ SessPrimQuery ℓ Pt) → (unifSpec + sessPrimSpec ℓ Pt) i
  | .inl _ => (0 : Fin _)
  | .inr _ => default

end Wires

section Sim

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {ιW : Type}

/-- `sessPrimImpl` at the primitives `P`. -/
def SessPrimArgs.impl (P : SessPrimArgs ℓ Pt) : QueryImpl (sessPrimSpec ℓ Pt) ProbComp :=
  sessPrimImpl ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam

/-- Answer primitive queries by `P.impl`; forward coins and `W` queries unchanged. -/
def SessPrimArgs.simAdv (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) :
    QueryImpl (unifSpec + (sessPrimSpec ℓ Pt + W)) (OracleComp (unifSpec + W)) where
  toFun
  | .inl u => (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (unifSpec u))
  | .inr (.inl p) => liftM (P.impl p)
  | .inr (.inr t) => (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) (W t))

/-- Answer primitive queries by `P.impl`; forward coins unchanged. -/
def SessPrimArgs.simCoin (P : SessPrimArgs ℓ Pt) :
    QueryImpl (unifSpec + sessPrimSpec ℓ Pt) ProbComp where
  toFun
  | .inl u => (query (spec := unifSpec) u : ProbComp (unifSpec u))
  | .inr p => P.impl p

end Sim

/-! ## 3. Transducer bundles and their adversary maps -/

/-- Word-RAM transducers of the leaked-signed-pre-key reductions (`SpkCostedReds`). -/
structure SpkRAMReds where
  spkLeakRed : OracleRAMTransducer
  spkLeakRedU : OracleRAMTransducer
  hop2PrgRedK : ℕ → OracleRAMTransducer
  hop2PrfRedK : ℕ → OracleRAMTransducer

/-- Word-RAM transducers of the Fig. 8 reductions (`Fig8CostedReds`), indexed as `Fig8Maps`. -/
structure Fig8RAMReds where
  challSim : OracleRAMTransducer
  privRedB : ℕ → OracleRAMTransducer
  redCKAAuth : Option ℕ → OracleRAMTransducer
  redPRNGAuth : Option ℕ → ℕ → OracleRAMTransducer
  redFSAuth : Bool → Bool → ℕ → Option ℕ → ℕ → OracleRAMTransducer
  redCKAPriv : Option ℕ → ℕ → OracleRAMTransducer
  redCKAPrivU : Option ℕ → ℕ → OracleRAMTransducer
  redPRNGPriv : Option ℕ → ℕ → OracleRAMTransducer
  redFSPriv : ℕ → OracleRAMTransducer
  redFSPrivCoin : ℕ → OracleRAMTransducer

/-- Word-RAM transducers of the FS-AEAD reductions (`FsCostedReds`), indexed as `FsMaps`. The four
hybrids `prgRedZero`, `multiRed`, `prgRedAuth`, `multiRedAuth` are two-stage, as in
`FsCostedReds`. -/
structure FsRAMReds where
  pubRed : OracleRAMTransducer
  prgRedZero : ℕ → TwoStageRAMTransducer
  multiRed : Bool → TwoStageRAMTransducer
  slotSaltRed : ℕ → OracleRAMTransducer
  lSaltRed : OracleRAMTransducer
  slotWireRed : ℕ → OracleRAMTransducer
  lWireRed : OracleRAMTransducer
  prgRedAuth : ℕ → TwoStageRAMTransducer
  multiRedAuth : Bool → TwoStageRAMTransducer

/-- Word-RAM transducers of all session reductions (`SessionCostedReductions`), indexed as
`SessionMaps`. -/
structure SessionRAMReds where
  spk : SpkRAMReds
  fig8 : Fig8RAMReds
  fs : FsRAMReds
  simFig8 : OracleRAMTransducer
  simDeliverForge : OracleRAMTransducer
  epoch0Red : OracleRAMTransducer
  uniformStartRed : OracleRAMTransducer
  challSimDF : OracleRAMTransducer
  B_cka : Option ℕ → ℕ → OracleRAMTransducer
  B_prng : Option ℕ → ℕ → OracleRAMTransducer
  B_fs : Bool → Bool → ℕ → Option ℕ → ℕ → OracleRAMTransducer
  B_cka_u : Option ℕ → Bool → OracleRAMTransducer
  B_prng_u : Option ℕ → Bool → ℕ → OracleRAMTransducer
  B_fs_u : Bool → Bool → ℕ → Option ℕ → Bool → ℕ → OracleRAMTransducer

section Run

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
variable {ι ιW : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]

/-- One adversary map into an assumption game `W`: run `R` on `A` (word size `w`, no macros, query
fuel `qF`), cap its `W` queries at `qOut` and its primitive queries at `c` (`capQ`), and answer the
primitive queries with the primitives `P`. -/
def runAdv (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    (dIn : In) (dA : aIn) (w qF qOut c : ℕ) (R : OracleRAMTransducer)
    (A : aIn → OracleComp (unifSpec + G) Bool) (x : In) : OracleComp (unifSpec + W) Bool :=
  simulateQ (P.simAdv W)
    (capQ (advCls ℓ Pt ιW) ![qOut, c] (advDflt ℓ Pt W)
      (R.eval w RAMMacros.none (advWire ℓ Pt W g dIn dA) A x qF))

/-- One adversary map into a coins-only game: as `runAdv`, with no assumption oracles. -/
def runCoin (P : SessPrimArgs ℓ Pt) (g : GameWireCodec G) (dIn : In) (dA : aIn) (w qF c : ℕ)
    (R : OracleRAMTransducer) (A : aIn → OracleComp (unifSpec + G) Bool) (x : In) :
    ProbComp Bool :=
  simulateQ P.simCoin
    (capQ (coinCls ℓ Pt) ![c] (coinDflt ℓ Pt)
      (R.eval w RAMMacros.none (coinWire ℓ Pt g dIn dA) A x qF))

/-- Two-stage `runAdv`: stage 1 then stage 2 at `()`, both at fuel `qF`; the caps bound both
stages together. -/
def runAdv2 (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    (dIn : In) (dA : aIn) (w qF qOut c : ℕ) (R : TwoStageRAMTransducer)
    (A : aIn → OracleComp (unifSpec + G) Bool) (x : In) : OracleComp (unifSpec + W) Bool :=
  simulateQ (P.simAdv W)
    (capQ (advCls ℓ Pt ιW) ![qOut, c] (advDflt ℓ Pt W) (do
      let r ← R.eval1 w RAMMacros.none (advWire2 ℓ Pt W g dIn dA) A x qF
      R.eval2 w RAMMacros.none (advWire2 ℓ Pt W g dIn dA) r.2 () qF))

/-- Two-stage `runCoin`. -/
def runCoin2 (P : SessPrimArgs ℓ Pt) (g : GameWireCodec G) (dIn : In) (dA : aIn) (w qF c : ℕ)
    (R : TwoStageRAMTransducer) (A : aIn → OracleComp (unifSpec + G) Bool) (x : In) :
    ProbComp Bool :=
  simulateQ P.simCoin
    (capQ (coinCls ℓ Pt) ![c] (coinDflt ℓ Pt) (do
      let r ← R.eval1 w RAMMacros.none (coinWire2 ℓ Pt g dIn dA) A x qF
      R.eval2 w RAMMacros.none (coinWire2 ℓ Pt g dIn dA) r.2 () qF))

end Run

section Maps

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ}

/-- The FS-AEAD query fuel `min (2 q) (q + 2)` of `sessionCostedReductionsBounded`. -/
def fsQ (q : ℕ) : ℕ := min (2 * q) (q + 2)

/-- Spk adversary maps at primitives `P`, word size `w`, session query fuel `q`; the
`(qF, qOut, c)` of each map are those of `spkCostedBounds q qep`. `spkLeakRed` / `hop2PrfRedK`
take the pre-key seed `s` as input; `hop2PrgRedK` takes `(s, rc)`; `spkLeakRedU` runs its source
family at the seed it chooses (`aIn = BitVec 256`). -/
def SpkRAMReds.toMaps (P : SessPrimArgs ℓ Pt) (w q qep : ℕ) (R : SpkRAMReds) : SpkMaps Pt ℓ where
  spkLeakRed s A :=
    runAdv P (PtPrfG Pt) (gameOf (SessG ℓ)) (0 : BitVec 256) () w q (q + 1)
      (spkHopBudgetN q qep ℓ) R.spkLeakRed (fun _ => A) s
  spkLeakRedU A :=
    runAdv P (PtPrfG Pt) (gameOf (PtPrfG Pt)) () (0 : BitVec 256) w (q + 1) (q + 1)
      (spkLeakRedUBudgetN q) R.spkLeakRedU A ()
  hop2PrgRedK j s A := fun rc =>
    runCoin P (gameOf (SessG ℓ)) ((0 : BitVec 256), rc) () w q (spkHopBudgetN q qep ℓ)
      (R.hop2PrgRedK j) (fun _ => A) (s, rc)
  hop2PrfRedK j s A :=
    runAdv P (PtPrfG Pt) (gameOf (SessG ℓ)) (0 : BitVec 256) () w q q
      (spkHopBudgetN q qep ℓ) (R.hop2PrfRedK j) (fun _ => A) s

/-- Fig. 8 adversary maps at Fig. 8 query fuel `q`; `(qF, qOut, c)` of `fig8CostedBounds q qep`. -/
def Fig8RAMReds.toMaps (P : SessPrimArgs ℓ Pt) (w q qep : ℕ) (R : Fig8RAMReds) :
    Fig8Maps Pt ℓ :=
  let c := ratchetCostBudgetN q qep
  let g := gameOf (Fig8G Pt ℓ)
  { challSim := fun A => runAdv P (Fig8G Pt ℓ) g () () w q q c R.challSim (fun _ => A) ()
    privRedB := fun i A => runAdv P (Fig8G Pt ℓ) g () () w q q c (R.privRedB i) (fun _ => A) ()
    redCKAAuth := fun tL A =>
      runAdv P (CkaG Pt) g () () w q (min (2 * q) (q + 2)) c (R.redCKAAuth tL) (fun _ => A) ()
    redPRNGAuth := fun tL t A =>
      runAdv P (PrngG Pt) g () () w q (min (2 + 2 * q) (q + 3)) c
        (R.redPRNGAuth tL t) (fun _ => A) ()
    redFSAuth := fun stage la j tL t A =>
      runAdv P (FsG Pt ℓ) g () () w q (min (2 * q) (q + 2)) c
        (R.redFSAuth stage la j tL t) (fun _ => A) ()
    redCKAPriv := fun tL i A =>
      runAdv P (CkaG Pt) g () () w q (min (2 * q) (q + 2)) c (R.redCKAPriv tL i) (fun _ => A) ()
    redCKAPrivU := fun tL i A =>
      runAdv P (CkaG Pt) g () () w q (min (2 * q) (q + 2)) c (R.redCKAPrivU tL i) (fun _ => A) ()
    redPRNGPriv := fun tL i A =>
      runAdv P (PrngG Pt) g () () w q (min (2 + 2 * q) (min (q + 3) (2 * qep + 2))) c
        (R.redPRNGPriv tL i) (fun _ => A) ()
    redFSPriv := fun i A =>
      runAdv P (FsG Pt ℓ) g () () w q (min (2 * q) (q + 2)) c (R.redFSPriv i) (fun _ => A) ()
    redFSPrivCoin := fun i A =>
      runAdv P (FsG Pt ℓ) g () () w q (min (2 * q) (q + 2)) c (R.redFSPrivCoin i) (fun _ => A) () }

/-- FS-AEAD adversary maps at FS-AEAD query fuel `qR`; `(qF, qOut, c)` of `fsCostedBounds qR qep`.
The PRG hybrids take the PRG challenge `rc` as input. -/
def FsRAMReds.toMaps (P : SessPrimArgs ℓ Pt) (w qR qep : ℕ) (R : FsRAMReds) : FsMaps Pt ℓ :=
  let cA := ratchetFsAdapterBudgetN qR qep
  let cH := fsRatchetCostBudgetN qR qep
  { pubRed := fun A =>
      runAdv P (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) () () w qR qR cA R.pubRed (fun _ => A) ()
    prgRedZero := fun m A rc =>
      runCoin2 P (gameOf (FsPubG Pt ℓ)) rc () w qR cH (R.prgRedZero m) (fun _ => A) rc
    multiRed := fun la A =>
      runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) () () w qR qR cH (R.multiRed la)
        (fun _ => A) ()
    slotSaltRed := fun m A =>
      runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) () () w qR qR cA (R.slotSaltRed m)
        (fun _ => A) ()
    lSaltRed := fun A =>
      runAdv P SaltPrfG (gameOf (SlotG Pt ℓ)) () () w qR qR cA R.lSaltRed (fun _ => A) ()
    slotWireRed := fun m A =>
      runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) () () w qR qR cA (R.slotWireRed m)
        (fun _ => A) ()
    lWireRed := fun A =>
      runAdv P (WireG ℓ) (gameOf (SlotG Pt ℓ)) () () w qR qR cA R.lWireRed (fun _ => A) ()
    prgRedAuth := fun m A rc =>
      runCoin2 P (gameOf (FsPubG Pt ℓ)) rc () w qR cH (R.prgRedAuth m) (fun _ => A) rc
    multiRedAuth := fun la A =>
      runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) () () w qR qR cH (R.multiRedAuth la)
        (fun _ => A) () }

/-- Session adversary maps at session query fuel `q` (Spk maps at `(q, qep)`, Fig. 8 maps at
`(q, qep + 1)`, FS-AEAD maps at `(fsQ q, qep + 1)`); `(qF, qOut, c)` of
`sessionCostedReductionsBounded`. -/
def SessionRAMReds.toMaps (P : SessPrimArgs ℓ Pt) (w q qep : ℕ) (R : SessionRAMReds) :
    SessionMaps Pt ℓ :=
  let c := ratchetCostBudgetN q (qep + 1)
  let gS := gameOf (SessG ℓ)
  let gD := gameOf (Fig8DFG Pt ℓ)
  { spk := R.spk.toMaps P w q qep
    fig8 := R.fig8.toMaps P w q (qep + 1)
    fs := R.fs.toMaps P w (fsQ q) (qep + 1)
    simFig8 := fun A => runAdv P (Fig8G Pt ℓ) gS () () w q q c R.simFig8 (fun _ => A) ()
    simDeliverForge := fun A =>
      runAdv P (Fig8DFG Pt ℓ) gS () () w q q c R.simDeliverForge (fun _ => A) ()
    epoch0Red := fun A rc => runCoin P gS rc () w q c R.epoch0Red (fun _ => A) rc
    uniformStartRed := fun A rc => runCoin P gS rc () w q c R.uniformStartRed (fun _ => A) rc
    challSimDF := fun A => runAdv P (Fig8DFG Pt ℓ) gD () () w q q c R.challSimDF (fun _ => A) ()
    B_cka := fun tL t A =>
      runAdv P (CkaG Pt) gD () () w q (2 + 2 * q) c (R.B_cka tL t) (fun _ => A) ()
    B_prng := fun tL t A =>
      runAdv P (PrngG Pt) gD () () w q (min (2 + 2 * q) (q + 3)) c (R.B_prng tL t) (fun _ => A) ()
    B_fs := fun stage la j tL t A =>
      runAdv P (FsG Pt ℓ) gD () () w q (min (2 * q) (q + 2)) c
        (R.B_fs stage la j tL t) (fun _ => A) ()
    B_cka_u := fun tL par A =>
      runAdv P (CkaG Pt) gD () () w q (2 + 2 * q) c (R.B_cka_u tL par) (fun _ => A) ()
    B_prng_u := fun tL par t A =>
      runAdv P (PrngG Pt) gD () () w q (min (2 + 2 * q) (q + 3)) c
        (R.B_prng_u tL par t) (fun _ => A) ()
    B_fs_u := fun stage la j tL par t A =>
      runAdv P (FsG Pt ℓ) gD () () w q (min (2 * q) (q + 2)) c (R.B_fs_u stage la j tL par t)
        (fun _ => A) () }

end Maps

/-! ## 4. Resource bounds -/

section Bounds

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}

/-- One transducer from source game `G` into the native target `unifSpec + (sessPrimSpec + W)`:
word size `w`, no macros, query fuel `qF`, linear time `ramTime c qF n`. (Its query caps are
imposed in the adversary maps, `runAdv`.) -/
def AdvRedOK {ι ιW : Type} {G : OracleSpec ι} (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] (g : GameWireCodec G) {In aIn : Type} [BitCodec In]
    [BitCodec aIn] (dIn : In) (dA : aIn) (w n qF c : ℕ) (R : OracleRAMTransducer) : Prop :=
  RAMTransducerBounded (advWire ℓ Pt W g dIn dA) R RAMMacros.none qF
    (ramBudget w n (ramTime c qF n))

/-- One transducer from source game `G` into the coins-plus-primitives target, linear time
`ramTime c qF n`. -/
def CoinRedOK {ι : Type} {G : OracleSpec ι} (g : GameWireCodec G) {In aIn : Type} [BitCodec In]
    [BitCodec aIn] (dIn : In) (dA : aIn) (w n qF c : ℕ) (R : OracleRAMTransducer) : Prop :=
  RAMTransducerBounded (coinWire ℓ Pt g dIn dA) R RAMMacros.none qF
    (ramBudget w n (ramTime c qF n))

/-- Two-stage `AdvRedOK`, as `RAMRed2OK` (`Pqxdh/Security/HeadlineRAM.lean`): both stages at fuel
`qF` and time `ramTime c qF n`, and the 1x total cap over both stages together. -/
def AdvRed2OK {ι ιW : Type} {G : OracleSpec ι} (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] (g : GameWireCodec G) {In aIn : Type} [BitCodec In]
    [BitCodec aIn] (dIn : In) (dA : aIn) (w n qF c : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  RAMTwoStageBounded (advWire2 ℓ Pt W g dIn dA) R RAMMacros.none qF qF
      (ramBudget2 w n (ramTime c qF n) (ramTime c qF n)) ∧
    RAMTwoStageTotalTime R qF (ramTime c qF n)

/-- Two-stage `CoinRedOK`. -/
def CoinRed2OK {ι : Type} {G : OracleSpec ι} (g : GameWireCodec G) {In aIn : Type} [BitCodec In]
    [BitCodec aIn] (dIn : In) (dA : aIn) (w n qF c : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  RAMTwoStageBounded (coinWire2 ℓ Pt g dIn dA) R RAMMacros.none qF qF
      (ramBudget2 w n (ramTime c qF n) (ramTime c qF n)) ∧
    RAMTwoStageTotalTime R qF (ramTime c qF n)

/-- Resource bounds of `SpkRAMReds` (the `(qF, c)` of `spkCostedBounds q qep`). -/
def SpkRAMRedsOK (Pt : Type) [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (w n : ℕ) (q qep : ℕ)
    (R : SpkRAMReds) : Prop :=
  AdvRedOK (Pt := Pt) (ℓ := ℓ) (PtPrfG Pt) (gameOf (SessG ℓ)) (0 : BitVec 256) () w n q
      (spkHopBudgetN q qep ℓ) R.spkLeakRed ∧
    AdvRedOK (Pt := Pt) (ℓ := ℓ) (PtPrfG Pt) (gameOf (PtPrfG Pt)) () (0 : BitVec 256) w n (q + 1)
      (spkLeakRedUBudgetN q) R.spkLeakRedU ∧
    (∀ k < spkSwapHybridCount, ∀ rc : BitVec 256 × BitVec 256,
      CoinRedOK (Pt := Pt) (ℓ := ℓ) (gameOf (SessG ℓ)) ((0 : BitVec 256), rc) () w n q
        (spkHopBudgetN q qep ℓ) (R.hop2PrgRedK k)) ∧
    (∀ k < spkSwapHybridCount,
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (PtPrfG Pt) (gameOf (SessG ℓ)) (0 : BitVec 256) () w n q
        (spkHopBudgetN q qep ℓ) (R.hop2PrfRedK k))

/-- Resource bounds of `Fig8RAMReds` (the `(qF, c)` of `fig8CostedBounds q qep`). -/
def Fig8RAMRedsOK (Pt : Type) [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (w n : ℕ) (q qep : ℕ)
    (R : Fig8RAMReds) : Prop :=
  let c := ratchetCostBudgetN q qep
  let g := gameOf (Fig8G Pt ℓ)
  AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8G Pt ℓ) g () () w n q c R.challSim ∧
    (∀ i < qep + 1, AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8G Pt ℓ) g () () w n q c (R.privRedB i)) ∧
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) g () () w n q c (R.redCKAAuth tL)) ∧
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
      ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2),
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) g () () w n q c (R.redPRNGAuth tL t)) ∧
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
      ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2), ∀ j < q + 1, ∀ stage la : Bool,
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) g () () w n q c (R.redFSAuth stage la j tL t)) ∧
    (∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) g () () w n q c (R.redCKAPriv tL i)) ∧
    (∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) g () () w n q c (R.redCKAPrivU tL i)) ∧
    (∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) g () () w n q c (R.redPRNGPriv tL i)) ∧
    (∀ i < qep + 1, AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) g () () w n q c (R.redFSPriv i)) ∧
    (∀ i < qep + 1,
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) g () () w n q c (R.redFSPrivCoin i))

/-- Resource bounds of `FsRAMReds` (the `(qF, c)` of `fsCostedBounds qR qep`; the four hybrids
two-stage). -/
def FsRAMRedsOK (Pt : Type) [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (w n : ℕ) (qR qep : ℕ)
    (R : FsRAMReds) : Prop :=
  let cA := ratchetFsAdapterBudgetN qR qep
  let cH := fsRatchetCostBudgetN qR qep
  AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) () () w n qR cA R.pubRed ∧
    (∀ j < fsSlotCount qR, ∀ rc : BitVec 256 × BitVec 256,
      CoinRed2OK (Pt := Pt) (ℓ := ℓ) (gameOf (FsPubG Pt ℓ)) rc () w n qR cH
        (R.prgRedZero (FSAEAD.Thm5.slotToHybridHopIndex qR j))) ∧
    (∀ la : Bool,
      AdvRed2OK (Pt := Pt) (ℓ := ℓ) (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) () () w n qR cH
        (R.multiRed la)) ∧
    (∀ j < fsSlotCount qR,
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) () () w n qR cA
        (R.slotSaltRed (FSAEAD.Thm5.slotToHybridHopIndex qR j))) ∧
    AdvRedOK (Pt := Pt) (ℓ := ℓ) SaltPrfG (gameOf (SlotG Pt ℓ)) () () w n qR cA R.lSaltRed ∧
    (∀ j < fsSlotCount qR,
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) () () w n qR cA
        (R.slotWireRed (FSAEAD.Thm5.slotToHybridHopIndex qR j))) ∧
    AdvRedOK (Pt := Pt) (ℓ := ℓ) (WireG ℓ) (gameOf (SlotG Pt ℓ)) () () w n qR cA R.lWireRed ∧
    (∀ j < fsSlotCount qR, ∀ rc : BitVec 256 × BitVec 256,
      CoinRed2OK (Pt := Pt) (ℓ := ℓ) (gameOf (FsPubG Pt ℓ)) rc () w n qR cH
        (R.prgRedAuth (FSAEAD.Thm5.slotToHybridHopIndex qR j))) ∧
    (∀ la : Bool,
      AdvRed2OK (Pt := Pt) (ℓ := ℓ) (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) () () w n qR cH
        (R.multiRedAuth la))

/-- Resource bounds of `SessionRAMReds` (the `(qF, c)` of `sessionCostedReductionsBounded`,
budget `ratchetCostBudgetN q (qep + 1)`). -/
def SessionRAMRedsOK (Pt : Type) [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (w n : ℕ) (qep q : ℕ)
    (R : SessionRAMReds) : Prop :=
  let c := ratchetCostBudgetN q (qep + 1)
  let gS := gameOf (SessG ℓ)
  let gD := gameOf (Fig8DFG Pt ℓ)
  SpkRAMRedsOK Pt ℓ w n q qep R.spk ∧
    Fig8RAMRedsOK Pt ℓ w n q (qep + 1) R.fig8 ∧
    FsRAMRedsOK Pt ℓ w n (fsQ q) (qep + 1) R.fs ∧
    AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8G Pt ℓ) gS () () w n q c R.simFig8 ∧
    AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8DFG Pt ℓ) gS () () w n q c R.simDeliverForge ∧
    (∀ rc : BitVec 256 × BitVec 256,
      CoinRedOK (Pt := Pt) (ℓ := ℓ) gS rc () w n q c R.epoch0Red) ∧
    (∀ rc : BitVec 256 × BitVec 256,
      CoinRedOK (Pt := Pt) (ℓ := ℓ) gS rc () w n q c R.uniformStartRed) ∧
    AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8DFG Pt ℓ) gD () () w n q c R.challSimDF ∧
    (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) gD () () w n q c (R.B_cka (some (t - 2)) t) ∧
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) gD () () w n q c (R.B_prng (some (t - 2)) t) ∧
      (∀ j < q, ∀ stage la : Bool,
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) gD () () w n q c
          (R.B_fs stage la j (some (t - 2)) t))) ∧
    (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) gD () () w n q c (R.B_cka (some (t - 3)) t) ∧
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) gD () () w n q c (R.B_prng (some (t - 3)) t) ∧
      (∀ j < q, ∀ stage la : Bool,
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) gD () () w n q c
          (R.B_fs stage la j (some (t - 3)) t))) ∧
    (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) gD () () w n q c (R.B_cka_u tL par) ∧
      (∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) gD () () w n q c (R.B_prng_u tL par t) ∧
        (∀ j < q, ∀ stage la : Bool,
          AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) gD () () w n q c
            (R.B_fs_u stage la j tL par t))))


/-- Semantic query caps of the adversary maps: the `MakesAtMostQueries` conjuncts of
`fig8CostedBounds q (qep + 1)` and `sessionCostedReductionsBounded`, verbatim over `SessionMaps`. -/
def SessionMapsCaps [DecidableEq Pt] (qep q : ℕ) (S : SessionMaps Pt ℓ) : Prop :=
  let qe := qep + 1
  (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ A : Fig8Adv Pt ℓ, SM.MakesAtMostQueries A q →
      CKA.MakesAtMostQueries (S.fig8.redCKAAuth tL A) (min (2 * q) (q + 2))) ∧
  (∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    ∀ A : Fig8Adv Pt ℓ, SM.MakesAtMostQueries A q →
      CKA.MakesAtMostQueries (S.fig8.redCKAPriv tL i A) (min (2 * q) (q + 2))) ∧
  (∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    ∀ A : Fig8Adv Pt ℓ, SM.MakesAtMostQueries A q →
      CKA.MakesAtMostQueries (S.fig8.redCKAPrivU tL i A) (min (2 * q) (q + 2))) ∧
  (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2),
      ∀ A : Fig8Adv Pt ℓ, SM.MakesAtMostQueries A q →
        PRFPRNG.MakesAtMostQueries (S.fig8.redPRNGAuth tL t A) (min (2 + 2 * q) (q + 3))) ∧
  (∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    ∀ A : Fig8Adv Pt ℓ, SM.MakesAtMostQueries A q →
      PRFPRNG.MakesAtMostQueries (S.fig8.redPRNGPriv tL i A)
        (min (2 + 2 * q) (min (q + 3) (2 * qe + 2)))) ∧
  (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ j < q + 1, ∀ stage la : Bool,
      ∀ A : Fig8Adv Pt ℓ, SM.MakesAtMostQueries A q →
        FSAEAD.MakesAtMostQueries (S.fig8.redFSAuth stage la j tL t A) (min (2 * q) (q + 2))) ∧
  (∀ i < qe + 1,
    ∀ A : Fig8Adv Pt ℓ, SM.MakesAtMostQueries A q →
      FSAEAD.MakesAtMostQueries (S.fig8.redFSPriv i A) (min (2 * q) (q + 2))) ∧
  (∀ i < qe + 1,
    ∀ A : Fig8Adv Pt ℓ, SM.MakesAtMostQueries A q →
      FSAEAD.MakesAtMostQueries (S.fig8.redFSPrivCoin i A) (min (2 * q) (q + 2))) ∧
  (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    ∀ A : Fig8AdvDF Pt ℓ, A.IsQueryBoundP (· matches .inr _) q →
      PRFPRNG.MakesAtMostQueries (S.B_prng (some (t - 2)) t A) (min (2 + 2 * q) (q + 3)) ∧
      (∀ j < q, ∀ stage la : Bool,
        FSAEAD.MakesAtMostQueries (S.B_fs stage la j (some (t - 2)) t A) (min (2 * q) (q + 2)))) ∧
  (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    ∀ A : Fig8AdvDF Pt ℓ, A.IsQueryBoundP (· matches .inr _) q →
      PRFPRNG.MakesAtMostQueries (S.B_prng (some (t - 3)) t A) (min (2 + 2 * q) (q + 3)) ∧
      (∀ j < q, ∀ stage la : Bool,
        FSAEAD.MakesAtMostQueries (S.B_fs stage la j (some (t - 3)) t A) (min (2 * q) (q + 2)))) ∧
  (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ A : Fig8AdvDF Pt ℓ, A.IsQueryBoundP (· matches .inr _) q →
        PRFPRNG.MakesAtMostQueries (S.B_prng_u tL par t A) (min (2 + 2 * q) (q + 3)) ∧
        (∀ j < q, ∀ stage la : Bool,
          FSAEAD.MakesAtMostQueries (S.B_fs_u stage la j tL par t A) (min (2 * q) (q + 2))))

/-- Largest time budget of any session transducer at `(q, qep)`, as a sum (used only in the
word-width side condition `RAMWidthOK`). -/
def sessionRAMTimeMax (ℓ : ℕ) (qep q n : ℕ) : ℕ :=
  ramTime
    (ratchetCostBudgetN (q + 2) (qep + 1) + ratchetFsAdapterBudgetN (q + 2) (qep + 1) +
      fsRatchetCostBudgetN (q + 2) (qep + 1) + spkHopBudgetN q qep ℓ + spkLeakRedUBudgetN q)
    (q + 2) n

end Bounds

/-! ## 5. The statement -/

/-- Families of `SessionRAMReds`, indexed as `SessionCostedReductionFamily`. -/
abbrev SessionRAMFamily (Pt : Type) :=
  (C : Crypto) → (K : LibsignalSpqrV1.MlKem) → (idA idB : IdentityKey) →
  (Dh : DHFun (BitVec 256) Pt) → (encPt : Pt → Bytes) →
  (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
  (lam : Pt) → (qep q : ℕ) → SessionRAMReds

/-- Smallest permitted wire-bit bound `n` for the session statement (`2 ^ 16`). -/
def sessionWireMin : ℕ := 2 ^ 16

/-- Word-RAM session security (Lemma 2, form 1): for every word size `w` in the window and
wire-bit bound `sessionWireMin ≤ n ≤ ramWireMax`, there is a family `D` of word-RAM transducer
bundles, every member resource-bounded (`SessionRAMRedsOK`) with semantically capped adversary maps
(`SessionMapsCaps`), such that, under the hypotheses of `SessionSecure`, every mixture of `q`-query
session adversaries whose game queries fit in `n` bits has `SM.gameR` bias at most
`sessionAdvantageBoundG` at the maps of `D` (primitive queries answered by `sessPrimImpl` at the
statement's primitives) plus `2 * sessionKemFailProb`. -/
def SessionSecureRAM {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  ∀ (w n : ℕ), RAMWordWindow w → sessionWireMin ≤ n → n ≤ ramWireMax →
  ∃ D : SessionRAMFamily Pt,
    (∀ (C : Crypto) (K : LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
      (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ),
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        SessionRAMRedsOK Pt ℓ w n qep q (D C K idA idB Dh encPt encT decT lam qep q) ∧
          SessionMapsCaps qep q
            ((D C K idA idB Dh encPt encT decT lam qep q).toMaps (Pt := Pt) (ℓ := ℓ)
              ⟨C, K, Dh, encPt, encT, decT, lam⟩ w q qep)) ∧
    ∀ (C : Crypto) (K : LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt)
      (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
      (_hK : Encaps1Total K) (_hD : ∀ k x, C.D k (C.E k x) = x) (_hℓ : ℓ < 10 ^ 6)
      (_hDh : Dh.Commutes) (_hX : X25519RealizesDh C Dh encPt encT)
      (_hdec : ∀ T, decT (encT T) = some T)
      (_hdum : ∀ T, encT T ≠ dummyKey) (_hz : ∀ x, Dh.dh x 0 = 0)
      (_hker : DhKerUniform Dh)
      (qep q : ℕ) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
      (_hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
      (δ : ℝ≥0∞)
      (_hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
      {α : Type} (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
      (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes)
      (_hA : ∀ o ∈ support oa, SM.MakesAtMostQueries (A o) q)
      (_hfit : ∀ o ∈ support oa, AllGameQueriesFit n (A o)),
      𝒟[oa >>= fun o =>
          SM.gameR
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
        sessionAdvantageBoundG C Dh encPt qep q δ oa s
            (fun o => (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q).toMaps
              ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep)
            A
          + 2 * sessionKemFailProb C K ℓ decT encT qep oa ida idb s A

end CryptoVerification.E2E.RAM
