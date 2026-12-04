/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Specifications.MainSecurity.SessionCodecs
public import Computational.Specifications.Session.ComposedNative
public import Computational.Specifications.Session.PrimOracle
public import Computational.Specifications.Session.SpkModelNative
public import Computational.Specifications.Session.ACD19.Ratchet.LibsignalBoundNative
public import Computational.Specifications.Session.MultiWireDefs
public import LibsignalBinary.Specifications.CryptoGames.PRNG.Defs
public import LibsignalBinary.Specifications.CryptoGames.CKA.DDHDefs

/-!
# Single-Session Double Ratchet + SPQR Primitive Insecurities & Budgets (Layer 2)

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md` and
`Computational/Specifications/Session/HeadlineClean.lean`.

Contains the DSL-free single-session game codecs, per-query answer budgets (`sessionGameAnsBudget`),
8 primitive `InSec*` suprema, closed-form `sessionAbstractBound`, `sessionKemFailProbSingle`, and
Word-RAM time/advice budgets. The retired monolithic `SessionSecureAbstract*` statements have been
relocated out of `Computational/Specifications/`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
  CryptoVerification.E2E
  SessionPrim

/-! ## 1. Lossless leaf game codecs (no `PartyState`, no `Fig8`/`Fs`/`Slot`) -/

/-- `SM.RecvResult M` as `Option (ℕ × ℕ × Option M)`. -/
@[reducible] instance instBitCodecSMRecvResultAbstract {M : Type} [BitCodec M] :
    BitCodec (SM.RecvResult M) :=
  BitCodec.via (β := SM.RecvResult M) (α := Option (ℕ × ℕ × Option M))
    (fun | .rejected => none | .accepted t i m => some (t, i, m))
    (fun | none => .rejected | some (t, i, m) => .accepted t i m)

/-- `CKA.DDH.State F G` as `G ⊕ F`. -/
@[reducible] instance instBitCodecDDHStateAbstract {F G : Type} [BitCodec F] [BitCodec G] :
    BitCodec (CKA.DDH.State F G) :=
  BitCodec.via (β := CKA.DDH.State F G) (α := G ⊕ F)
    (fun | .pub h => .inl h | .exp x => .inr x)
    (fun | .inl h => .pub h | .inr x => .exp x)

/-- `SignalHeader` as the tuple of its six fields in declaration order. -/
@[reducible] instance instBitCodecSignalHeaderAbstract : BitCodec SignalHeader :=
  BitCodec.via (β := SignalHeader)
    (α := BitVec 8 × PublicKey × BitVec 32 × BitVec 32 × List (BitVec 8) ×
      Option (List (BitVec 8)))
    (fun h => (h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, h.pqRatchet,
      h.addresses))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)

/-- `LibsignalMsgPublicPart` as `(pn, pqmsg, salt, addrs)` (definitionally equal to
`Session.NativeCodecs.instBitCodecLibsignalMsgPublicPart`). -/
@[reducible] instance instBitCodecLibsignalMsgPublicPartAbstract :
    BitCodec LibsignalMsgPublicPart :=
  BitCodec.via (β := LibsignalMsgPublicPart)
    (α := BitVec 32 × List (BitVec 8) × Salt32 × Option (List (BitVec 8)))
    (fun p => (p.pn, p.pqmsg, p.salt, p.addrs))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)

/-! ## 2. Session game & leaf assumption oracle specs, per-query answer budgets, and time budgets -/

/-- Session game spec (`SM.spec` over `GhostState Bytes`, send coins `BitVec 512`). -/
abbrev SessGA (ℓ : ℕ) := SM.spec (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes

/-- Session-game adversary. -/
abbrev SessAdvA (ℓ : ℕ) := SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes

/-- CKA game spec against `dhScheme Dh`. -/
abbrev CkaGA (Pt : Type) := CKA.spec (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt

/-- PRF-PRNG game spec against `rootPRNG`. -/
abbrev PrngGA (Pt : Type) := PRFPRNG.spec (BitVec 256) Pt (BitVec 256)

/-- Salt-PRF oracle (`lSaltPRF32`). -/
abbrev SaltPrfGA := MACScheme.prfSpec Salt32 DerivedMessageKeys

/-- Wire OT-CCA oracles (`lWire`). -/
abbrev WireGA (ℓ : ℕ) :=
  WireAEAD.wireSpec SerializedIdentityKeys SignalHeader (Plain ℓ) (List (BitVec 8)) (BitVec 64)

/-- Multi-slot identity-tagged wire OT-CCA oracles (`MultiSlotIdsSpec Pt ℓ`). -/
abbrev MultiSlotWireGA (Pt : Type) (ℓ : ℕ) := MultiSlotIdsSpec Pt ℓ

/-- Point-PRF oracle (`extractPRF`). -/
abbrev PtPrfGA (Pt : Type) := MACScheme.prfSpec Pt (BitVec 256)

/-- Smallest permitted wire-bit bound `n` (`2 ^ 16`) for the session statement. -/
def sessionWireMin : ℕ := 2 ^ 16

/-- Conservative reduction workspace/I/O slack (in bits) beyond the query bound `n` used to size
`sessionIOBound` and internal transducer buffers across Session, Model, and CLI; individual
adversary oracle queries are charged only their tight per-query answer budgets
(`sessGameAnsBudget`, `modelGameAnsBudget`, `cliGameAnsBudget`). -/
def sessionAnsSlack (ℓ qep : ℕ) : ℕ :=
  18 * ℓ + 2 ^ 28 + 64 * (Nat.log 2 (qep + 1) + 1)

/-- Conservative uniform game-side I/O envelope (`n + sessionAnsSlack ℓ qep`) used to size
`sessionIOBound` and internal reduction workspaces. -/
def sessionGameAnsBound (ℓ qep n : ℕ) : ℕ :=
  n + sessionAnsSlack ℓ qep

/-- Combined game + SPQR chain I/O bit allowance (`sessionGameAnsBound ℓ qep n + 2 ^ 23`). -/
def sessionIOBound (ℓ qep n : ℕ) : ℕ :=
  sessionGameAnsBound ℓ qep n + 2 ^ 23

/-- Tight honest `.corr` snapshot bit-length bound for `GhostState Bytes` with SPQR V1 state
(`≤ 64,000` bytes) and actual `maxMessageKeys = 2000` per receiver chain (`5 × 2000 × 322 =
3,222,746` bits + `576,001` bits SPQR + headers/epochs `< 2 ^ 22` bits, plus epoch log slack). -/
def sessionGhostV1CorrBound (qep : ℕ) : ℕ :=
  2 ^ 22 + 64 * (Nat.log 2 (qep + 1) + 1)

/-- Tight honest `.corr` snapshot bit-length bound covering both full SPQR `ChainPB` `GhostState`
(`pqRatchetState ≤ 352,000` bytes → `6,395,882 < 2 ^ 23` bits) and CLI `BinState` protobuf records
(`≤ 768,000` bytes → `6,915,610 < 2 ^ 23` bits) at the actual `maxMessageKeys = 2000`. -/
def sessionCorrAnsBound (qep : ℕ) : ℕ :=
  2 ^ 23 + 64 * (Nat.log 2 (qep + 1) + 1)

/-- Per-query adversary answer-bit budget on `SessGA ℓ`:
* `deliver` / `inject`: `8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)` (`25` words at `ℓ = 64,
  qep = 1, w = 64`, avoiding the `2 ^ 28` 0-query trap at small `T_A`),
* `transmit` / `chall`: `128 * ℓ + 2 ^ 27` (independent of `n`, strictly below `sessionAnsSlack`
  for all `ℓ < 10 ^ 6`),
* `corr`: `128 * ℓ + 2 ^ 27 + 64 * (Nat.log 2 (qep + 1) + 1)` (dominated by `sessionGameAnsBound`
  for all `ℓ < 10 ^ 6`, while honest `maxMessageKeys = 2000` `.corr` snapshots fit in `< 2 ^ 22` /
  `< 2 ^ 23` bits via `sessionGhostV1CorrBound` / `sessionCorrAnsBound`). -/
def sessGameAnsBudget (ℓ qep : ℕ) : (SessGA ℓ).Domain → ℕ
  | .inl (.inl (.inl _)) => 128 * ℓ + 2 ^ 27
  | .inl (.inl (.inr _)) | .inl (.inr _) => 8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)
  | .inr _ => 128 * ℓ + 2 ^ 27 + 64 * (Nat.log 2 (qep + 1) + 1)

/-- Per-query answer-bit budget on `sessPrimSpec ℓ Pt`:
* `.sym (.aes256CbcEnc | .aes256CbcDec | .signalMsgEncode)`: `|encode q| + 9 * ℓ + 2 ^ 18`
* `.spqr (.spqrNegotiateInit | .spqrBraidSend | .spqrBraidRecv)`: `2 ^ 20`
* `.spqr (.spqrChainFromVn | .spqrChainAddEpoch)`: `2 ^ 23`
* All other `SessOp`s: `2 ^ 17`. -/
def sessPrimAnsBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (q : SessPrimQuery ℓ Pt) : ℕ :=
  match q.1 with
  | .sym .aes256CbcEnc | .sym .aes256CbcDec | .sym .signalMsgEncode =>
      (BitCodec.encode q).length + 9 * ℓ + 2 ^ 18
  | .spqr .spqrNegotiateInit | .spqr .spqrBraidSend | .spqr .spqrBraidRecv => 2 ^ 20
  | .spqr .spqrChainFromVn | .spqr .spqrChainAddEpoch => 2 ^ 23
  | _ => 2 ^ 17

/-- Per-query answer-bit budget on `WireGA ℓ` (`|encode q| + 9 * ℓ + 2 ^ 18`). -/
def wireAnsBudget (ℓ : ℕ) (q : (WireGA ℓ).Domain) : ℕ :=
  (BitCodec.encode q).length + 9 * ℓ + 2 ^ 18

/-- Per-query answer-bit budget on `MultiSlotWireGA Pt ℓ`:
* `.inl` (encrypt): `|encode q| + 9 * ℓ + 2 ^ 18`
* `.inr` (decrypt): `8 * ℓ + 1`. -/
def multiSlotWireAnsBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (MultiSlotWireGA Pt ℓ).Domain → ℕ
  | q@(.inl _) => (BitCodec.encode q).length + 9 * ℓ + 2 ^ 18
  | .inr _ => 8 * ℓ + 1

/-- Per-query answer-bit budget (`2 ^ 17`) on `CkaGA Pt`. -/
def ckaAnsBudget {Pt : Type} : (CkaGA Pt).Domain → ℕ := fun _ => 2 ^ 17

/-- Per-query answer-bit budget (`2 ^ 17`) on `PrngGA Pt`. -/
def prngAnsBudget {Pt : Type} : (PrngGA Pt).Domain → ℕ := fun _ => 2 ^ 17

/-- Per-query answer-bit budget (`2 ^ 17`) on `SaltPrfGA`. -/
def saltPrfAnsBudget : SaltPrfGA.Domain → ℕ := fun _ => 2 ^ 17

/-- Per-query answer-bit budget (`2 ^ 17`) on `PtPrfGA Pt`. -/
def ptPrfAnsBudget {Pt : Type} : (PtPrfGA Pt).Domain → ℕ := fun _ => 2 ^ 17

/-- FS-AEAD query cap `min (2 * q) (q + 2)`. -/
def fsQA (q : ℕ) : ℕ := min (2 * q) (q + 2)

/-- Literal ratchet step-cost budget at `(q, qep)`. -/
def ratchetCostBudgetA (q qep : ℕ) : ℕ :=
  2 ^ 12 * (q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 qep + 1))

/-- Literal ratchet-to-FS-AEAD adapter step-cost budget at `(qR, qep)`. -/
def ratchetFsAdapterBudgetA (qR qep : ℕ) : ℕ :=
  2 ^ 24 * (qR + 1) + 2 ^ 10 * (qR + 1) ^ 2 + 2 ^ 12 * (qR + 1) * (Nat.log 2 qep + 1)

/-- Literal FS-AEAD step-cost budget at `(q, qep)`. -/
def fsRatchetCostBudgetA (q qep : ℕ) : ℕ :=
  min (ratchetCostBudgetA q qep)
    (2 ^ 14 * (q + 1) ^ 2 + 2 ^ 15 * (q + 1) * (maxForwardJumps + (Nat.log 2 qep + 1)))

/-- Literal `spkLeakRedU` step-cost budget at `q`. -/
def spkLeakRedUBudgetA (q : ℕ) : ℕ := 16 * (q + 2)

/-- Literal signed-pre-key hop step-cost budget at `(q, qep, ℓ)`. -/
def spkHopBudgetA (q qep ℓ : ℕ) : ℕ :=
  min
    (2 ^ 10 * (q + 1) ^ 2 + 2 ^ 9 * maxForwardJumps * (q + 1) +
      2 ^ 8 * (q + 1) * (Nat.log 2 qep + 1))
    ((q + 1) * (64 * (ℓ + 512) + 64 * (Nat.log 2 (q + 1) + 1) +
      64 * (Nat.log 2 qep + 1) + 2 ^ 9 * maxForwardJumps))

/-- Sum of per-layer Session abstract cost budgets at `(ℓ, qep, q)`. -/
def sessionCostSum (ℓ qep q : ℕ) : ℕ :=
  ratchetCostBudgetA (q + 2) (qep + 1) + ratchetFsAdapterBudgetA (q + 2) (qep + 1) +
    fsRatchetCostBudgetA (q + 2) (qep + 1) + spkHopBudgetA q qep ℓ + spkLeakRedUBudgetA q

/-- Single-hop word-RAM time ceiling across all Session reductions at `(ℓ, qep, q, n)`. -/
def sessionStepTimeMax (ℓ qep q n : ℕ) : ℕ :=
  ramTime (sessionCostSum ℓ qep q) (q + 2) (sessionIOBound ℓ qep n)

/-- Primitive-oracle call cap across up to 8 composed Session reduction hops. -/
def sessionPrimCap (ℓ qep q : ℕ) : ℕ :=
  8 * sessionCostSum ℓ qep q

/-- **Session reduction word-RAM time budget (`sessionTimeH`):** bounds up to 8 composed hops plus
per-call `sessPrimAnsBudget` I/O (`2 ^ 17 * sessionPrimCap`) at `nIO = sessionIOBound ℓ qep n`. -/
def sessionTimeH (ℓ qep q T_A n : ℕ) : ℕ :=
  let nIO := sessionIOBound ℓ qep n
  T_A + 8 * sessionStepTimeMax ℓ qep q n + 8 * linkOverhead (q + 2) nIO +
    2 ^ 17 * sessionPrimCap ℓ qep q

/-- **Session linked description budget (`sessionDescH`):** `ramLinkFactor * D_A + D_sess`
(pre-composed Session transducer chain stubs `A`'s static `.query` sites once). -/
def sessionDescH (D_sess D_A : ℕ) : ℕ :=
  ramLinkFactor * D_A + D_sess

/-- Default Session advice budget (`2 ^ 33` bits = `1 GiB`, dominating site-aware tight bank
relocation across all `34` Session reductions and `≤ 8` stages via `TightAdviceAll`). -/
def sessionAdviceBudget : ℕ := 2 ^ 33

/-! ## 3. Session primitive oracle simulation & the 8 Session `InSec*` functions -/

/-- Bundle of concrete primitives for the Session scheme. -/
structure SessPrimBundle (ℓ : ℕ) (Pt : Type) where
  C : Crypto
  K : MlKem
  Dh : DHFun (BitVec 256) Pt
  encPt : Pt → Bytes
  encT : Pt → PublicKey
  decT : PublicKey → Option Pt
  lam : Pt

section SessionInSec

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  [Inhabited Pt]

/-- Answer `sessPrimSpec ℓ Pt` queries at `sP`; forward coins and `W` queries unchanged. -/
def simSessAdv {ιW : Type} (sP : SessPrimBundle ℓ Pt) (W : OracleSpec ιW) :
    QueryImpl (unifSpec + (sessPrimSpec ℓ Pt + W)) (OracleComp (unifSpec + W))
  | .inl u => (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (unifSpec u))
  | .inr (.inl p) => liftM (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam p)
  | .inr (.inr t) => (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) (W t))

/-- Answer `sessPrimSpec ℓ Pt` queries at `sP`; forward coins unchanged. -/
def simSessCoin (sP : SessPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + sessPrimSpec ℓ Pt) ProbComp
  | .inl u => (query (spec := unifSpec) u : ProbComp (unifSpec u))
  | .inr p => sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam p

/-- Native word-RAM predicate for a Session assumption adversary over challenger `W` (`chalBudget`)
and primitive oracle `sessPrimSpec ℓ Pt` (`sessPrimAnsBudget ℓ`), with challenger cap `q_chal` and
primitive cap `q_prim`. -/
def SessOracleAdvRAMWithin {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (chalBudget : W.Domain → ℕ) (sP : SessPrimBundle ℓ Pt) (w T D q_chal q_prim : ℕ)
    (B : OracleComp (unifSpec + W) Bool) : Prop :=
  ∃ g : Unit → OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim ∧
    TargetRAMWithin (sessPrimSpec ℓ Pt + W) w 0
      (ansBudgetSum (sessPrimAnsBudget ℓ) chalBudget) T (q_chal + q_prim) D g ∧
    B = simulateQ (simSessAdv ℓ Pt sP W) (g ())

/-- Native word-RAM predicate for a 64-byte PRG distinguisher making `≤ q_prim` primitive queries. -/
def SessPrgAdvRAMWithin (sP : SessPrimBundle ℓ Pt) (w T D q_prim : ℕ)
    (B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)) : Prop :=
  ∃ g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + sessPrimSpec ℓ Pt) Bool,
    (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
    TargetRAMWithin (sessPrimSpec ℓ Pt) w sessionWireMin (sessPrimAnsBudget ℓ) T q_prim D g ∧
    ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      B rc = simulateQ (simSessCoin ℓ Pt sP) (g rc)

/-- CKA insecurity (`dhScheme Dh`) uniformly across heal epochs `h_ep ≤ qep + 2`. -/
noncomputable def InSecCka (sP : SessPrimBundle ℓ Pt) (qep w T D q_cka q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (h_ep : ℕ) (_ : h_ep ≤ qep + 2)
    (B : CKA.Adversary (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt)
    (_ : CKA.MakesAtMostQueries B q_cka ∧
         SessOracleAdvRAMWithin ℓ Pt (CkaGA Pt) ckaAnsBudget sP w T D q_cka q_prim B),
    CKA.advantage (dhScheme sP.Dh) 1 h_ep B

/-- PRF-PRNG insecurity (`rootPRNG C.F encPt`). -/
noncomputable def InSecPrng (sP : SessPrimBundle ℓ Pt) (w T D q_prng q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (B : PRFPRNG.Adversary (BitVec 256) Pt (BitVec 256))
    (_ : PRFPRNG.MakesAtMostQueries B q_prng ∧
         SessOracleAdvRAMWithin ℓ Pt (PrngGA Pt) prngAnsBudget sP w T D q_prng q_prim B),
    PRFPRNG.advantage (rootPRNG sP.C.F sP.encPt) B

/-- Chain-KDF PRG insecurity (`lChainPRG C.F idx`) uniformly across `idx < nSlots`. -/
noncomputable def InSecChainPrg (sP : SessPrimBundle ℓ Pt) (nSlots w T D q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (idx : ℕ) (_ : idx < nSlots)
    (B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256))
    (_ : SessPrgAdvRAMWithin ℓ Pt sP w T D q_prim B),
    (lChainPRG sP.C.F idx).prgAdvantage B

/-- Salt-PRF insecurity (`lSaltPRF32 C.F`). -/
noncomputable def InSecSaltPrf (sP : SessPrimBundle ℓ Pt) (w T D q_prf q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (B : MACScheme.PRFAdversary Salt32 DerivedMessageKeys)
    (_ : SessOracleAdvRAMWithin ℓ Pt SaltPrfGA saltPrfAnsBudget sP w T D q_prf q_prim B),
    (lSaltPRF32 sP.C.F).prfAdvantage B

/-- Multi-instance wire one-time CCA AEAD insecurity (`lWire C protoSignalCodec ℓ`) over
identity-tagged multi-slot adversaries lifted via `lMultiWireRedOfIds`. -/
noncomputable def InSecMultiWireOtcca (sP : SessPrimBundle ℓ Pt)
    (w T D q_otcca q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (B : OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool)
    (_ : SessOracleAdvRAMWithin ℓ Pt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ)
      sP w T D q_otcca q_prim B),
    (lWire sP.C protoSignalCodec ℓ).multiWireOtccaAdvantage
      (lMultiWireRedOfIds sP.C protoSignalCodec ℓ sP.encT B)

/-- Root-KDF PRG insecurity (`rootKdfAsPrg C.F (encPt 0)`). -/
noncomputable def InSecRootPrg (sP : SessPrimBundle ℓ Pt) (w T D q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256))
    (_ : SessPrgAdvRAMWithin ℓ Pt sP w T D q_prim B),
    (rootKdfAsPrg sP.C.F (sP.encPt 0)).prgAdvantage B

/-- HKDF-Extract PRF insecurity (`extractPRF C.F encPt`). -/
noncomputable def InSecExtractPrf (sP : SessPrimBundle ℓ Pt) (w T D q_prf q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (B : MACScheme.PRFAdversary Pt (BitVec 256))
    (_ : SessOracleAdvRAMWithin ℓ Pt (PtPrfGA Pt) ptPrfAnsBudget sP w T D q_prf q_prim B),
    (extractPRF sP.C.F sP.encPt).prfAdvantage B

/-- HKDF-Expand PRG insecurity (`Ratchet.expandPRG C.F`). -/
noncomputable def InSecExpandPrg (sP : SessPrimBundle ℓ Pt) (w T D q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256))
    (_ : SessPrgAdvRAMWithin ℓ Pt sP w T D q_prim B),
    (Ratchet.expandPRG sP.C.F).prgAdvantage B

end SessionInSec

/-- Bundle of the 8 scalar primitive insecurities entering the Session advantage bound. -/
structure SessInSecValues where
  cka : ℝ≥0∞
  prng : ℝ≥0∞
  chainPrg : ℝ≥0∞
  saltPrf : ℝ≥0∞
  multiWireOtcca : ℝ≥0∞
  rootPrg : ℝ≥0∞
  extractPrf : ℝ≥0∞
  expandPrg : ℝ≥0∞

/-- Evaluate all 8 Session primitive insecurities at `(w, T, D, q_prim)` for `(qep, q)`. -/
noncomputable def evalSessInSecs (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (sP : SessPrimBundle ℓ Pt) (qep q w T D q_prim : ℕ) : SessInSecValues where
  cka := InSecCka ℓ Pt sP qep w T D (2 + 2 * q) q_prim
  prng := InSecPrng ℓ Pt sP w T D (min (2 + 2 * q) (q + 3)) q_prim
  chainPrg := InSecChainPrg ℓ Pt sP (fsSlotCount (fsQA q)) w T D q_prim
  saltPrf := InSecSaltPrf ℓ Pt sP w T D (fsQA q) q_prim
  multiWireOtcca := InSecMultiWireOtcca ℓ Pt sP w T D (fsQA q) q_prim
  rootPrg := InSecRootPrg ℓ Pt sP w T D q_prim
  extractPrf := InSecExtractPrf ℓ Pt sP w T D (q + 1) q_prim
  expandPrg := InSecExpandPrg ℓ Pt sP w T D q_prim

/-! ## 4. Closed-form scalar `sessionAbstractBound` & single-instance `sessionKemFailProbSingle` -/

/-- Scalar FS-AEAD per-session authentication slot bound at `qR = min (2 * q) (q + 2)`:
sums `chainPrg + 2 * saltPrf` over `fsSlotCount qR` slots plus `2 * multiWireOtcca` across
the two lookahead modes (`la ∈ {false, true}`). -/
noncomputable def fsAuthSlotScalarBound (qR : ℕ) (E : SessInSecValues) : ℝ≥0∞ :=
  (∑ _k ∈ Finset.range (fsSlotCount qR), (E.chainPrg + 2 * E.saltPrf)) + 2 * E.multiWireOtcca

/-- Scalar FS-AEAD privacy bound (`2 * fsAuthSlotScalarBound` + `4 * qd * macForgeryProb`). -/
noncomputable def fsPrivScalarBound (C : Crypto) (qR qd : ℕ) (E : SessInSecValues) : ℝ≥0∞ :=
  2 * fsAuthSlotScalarBound qR E + 4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

/-- Scalar `hiddenSalt` (`DeliverForge`) bound over `(qep, q)`. -/
noncomputable def hiddenSaltScalarBound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞)
    (E : SessInSecValues) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  (∑ _t ∈ Finset.Ico 2 ((qep + 1) + 2),
      (E.cka + E.prng + (∑ _j ∈ Finset.range q, fsAuthSlotScalarBound qR E) +
        2 * macForgeryTerm C q)) +
    (∑ _t ∈ Finset.Ico 3 ((qep + 1) + 2),
      (E.cka + E.prng + (∑ _j ∈ Finset.range q, fsAuthSlotScalarBound qR E) +
        2 * macForgeryTerm C q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ _par ∈ ({false, true} : Finset Bool),
      (E.cka +
        (∑ _t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (E.prng + (∑ _j ∈ Finset.range q, 2 * fsAuthSlotScalarBound qR E))) +
        4 * macForgeryTerm C q)) +
    spuriousStepTerm C.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

/-- Scalar Fig. 8 authentication bound over `(qep, q)`. -/
noncomputable def fig8AuthScalarBound (C : Crypto) (qep q : ℕ) (E : SessInSecValues) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    (E.cka +
      (∑ _t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (2 * E.prng + ∑ _j ∈ Finset.range (q + 1), fsAuthSlotScalarBound qR E)) +
      8 * macForgeryTerm C q)

/-- Scalar Fig. 8 privacy bound over `(qep, q)`. -/
noncomputable def fig8PrivScalarBound (C : Crypto) (qep q : ℕ) (E : SessInSecValues) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    ((∑ _tL ∈ admissibleLastLeakGuesses (2 + 1) i, (2 * E.cka + 2 * E.cka + 2 * E.prng)) +
      fsPrivScalarBound C qR q E +
      2 * fsPrivScalarBound C qR q E)

/-- **Closed-form scalar Session advantage bound (`sessionAbstractBound`):** exact algebraic
counterpart of `sessionAdvantageBound` evaluated at the 8 scalar primitive insecurities `E`. -/
noncomputable def sessionAbstractBound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (E : SessInSecValues) : ℝ≥0∞ :=
  (2 * fig8AuthScalarBound C qep q E +
      fig8PrivScalarBound C qep q E +
      2 * refineConst C Dh encPt q qep δ +
      2 * (E.rootPrg + q * eps0IdealUnit C.F) +
      2 * hiddenSaltScalarBound C Dh encPt qep q δ E +
      2 * E.rootPrg) +
    2 * E.extractPrf +
    2 * E.extractPrf +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ _j ∈ Finset.range spkSwapHybridCount, (E.expandPrg + E.extractPrf)) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

/-- Single-session `KemFailBad` event probability (`sessionKemFailProb` at trivial context `()`). -/
noncomputable def sessionKemFailProbSingle {Pt : Type} (C : Crypto) (K : MlKem) (ℓ : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep : ℕ)
    (idA idB : IdentityKey) (s : BitVec 256) (A : SessAdvA ℓ) : ℝ≥0∞ :=
  sessionKemFailProb C K ℓ decT encT qep (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s)
    (fun _ => A)

/-! ## 5. The Abstract Lemma 2 Statement -/

/-- Algebraic, symmetric-roundtrip, and KEM encapsulation-totality premises of `SessionSecure`. -/
structure SessionGroupAndKemOK {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (δ_dh : ℝ≥0∞) : Prop where
  encaps1_total : Encaps1Total K
  sym_roundtrip : ∀ k x, C.D k (C.E k x) = x
  plain_bound : ℓ < 10 ^ 6
  dh_commutes : Dh.Commutes
  x25519_realizes : X25519RealizesDh C Dh encPt encT
  dec_enc : ∀ T, decT (encT T) = some T
  enc_ne_dummy : ∀ T, encT T ≠ dummyKey
  dh_zero : ∀ x, Dh.dh x 0 = 0
  dh_ker_uniform : DhKerUniform Dh
  dh_base_coll : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ_dh

end CryptoVerification.E2E.Abstract
