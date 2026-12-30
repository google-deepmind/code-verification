/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.ModelIface
public import Computational.Specifications.Composition.ModelBoundsNative
public import Computational.Specifications.Assumptions.KeyInd1KeyReal
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Specifications.Session.AbstractInSec

/-!
# Multi-Session Composition Primitive Insecurities & Budgets (Layer 2)

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md` and
`Computational/Specifications/Composition/HeadlineClean.lean`.

Contains the DSL-free multi-session game codecs, `MPrim`-oracle primitive `InSec*` suprema,
`InSecKeyInd1KeyRealMPrim`, shared lazy-RO soundness `KeyIndRoSoundMPrimAt`,
`pqxdhKeyIndMPrimInSecBoundδ`, and split-aware composition time/advice budgets for
`Composition/HeadlineClean.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract SignalPqxdh.NativeCodecs
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
  CryptoVerification.E2E
  SessionPrim

/-! ## 1. Multi-session game spec, codecs, primitive oracle bundle, and per-query answer budgets -/

/-- Multi-session target game spec (`KeyInd`, `startDR`, indexed `SM`). -/
abbrev BhGA (S : Setup) (ℓ : ℕ) := bhTargetGameSpec S ℓ (BitVec 512)

/-- Descriptive alias for `BhGA`: multi-session target game spec (`KeyInd`, `startDR`, indexed `SM`). -/
abbrev MultiSessionGameSpec (S : Setup) (ℓ : ℕ) := BhGA S ℓ

/-- Combined handshake + session primitive oracle (`primSpec + sessPrimSpec ℓ Pt`). -/
abbrev MPrimGA (ℓ : ℕ) (Pt : Type) := primSpec + sessPrimSpec ℓ Pt

/-- Per-query answer-bit budget on `MPrimGA ℓ Pt = primSpec + sessPrimSpec ℓ Pt`. -/
def mprimAnsBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt] : (MPrimGA ℓ Pt).Domain → ℕ :=
  ansBudgetSum primAnsBudget (sessPrimAnsBudget ℓ)

/-- `BHDRCtlQuery S` (`startDR sid`) encoded via its `SessionId S`. -/
@[reducible] instance instBitCodecBHDRCtlQueryAbstract (S : Setup) : BitCodec (BHDRCtlQuery S) :=
  BitCodec.via bhCtlUnStart BHDRCtlQuery.startDR

/-- `startDR` query/answer sigma codec. -/
@[reducible] instance instBitCodecDrCtlSigmaAbstract (S : Setup) :
    BitCodec (Σ q : (bhDrCtlSpec S).Domain, (bhDrCtlSpec S).Range q) :=
  instBitCodecSingleOracleSigma (Q := BHDRCtlQuery S) (R := Option ℕ)

/-- Indexed model `SM` query/answer sigma codec (`⟨(i, q), r⟩` as `(i, ⟨q, r⟩)`). -/
@[reducible] instance instBitCodecModelDrSigmaAbstract (ℓ : ℕ) :
    BitCodec (Σ q : (bhModelDrSpecWithSpqr ℓ (BitVec 512)).Domain,
      (bhModelDrSpecWithSpqr ℓ (BitVec 512)).Range q) :=
  BitCodec.via
    (α := ℕ × (Σ q : (SessGA ℓ).Domain, (SessGA ℓ).Range q))
    (fun e => (e.1.1, ⟨e.1.2, e.2⟩))
    (fun p => ⟨(p.1, p.2.1), p.2.2⟩)

/-- Smallest permitted wire-bit bound `n` (`2 ^ 16`) for Lemma 3. -/
def modelWireMin : ℕ := 2 ^ 16

/-- Per-query adversary answer-bit budget on `BhGA S ℓ`:
* `.inl (.inl _)` (`KeyInd`) & `.inl (.inr _)` (`startDR`): `2 ^ 17` (`2,048` words at `w = 64` —
  `2,048×` smaller than uniform `sessionGameAnsBound`),
* `.inr ⟨_, deliver | inject⟩`: `8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)` (`25` words at
  `ℓ = 64, qep = 1, w = 64`, avoiding the `2 ^ 26`/`2 ^ 28` 0-query trap at small `T_A`),
* `.inr ⟨_, transmit | chall | corr⟩`: `18 * ℓ + 2 ^ 26 + 64 * (Nat.log 2 (qep + 1) + 1)`
  (independent of `n`, `4×` tighter than `2 ^ 28`). -/
def modelGameAnsBudget (S : Setup) (ℓ qep : ℕ) : (BhGA S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 2 ^ 17
  | .inr ⟨_, .inl (.inl (.inr _))⟩ | .inr ⟨_, .inl (.inr _)⟩ =>
      8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)
  | .inr _ => 18 * ℓ + 2 ^ 26 + 64 * (Nat.log 2 (qep + 1) + 1)

/-- Combined handshake (`P`) and session (`sP`) primitive bundle. -/
structure ModelPrimBundle (ℓ : ℕ) (Pt : Type) where
  P : Primitives
  sP : SessPrimBundle ℓ Pt

/-! ## 2. `MPrimGA`-enabled word-RAM classes & `InSec` functions for multi-session composition -/

section MPrimInSec

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  [Inhabited Pt]

/-- Evaluate `MPrimGA ℓ Pt` queries at `MP`; forward coins and challenger `W` queries unchanged. -/
def simMPrimAdv {ιW : Type} (MP : ModelPrimBundle ℓ Pt) (W : OracleSpec ιW) :
    QueryImpl (unifSpec + (MPrimGA ℓ Pt + W)) (OracleComp (unifSpec + W)) where
  toFun
  | .inl u => (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (unifSpec u))
  | .inr (.inl (.inl p)) => liftM (primImpl MP.P p)
  | .inr (.inl (.inr p)) =>
      liftM (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)
  | .inr (.inr t) => (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) (W t))

/-- Evaluate `MPrimGA ℓ Pt` queries at `MP`; forward coins unchanged. -/
def simMPrimCoin (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + MPrimGA ℓ Pt) ProbComp where
  toFun
  | .inl u => (query (spec := unifSpec) u : ProbComp (unifSpec u))
  | .inr (.inl p) => primImpl MP.P p
  | .inr (.inr p) =>
      sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p

/-- Route `unifSpec + MPrimGA ℓ Pt` into `PrimBaseSpec` (`unifSpec + primSpec`) by answering
`sessPrimSpec ℓ Pt` via `sP` (lifting its `ProbComp` coins to `PrimBaseSpec`'s `unifSpec`). -/
def routeMPrimToPrimBase (sP : SessPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + MPrimGA ℓ Pt) (OracleComp PrimBaseSpec) where
  toFun
  | .inl u => (query (spec := PrimBaseSpec) (.inl u) : OracleComp PrimBaseSpec (unifSpec u))
  | .inr (.inl p) => (query (spec := PrimBaseSpec) (.inr p) : OracleComp PrimBaseSpec (primSpec p))
  | .inr (.inr p) =>
      simulateQ (QueryImpl.mk fun u => (query (spec := PrimBaseSpec) (.inl u) : OracleComp PrimBaseSpec (unifSpec u)))
        (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam p)

/-- Route `unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)` into `PrimBaseSpec + sigAndDdhSpec`. -/
def routeMPrimToSigDdh (sP : SessPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (OracleComp (PrimBaseSpec + sigAndDdhSpec)) where
  toFun
  | .inl u => (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl u)) :
      OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec u))
  | .inr (.inl (.inl p)) => (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inr p)) :
      OracleComp (PrimBaseSpec + sigAndDdhSpec) (primSpec p))
  | .inr (.inl (.inr p)) =>
      simulateQ
        (QueryImpl.mk fun u => (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl u)) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec u)))
        (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam p)
  | .inr (.inr t) => (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inr t) :
      OracleComp (PrimBaseSpec + sigAndDdhSpec) (sigAndDdhSpec t))

/-- Cost-bounded native word-RAM `KeyInd` adversary class with `MPrimGA ℓ Pt` oracle access up to
`q_mprim` calls (`n_in = 0`, `keyIndSpec S` query cap `n_ki`, per-query answer budget
`ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)`, addresses `< 4 * 2 ^ (w - 4)`). Note that
`simMPrimAdv` answers `MPrimGA` (`primSpec.hkdfDerive96`) using real `MP.P`, independent of the
lazy RO inside `pqxdhKeyIndImpl1KeyRo`. -/
def KeyIndMPrimRAMWithin (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D q_ki q_mprim : ℕ) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) : Prop :=
  (∃ g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_ki ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_mprim ∧
    (∃ Sp, RAMComputesWithinCanonWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      g 0 (ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)) T (q_ki + q_mprim) Sp D) ∧
    oa = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())) ∧
  AllQueriesFit n_ki oa

/-- **Protocol-level 1-key real-HKDF handshake insecurity with `MPrimGA` oracle access**
(`InSecKeyInd1KeyRealMPrim` at query cap `n_ki`). Used by Clause 1 (standard model, unaffected by
the `KeyIndRoSoundMPrimAt` separate-oracle gap). -/
noncomputable def InSecKeyInd1KeyRealMPrim (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ) : ℝ≥0∞ :=
  ⨆ (B : BoundedAdv (KeyIndAdversary S) b)
    (_ : KeyIndMPrimRAMWithin ℓ Pt S MP w n_ki T D b.q_total q_mprim B.1.run),
    KeyInd1KeyRealAdvantage S MP.P B.1

/-- Handshake primitive queries allowed in the Clause 2 shared-RO experiment (`DEV-CLI16`): the 11
PQXDH handshake operations (with `.hkdfDerive96` routed to the shared lazy RO `evalHkdfOrRo useRo`).
Excludes the 8 unformatted first-message/session `PrimQuery` helpers (`rootCreateChain`,
`chainKdfSeed`, `chainKdfNext`, `spqrInitSend`, `spqrInitRecv`, `deriveMsgKeys`, `aeadEnc`,
`aeadDec`), whose arbitrary-length byte inputs (`dh`, `ad`, `mkSeed`) could otherwise query HMAC on
PQXDH `HKDF-Expand` inputs (`INFO_PQXDH ++ [0x01]`, `T1 ++ INFO_PQXDH ++ [0x02]`). -/
def isSharedRoSafePrimQuery : PrimQuery → Bool
  | .x25519 _ _ | .x25519Base _ | .isCanonical _ | .pow8 _
  | .sigPkGen _ | .sigSign _ _ _ | .sigVerify _ _ _
  | .kemKeyGen _ | .kemEncaps _ _ | .kemDecaps _ _
  | .hkdfDerive96 _ => true
  | .rootCreateChain _ _ | .chainKdfSeed _ | .chainKdfNext _
  | .spqrInitSend _ _ | .spqrInitRecv _ _ | .deriveMsgKeys _ _
  | .aeadEnc _ _ _ | .aeadDec _ _ _ => false

/-- Session primitive operations allowed in the Clause 2 shared-RO experiment (`DEV-CLI16`): curve
checks, point encode/decode, SPQR V1 / ML-KEM-768 operations, and structured symmetric session
operations. Every constructor of `SessOp` (including `AtomicSymOp`, `AtomicSpqrKemOp`,
`AtomicCurveCheckOp`, and `AtomicGroupOp`) is enumerated explicitly without wildcards so adding
any new primitive in `PrimOracle.lean` fails closed at compile time until audited.

Soundness against PQXDH `hkdfDerive96` (`INFO_PQXDH = "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"`):
* Every `HKDF-Expand`, wire-MAC (`signalMsgEncode`/`signalMsgVerifyMac`, `Authenticator.macCt`/
  `.macHdr`), `chainStep`, and fixed-32-byte `HKDF-Extract` call uses an HMAC input message
  provably disjoint from `hkdfDerive96`'s `HKDF-Expand` inputs (`Clause2SharedRoDomainSepGuard`).
* The two variable-length `HKDF-Extract` calls — `spqrChainFromVn` (`Chain.new`, extracting over
  `vn.authKey`) and `spqrNegotiateInit`/`spqrBraidSend`/`spqrBraidRecv` (`Authenticator.update`,
  extracting over `self.rootKey ++ k` or `0^32 ++ authKey`) — always extract under fixed salt/key
  `0^32` (colliding with PQXDH's `PRK = HMAC(0^32, secrets)` with probability `2^-256`, subsumed
  by `O(q^2 / 2^256)`) and never expose the raw extract output before expanding under disjoint
  labels (`chainStartInfo` / `updateLabel ++ ep`).
* Explicitly excludes raw arbitrary-input `.sym (.hmacSha256Op _)` (which would allow a 5-query
  adversary to recompute `HKDF-SHA256` directly via `MP.sP.C.F`), raw group ops `.grp _`
  (`extractPrfTag`, `rootExpandPrg`, etc.), and `.samplePt`. -/
def isSharedRoSafeSessOp : SessOp → Bool
  | .sym .sessionKeyPairGen | .sym .sessionRootCreateChain | .sym .chainStep
  | .sym .deriveMsgKeys | .sym .aes256CbcEnc | .sym .aes256CbcDec
  | .sym .signalMsgEncode | .sym .signalMsgVerifyMac
  | .sym .aes256EncBlock | .sym .aes256DecBlock => true
  | .sym (.hmacSha256Op _) => false
  | .spqr .spqrV1InitOp | .spqr .spqrNegotiateInit | .spqr .spqrBraidSend
  | .spqr .spqrBraidRecv | .spqr .spqrChainFromVn | .spqr .spqrChainAddEpoch
  | .spqr .spqrChainNextKey | .spqr .kem768FromSeed | .spqr .kem768Encaps1
  | .spqr .kem768Encaps2 | .spqr .kem768Decaps | .spqr .kem768ValidPk => true
  | .ptEnc => true
  | .ptDec => true
  | .curve .decEncCheck | .curve .checkRatchetKeyOnCurve => true
  | .grp .ptBase | .grp .ptLam | .grp .ptDh | .grp .ptIsZero | .grp .ptEq
  | .grp .ptEncBytes | .grp .extractPrfTag | .grp .rootExpandPrg => false
  | .samplePt => false

/-- Combined domain-separation predicate on `MPrimGA ℓ Pt` for the Clause 2 shared-RO oracle
(`mprimKeyIndSharedImpl`, `DEV-CLI16`). -/
def isSharedRoSafeMPrimQuery {ℓ : ℕ} {Pt : Type} : (MPrimGA ℓ Pt).Domain → Bool
  | .inl p => isSharedRoSafePrimQuery p
  | .inr q => isSharedRoSafeSessOp q.1

/-- Default answer of each `primSpec` query (used by the Clause 2 shared-RO domain-separation
guard for excluded out-of-scope queries). -/
instance instInhabitedPrimSpecRange (q : PrimQuery) : Inhabited (primSpec.Range q) := by
  cases q <;> exact inferInstance

/-- Unified domain-separated `MPrimGA ℓ Pt + keyIndSpec S` oracle sharing a single `KeyIndState S`:
* On `keyIndSpec S`: `pqxdhKeyIndImpl1KeyReal` when `useRo = false`, `pqxdhKeyIndImpl1KeyRo` when
  `useRo = true`.
* On `primSpec` queries satisfying `isSharedRoSafePrimQuery`: `primImplSharedHkdf useRo S MP.P`
  (when `useRo = false`, `hkdfDerive96` evaluates concrete `MP.P.hkdfDerive96`; when `useRo = true`,
  both `primSpec.hkdfDerive96` and `pqxdhKeyIndImpl1KeyRo` consult and update the **same** lazy
  random-oracle table `st.roCache` via `evalHkdfOrRo true`).
* On `sessPrimSpec ℓ Pt` queries satisfying `isSharedRoSafeSessOp`: concrete `sessPrimImpl`
  (every `HKDF-Expand`, wire-MAC, `chainStep`, and fixed-32-byte `Extract` call is message-disjoint
  from `hkdfDerive96`'s `HKDF-Expand` inputs, while the variable-length `Extract` calls in
  `spqrChainFromVn` and `Authenticator.update` use fixed salt/key `0^32` — key-separated from
  `PRK` except with probability `2^-256` — and never return raw extract output before expanding
  under disjoint labels).
* On excluded queries (`!isSharedRoSafeMPrimQuery`, notably raw `.sym (.hmacSha256Op _)`, `.grp _`,
  `.samplePt`, and the 8 unformatted session/AEAD `primSpec` helpers): returns constant `default`
  independent of `MP` and `useRo`, closing the `.hmacSha256Op` (and `rootCreateChain`/`aeadEnc`)
  side-channel leaks. -/
def mprimKeyIndSharedImpl (useRo : Bool) (S : Setup) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (MPrimGA ℓ Pt + keyIndSpec S) (StateT (KeyIndState S) ProbComp) where
  toFun
  | .inl (.inl p) =>
      if isSharedRoSafePrimQuery p then
        primImplSharedHkdf useRo S MP.P p
      else
        pure (default : primSpec.Range p)
  | .inl (.inr p) =>
      if isSharedRoSafeSessOp p.1 then
        liftM (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
          MP.sP.lam p)
      else
        pure (default : (sessPrimSpec ℓ Pt).Range p)
  | .inr kq =>
      if useRo then pqxdhKeyIndImpl1KeyRo S MP.P kq else pqxdhKeyIndImpl1KeyReal S MP.P kq

/-- Real-HKDF 1-key handshake experiment for a pre-simulation `MPrimGA ℓ Pt + keyIndSpec S`
adversary `oa` (`mprimKeyIndSharedImpl false`). -/
def pqxdhKeyInd1KeyRealMPrimExp (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) : ProbComp Bool :=
  pqxdhKeyInd1KeyExpForShared S MP.P (mprimKeyIndSharedImpl ℓ Pt false S MP) oa

/-- Real-HKDF 1-key handshake distinguishing advantage of pre-simulation `MPrimGA + keyIndSpec`
adversary `oa` under the domain-separated oracle `mprimKeyIndSharedImpl false` (coincides with
`KeyInd1KeyRealAdvantage S MP.P ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa⟩` whenever all
`MPrimGA` queries of `oa` satisfy `isSharedRoSafeMPrimQuery`). -/
noncomputable def KeyInd1KeyRealMPrimAdvantage (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) : ℝ≥0∞ :=
  𝒟[pqxdhKeyInd1KeyRealMPrimExp ℓ Pt S MP oa].boolBias

/-- Shared-lazy-RO 1-key handshake experiment (`KeyInd1KeyRoMPrimShared`) for a pre-simulation
`MPrimGA ℓ Pt + keyIndSpec S` adversary `oa`: both `primSpec.hkdfDerive96` and handshake KDF calls
(`.roQuery`, `initiate*`, `accept*`) share one lazy `roCache`, while excluded non-domain-separated
`MPrimGA` queries return constant `default`. -/
def pqxdhKeyInd1KeyRoMPrimSharedExp (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) : ProbComp Bool :=
  pqxdhKeyInd1KeyExpForShared S MP.P (mprimKeyIndSharedImpl ℓ Pt true S MP) oa

/-- Shared-lazy-RO 1-key handshake distinguishing advantage (`KeyInd1KeyRoMPrimSharedAdvantage`) of
pre-simulation `MPrimGA + keyIndSpec` adversary `oa`. -/
noncomputable def KeyInd1KeyRoMPrimSharedAdvantage (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) : ℝ≥0∞ :=
  𝒟[pqxdhKeyInd1KeyRoMPrimSharedExp ℓ Pt S MP oa].boolBias

/-- Route `unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)` into `unifSpec + keyIndSpec S` by forwarding
`primSpec.hkdfDerive96 ikm` to `.roQuery ikm`, evaluating all other `isSharedRoSafeMPrimQuery`
queries at `MP`, and returning constant `default` on excluded queries. Satisfies the exact
forwarding identity
`KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP oa = KeyInd1KeyRoAdvantage S MP.P ⟨simulateQ (routeMPrimHkdfToRo ℓ Pt S MP) oa⟩`. -/
def routeMPrimHkdfToRo (S : Setup) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (OracleComp (unifSpec + keyIndSpec S)) where
  toFun
  | .inl u =>
      (query (spec := unifSpec + keyIndSpec S) (.inl u) :
        OracleComp (unifSpec + keyIndSpec S) (unifSpec u))
  | .inr (.inl (.inl (.hkdfDerive96 ikm))) => do
      let resp ← (query (spec := unifSpec + keyIndSpec S) (.inr (.roQuery ikm)) :
        OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
      match resp with
      | .drKeyResp dk => return dk
      | _ => return MP.P.hkdfDerive96 ikm
  | .inr (.inl (.inl p)) =>
      if isSharedRoSafePrimQuery p then
        liftM (primImpl MP.P p)
      else
        pure (default : primSpec.Range p)
  | .inr (.inl (.inr p)) =>
      if isSharedRoSafeSessOp p.1 then
        liftM (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
          MP.sP.lam p)
      else
        pure (default : (sessPrimSpec ℓ Pt).Range p)
  | .inr (.inr kq) =>
      (query (spec := unifSpec + keyIndSpec S) (.inr kq) :
        OracleComp (unifSpec + keyIndSpec S) (keyIndSpec S kq))

/-- Lift a `KeyInd` query predicate `P : (Nat ⊕ KeyIndQuery S) → Prop` to the pre-simulation
oracle `unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)` (false on coins and `MPrimGA` queries). -/
def isMPrimKeyIndQuery {S : Setup} (P : (Nat ⊕ KeyIndQuery S) → Prop) :
    (Nat ⊕ ((MPrimGA ℓ Pt).Domain ⊕ KeyIndQuery S)) → Prop
  | .inr (.inr kq) => P (.inr kq)
  | _ => False

instance instDecidablePredIsMPrimKeyIndQuery {S : Setup} (P : (Nat ⊕ KeyIndQuery S) → Prop)
    [DecidablePred P] : DecidablePred (isMPrimKeyIndQuery ℓ Pt P) := fun q => by
  rcases q with _ | (_ | kq)
  · exact isFalse id
  · exact isFalse id
  · exact inferInstanceAs (Decidable (P (.inr kq)))

/-- Syntactic query-budget predicate on a pre-simulation `MPrimGA ℓ Pt + keyIndSpec S` adversary
`oa`: enforces all five `QueryBudget` caps (`b.q_ro`, `S.N_send_tot`, `S.N_recv_tot`, `b.q_total`,
`b.q_on`) on `keyIndSpec S` queries AND `≤ q_mprim` on `MPrimGA ℓ Pt` queries across all oracle
answers (independent of whether `primSpec.hkdfDerive96` returns concrete `P.hkdfDerive96` or the
shared lazy random oracle). -/
def KeyIndMPrimProgQueryBounded (S : Setup) (b : QueryBudget) (q_mprim : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) : Prop :=
  IsQueryBoundP oa (isMPrimKeyIndQuery ℓ Pt isKeyIndRoQuery) b.q_ro ∧
  IsQueryBoundP oa (isMPrimKeyIndQuery ℓ Pt isKeyIndSendQuery) S.N_send_tot ∧
  IsQueryBoundP oa (isMPrimKeyIndQuery ℓ Pt isKeyIndRecvQuery) S.N_recv_tot ∧
  IsQueryBoundP oa (fun q => q matches .inr (.inr _)) b.q_total ∧
  IsQueryBoundP oa (isMPrimKeyIndQuery ℓ Pt isKeyIndOnlineQuery) b.q_on ∧
  IsQueryBoundP oa (fun q => q matches .inr (.inl _)) q_mprim

/-- Every `keyIndSpec S` query along every branch of a pre-simulation
`MPrimGA ℓ Pt + keyIndSpec S` computation has encoding length `≤ n_ki`. -/
def AllMPrimKeyIndQueriesFit (S : Setup) (n_ki : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inr (.inr kq) => (BitCodec.encode kq).length ≤ n_ki ∧ ∀ u, r u
      | _ => ∀ u, r u)
    oa

/-- Pre-simulation cost-bounded native word-RAM `MPrimGA ℓ Pt + keyIndSpec S` adversary class
(`n_in = 0`, `keyIndSpec S` query cap `n_ki`, per-query answer budget
`ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)`, addresses `< 4 * 2 ^ (w - 4)`, and
syntactic `(b, q_mprim)` query bounds on `g ()`). -/
def KeyIndMPrimProgRAMWithin (S : Setup) (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ)
    (g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) : Prop :=
  KeyIndMPrimProgQueryBounded ℓ Pt S b q_mprim (g ()) ∧
  (∃ Sp, RAMComputesWithinCanonWhere (MPrimGA ℓ Pt + keyIndSpec S) w
    (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
    (fun rawLen bs =>
      match bs with
      | false :: _ => True
      | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
    g 0 (ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)) T (b.q_total + q_mprim) Sp D) ∧
  AllMPrimKeyIndQueriesFit ℓ Pt S n_ki (g ())

/-- **Explicit shared-random-oracle heuristic (`KeyIndRoSoundMPrimAt`, `DEV-PQ14` / `DEV-CLI16`
Option (b)):** for every cost-bounded native word-RAM `MPrimGA ℓ Pt + keyIndSpec S` program `g` in
`KeyIndMPrimProgRAMWithin ℓ Pt S w n_ki T D b q_mprim`, states
`KeyInd1KeyRealMPrimAdvantage ℓ Pt S MP (g ()) ≤ KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP (g ()) + ε_ro`.

On the real side (`mprimKeyIndSharedImpl false`), both handshake KDF calls and
`primSpec.hkdfDerive96` evaluate concrete `MP.P.hkdfDerive96`. On the RO side
(`mprimKeyIndSharedImpl true`), both consult and update the **same** lazy random-oracle table
`st.roCache` (`evalHkdfOrRo true`), closing the separate-channel consistency leak (querying
`.roQuery x` and `primSpec.hkdfDerive96 x` on the same `x` always returns identical `DRKey`s, so
the 1-query consistency detector has advantage `0`). Moreover, `mprimKeyIndSharedImpl` enforces
domain separation via `isSharedRoSafePrimQuery` / `isSharedRoSafeSessOp` (enumerating every
constructor explicitly so new primitives fail closed): raw arbitrary-input `.sym (.hmacSha256Op _)`,
`.grp _` (`extractPrfTag`, `rootExpandPrg`), `.samplePt`, and the 8 unformatted session/AEAD
`primSpec` helpers (`rootCreateChain`, `aeadEnc`, `aeadDec`, etc.) return constant `default` in
both worlds. Among allowed ops, every `HKDF-Expand`, wire-MAC, `chainStep`, and fixed-32-byte
`HKDF-Extract` call is provably message-disjoint from `hkdfDerive96`'s `HKDF-Expand` inputs
(`INFO_PQXDH`), while the variable-length `HKDF-Extract` calls in `spqrChainFromVn` (`Chain.new`)
and `Authenticator.update` (`spqrNegotiateInit`/`spqrBraidSend`/`spqrBraidRecv`) are protected by
key separation (`salt = 0^32 ≠ PRK` except with probability `2^-256`) and non-exposure of raw
extract output (expanded strictly under disjoint labels `chainStartInfo` / `updateLabel ++ ep`).

In the idealized black-box HMAC-SHA256 / HKDF random-oracle model (where `MP.P.hkdfDerive96` is
independent of the adversary's program/advice `g` and domain-separated from all allowed session/SPQR
HMAC calls), `ε_ro` is negligible (`O(q^2 / 2^256)` under idealized HMAC, or `0` under an idealized
HKDF RO); unconditionally `ε_ro = 1` holds. Against arbitrary non-uniform advice `D ≥ 768` for any
single fixed concrete `MP.P` (the standard auxiliary-input ROM caveat), an adversary can hardcode
`MP.P.hkdfDerive96 []` in its program text; `ε_ro` explicitly records that gap. -/
def KeyIndRoSoundMPrimAt (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ) (ε_ro : ℝ≥0∞) : Prop :=
  ∀ (g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool),
    KeyIndMPrimProgRAMWithin ℓ Pt S w n_ki T D b q_mprim g →
    KeyInd1KeyRealMPrimAdvantage ℓ Pt S MP (g ()) ≤
      KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP (g ()) + ε_ro

/-- `GapSigEufCmaAdv` with `sessPrimSpec ℓ Pt` oracle access (`≤ q_sess` calls) in word-RAM
(`n_in = ramWireMin`, `ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget`). -/
def GapSigMPrimRAMWithin (sP : SessPrimBundle ℓ Pt) (w T D q_sess : ℕ)
    (A : GapSigEufCmaAdv) : Prop :=
  ∃ g : SignalPqxdh.Bytes → OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec))
      (SignalPqxdh.Bytes × SignalPqxdh.Bytes),
    (∀ pk, IsQueryBoundP (g pk) (fun q => q matches .inr (.inl (.inr _))) q_sess) ∧
    TargetRAMWithin (MPrimGA ℓ Pt + sigAndDdhSpec) w ramWireMin
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) T
      (A.q_sig + A.q_ddh + A.q_prim + q_sess) D g ∧
    ∀ pk : SignalPqxdh.Bytes, (BitCodec.encode pk).length ≤ ramWireMin →
      A.run pk = simulateQ (routeMPrimToSigDdh ℓ Pt sP) (g pk)

/-- `GapDhWithSignAdv` with `sessPrimSpec ℓ Pt` oracle access (`≤ q_sess` calls) in word-RAM
(`n_in = ramWireMin`, `ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget`). -/
def GapDhMPrimRAMWithin (sP : SessPrimBundle ℓ Pt) (w T D q_sess : ℕ)
    (A : GapDhWithSignAdv) : Prop :=
  ∃ g : (SignalPqxdh.Bytes × SignalPqxdh.Bytes) →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) SignalPqxdh.Bytes,
    (∀ uv, IsQueryBoundP (g uv) (fun q => q matches .inr (.inl (.inr _))) q_sess) ∧
    TargetRAMWithin (MPrimGA ℓ Pt + sigAndDdhSpec) w ramWireMin
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) T
      (A.q_ddh + A.q_sig + A.q_prim + q_sess) D g ∧
    ∀ U V : SignalPqxdh.Bytes, (BitCodec.encode (U, V)).length ≤ ramWireMin →
      A.run U V = simulateQ (routeMPrimToSigDdh ℓ Pt sP) (g (U, V))

/-- Two-stage `KemShCrAdv` with `sessPrimSpec ℓ Pt` oracle access (`≤ q_sess` calls) in word-RAM
(`n_in₁ = n_in₂ = ramWireMin`, `mprimAnsBudget ℓ`). -/
def KemShCrMPrimRAMWithin (sP : SessPrimBundle ℓ Pt) (w T D q_sess : ℕ)
    (A : KemShCrAdv) : Prop :=
  ∃ (chooseW : (SignalPqxdh.Bytes × SignalPqxdh.Bytes) →
        OracleComp (unifSpec + MPrimGA ℓ Pt) (SignalPqxdh.Bytes × A.State))
    (findW : A.State → (SignalPqxdh.Bytes × SignalPqxdh.Bytes) →
        OracleComp (unifSpec + MPrimGA ℓ Pt) SignalPqxdh.Bytes),
    (∀ ps, IsQueryBoundP (chooseW ps) (fun q => q matches .inr (.inr _)) q_sess) ∧
    (∀ st sc, IsQueryBoundP (findW st sc) (fun q => q matches .inr (.inr _)) q_sess) ∧
    TargetRAMWithin2 (MPrimGA ℓ Pt) w ramWireMin ramWireMin (mprimAnsBudget ℓ) T
      (A.q_prim + q_sess) D chooseW findW ∧
    (∀ pk sk : SignalPqxdh.Bytes, (BitCodec.encode (pk, sk)).length ≤ ramWireMin →
      A.choosePk pk sk =
        (fun cs => (cs.1, cs.2)) <$> simulateQ (routeMPrimToPrimBase ℓ Pt sP) (chooseW (pk, sk))) ∧
    ∀ (st : A.State) (ss ct : SignalPqxdh.Bytes), (BitCodec.encode (ss, ct)).length ≤ ramWireMin →
      A.findCollision st ss ct = simulateQ (routeMPrimToPrimBase ℓ Pt sP) (findW st (ss, ct))

/-- `GapSigEufCma` insecurity over `GapSigMPrimRAMWithin`. -/
noncomputable def InSecGapSigMPrim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_sig q_ddh q_prim q_sess : ℕ) : ℝ≥0∞ :=
  ⨆ (A : GapSigEufCmaAdv)
    (_ : A.Bounded ∧ A.q_sig ≤ q_sig ∧ A.q_ddh ≤ q_ddh ∧ A.q_prim ≤ q_prim)
    (_ : GapSigMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A),
    GapSigEufCma MP.P MP.P.isValidDhTriple A

/-- `GapDhWithSign` insecurity over `GapDhMPrimRAMWithin`. -/
noncomputable def InSecGapDhMPrim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_ddh q_sig q_prim q_sess : ℕ) : ℝ≥0∞ :=
  ⨆ (A : GapDhWithSignAdv)
    (_ : A.Bounded ∧ A.q_ddh ≤ q_ddh ∧ A.q_sig ≤ q_sig ∧ A.q_prim ≤ q_prim)
    (_ : GapDhMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A),
    GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 A

/-- `KemShCr` insecurity over `KemShCrMPrimRAMWithin`. -/
noncomputable def InSecKemShCrMPrim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_prim q_sess : ℕ) : ℝ≥0∞ :=
  ⨆ (A : KemShCrAdv) (_ : A.Bounded ∧ A.q_prim ≤ q_prim)
    (_ : KemShCrMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A),
    KemShCr MP.P A

/-- `pqxdhKeyIndAdvantageBoundActiveδ` evaluated at the 3 `MPrim`-enabled handshake insecurities,
charging `cAdvK` extra primitive calls for `advK`'s multi-session simulation, and `2 * T` on
2-stage `InSecKemShCrMPrim` for the static `T₁ + T₂ ≤ 2 * T` per-stage split (`T₁ = T`, `T₂ = T`). -/
noncomputable def pqxdhKeyIndMPrimInSecBoundδ (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (b : QueryBudget) (δ : ℝ≥0∞) (w T D cAdvK : ℕ) : ℝ≥0∞ :=
  pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ
    (InSecGapSigMPrim ℓ Pt MP w T D (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b)
      (gdhPrimQueryBudget S b + cAdvK) cAdvK)
    (InSecKemShCrMPrim ℓ Pt MP w (2 * T) D (primQueryBudget S b + cAdvK) cAdvK)
    (InSecGapDhMPrim ℓ Pt MP w T D (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv)
      (gdhPrimQueryBudget S b + cAdvK) cAdvK)

/-- Session assumption adversary predicate with full `MPrimGA ℓ Pt` access (`chalBudget`). -/
def SessMPrimOracleAdvRAMWithin {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (chalBudget : W.Domain → ℕ) (MP : ModelPrimBundle ℓ Pt) (w T D q_chal q_mprim : ℕ)
    (B : OracleComp (unifSpec + W) Bool) : Prop :=
  ∃ g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_mprim ∧
    TargetRAMWithin (MPrimGA ℓ Pt + W) w 0
      (ansBudgetSum (mprimAnsBudget ℓ) chalBudget) T (q_chal + q_mprim) D g ∧
    B = simulateQ (simMPrimAdv ℓ Pt MP W) (g ())

/-- 64-byte PRG distinguisher predicate with full `MPrimGA ℓ Pt` access (`n_in = sessionWireMin`). -/
def SessMPrimPrgAdvRAMWithin (MP : ModelPrimBundle ℓ Pt) (w T D q_mprim : ℕ)
    (B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)) : Prop :=
  ∃ g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool,
    (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_mprim) ∧
    TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin (mprimAnsBudget ℓ) T q_mprim D g ∧
    ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      B rc = simulateQ (simMPrimCoin ℓ Pt MP) (g rc)

/-- Evaluate all 8 Session primitive insecurities over `MPrimGA ℓ Pt` at `(w, T, D, q_mprim)`. -/
noncomputable def evalSessMPrimInSecs (MP : ModelPrimBundle ℓ Pt)
    (qep q w T D q_mprim : ℕ) : SessInSecValues where
  cka := ⨆ (h_ep : ℕ) (_ : h_ep ≤ qep + 2)
    (B : CKA.Adversary (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt)
    (_ : CKA.MakesAtMostQueries B (2 + 2 * q) ∧
         SessMPrimOracleAdvRAMWithin ℓ Pt (CkaGA Pt) ckaAnsBudget MP w T D (2 + 2 * q) q_mprim B),
    CKA.advantage (dhScheme MP.sP.Dh) 1 h_ep B
  prng := ⨆ (B : PRFPRNG.Adversary (BitVec 256) Pt (BitVec 256))
    (_ : PRFPRNG.MakesAtMostQueries B (min (2 + 2 * q) (q + 3)) ∧
         SessMPrimOracleAdvRAMWithin ℓ Pt (PrngGA Pt) prngAnsBudget MP w T D
           (min (2 + 2 * q) (q + 3)) q_mprim B),
    PRFPRNG.advantage (rootPRNG MP.sP.C.F MP.sP.encPt) B
  chainPrg := ⨆ (idx : ℕ) (_ : idx < fsSlotCount (fsQA q))
    (B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256))
    (_ : SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim B),
    (lChainPRG MP.sP.C.F idx).prgAdvantage B
  saltPrf := ⨆ (B : MACScheme.PRFAdversary Salt32 DerivedMessageKeys)
    (_ : SessMPrimOracleAdvRAMWithin ℓ Pt SaltPrfGA saltPrfAnsBudget MP w T D (fsQA q) q_mprim B),
    (lSaltPRF32 MP.sP.C.F).prfAdvantage B
  multiWireOtcca := ⨆ (B : OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool)
    (_ : SessMPrimOracleAdvRAMWithin ℓ Pt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) MP
           w T D (fsQA q) q_mprim B),
    (lWire MP.sP.C protoSignalCodec ℓ).multiWireOtccaAdvantage
      (lMultiWireRedOfIds MP.sP.C protoSignalCodec ℓ MP.sP.encT B)
  rootPrg := ⨆ (B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256))
    (_ : SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim B),
    (rootKdfAsPrg MP.sP.C.F (MP.sP.encPt 0)).prgAdvantage B
  extractPrf := ⨆ (B : MACScheme.PRFAdversary Pt (BitVec 256))
    (_ : SessMPrimOracleAdvRAMWithin ℓ Pt (PtPrfGA Pt) ptPrfAnsBudget MP w T D (q + 1) q_mprim B),
    (extractPRF MP.sP.C.F MP.sP.encPt).prfAdvantage B
  expandPrg := ⨆ (B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256))
    (_ : SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim B),
    (Ratchet.expandPRG MP.sP.C.F).prgAdvantage B

end MPrimInSec

/-! ## 4. Split-aware composition time, primitive, and advice budgets -/

/-- Split-aware step-cost budget of the model composition reductions (`min(min-uniform, per-kind)`). -/
def modelStepCostMin (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  min (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)

/-- Intermediate `KeyInd` adversary time budget (`T_A + kindRed`, charging `sessionIOBound ℓ qep n`
plus `2 ^ 17 * c` for `MPrimGA` target answer I/O). -/
def modelTimeKi (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (T_A n : ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let c := modelStepCostMin S ℓ qep b qStart qs
  let nIO := sessionIOBound ℓ qep n
  T_A + 4 * ramTime c qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * c

/-- Session assumption adversary time budget (`T_A + prefixRed + Session hops`). -/
def modelTimeSess (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (T_A n : ℕ) : ℕ :=
  let qInst := Finset.sup (Finset.range qStart) qs
  sessionTimeH ℓ qep qInst (modelTimeKi S ℓ qep b qStart qs T_A n) n

/-- Single split-aware data-memory addressability step ceiling dominating Lemma 3 (`ModelSecure`),
Lemma 2 (`SessionSecure`), and Lemma 1 (`PqxdhKeyIndSecure`) at `b_ki` (`nIO_ki = n + 2 ^ 18`). -/
def modelAddrBudget (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let b_ki := keyIndReductionBudget S qStart b
  let cBoth := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let nIO := sessionIOBound ℓ qep n
  let tCompBoth := 4 * ramTime cBoth qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * cBoth
  T_A + tCompBoth + pqxdhAddrBudget S b_ki 0 (n + 2 ^ 18) + sessionTimeH ℓ qep qInst 0 n

/-- Split-aware `MPrimGA` call cap for `kindRed` (`bhE2ECostBudgetMin`). -/
def modelAdvKMPrimCap (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ

/-- Split-aware `MPrimGA` call cap for `prefixRed` + Session hops
(`2 * bhE2ECostBudgetMin + sessionPrimCap`). -/
def modelSessMPrimCap (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : ℕ :=
  let qInst := Finset.sup (Finset.range qStart) qs
  2 * modelAdvKMPrimCap S ℓ qep b qStart qs + sessionPrimCap ℓ qep qInst

/-- Default advice budget for one multi-session composition reduction (`2 ^ 28` bits = `32 MiB`,
via tight unlifted-AST compilation and linear relocation in `ModelTightAdviceClosed`). -/
def modelAdviceBudget : ℕ := 2 ^ 28

/-- Default flat-linked Clause-2 PQXDH primitive advice budget (`2 ^ 31` bits = `256 MiB`, flat
exponent `1` on `ramLinkFactor` via `FlatCliModelInst.flatLink_model_clause2_keyInd`), kept
separate from standalone `keyIndAdviceBudget = 2 ^ 27` (`16 MiB`). -/
def modelKeyIndPrimAdviceBudget : ℕ := 2 ^ 31

/-- Derived reduction budgets and Clause-1 / Clause-2 security terms shared across the multi-session
composition (`CompositionOverhead`), pre-`keygen` CLI (`CliOverhead`), and `keygen`-backed Main
CLI (`KeygenCliOverhead`) statements. -/
structure MultiSessionOverhead where
  /-- Intermediate `KeyInd` reduction step budget (`T_A + [adapter +] kindRed`). -/
  T_ki : ℕ
  /-- Clause-2 PQXDH primitive reduction step budget (`3 * pqxdhTimeH`). -/
  T_prim : ℕ
  /-- Session primitive reduction step budget (`T_A + [adapter +] prefixRed + Session hops`). -/
  T_sess : ℕ
  /-- Flat-linked Clause-1 advice budget (`ramLinkFactor * D_A + advice.{comp,cli}`). -/
  D_B : ℕ
  /-- Flat-linked Clause-2 PQXDH primitive advice budget (`ramLinkFactor * D_A + advice.keyIndPrim`). -/
  D_prim : ℕ
  /-- Flat-linked Session reduction advice budget (`ramLinkFactor * D_A + advice.session`). -/
  D_sessH : ℕ
  /-- `MPrimGA` oracle call cap for `[adapter +] kindRed`. -/
  cAdvK : ℕ
  /-- `MPrimGA` oracle call cap for `[adapter +] prefixRed + Session hops`. -/
  cSess : ℕ
  /-- Sum of `sessionAbstractBound` across all `qStart` promoted sessions. -/
  sessionBoundSum : ℝ≥0∞
  /-- Clause-1 (standard model) protocol-level real-HKDF `KeyInd` insecurity over `MPrimGA`. -/
  inSecKeyIndReal : ℝ≥0∞
  /-- Clause-2 (shared lazy RO) 3-primitive PQXDH insecurity bound over `MPrimGA`. -/
  pqxdhPrimBound : ℝ≥0∞
  /-- Clause-2 shared-lazy-RO soundness predicate `KeyIndRoSoundMPrimAt` (`DEV-CLI16`). -/
  sharedRoSound : ℝ≥0∞ → Prop

end CryptoVerification.E2E.Abstract
