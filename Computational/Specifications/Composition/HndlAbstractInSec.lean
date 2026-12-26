/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.HndlAssumptions
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.Pqxdh.Security.HndlInSec
public import Computational.Specifications.Session.MultiWireDefs

/-!
# Post-Quantum HNDL `MPrim` Primitive Insecurities and Zero-DDH Session Scalar Bounds

**Trusted in part.** Pure, DSL-free specification module (zero imports from `Proofs/` or
`ReductionDsl/`) defining the standard-model post-quantum HNDL counterparts of
`Composition/AbstractInSec.lean` and `Session/AbstractInSec.lean` unfolded by the promoted HNDL
binary headline (`CliSecurePostQuantumHndl`). The 14 definitions `routeMPrimToChal`,
`routeMPrimToKemCca`, `routeMPrimToHkdfPrf`, `KemIndCcaMPrimRAMWithin`, `HkdfPrfMPrimRAMWithin`,
`InSecKemIndCcaMPrim`, `InSecHkdfPrfMPrim`, `SessHndlMultiWireInSecValues`,
`evalSessHndlMPrimInSecs`, `fsSlotScalarBoundHndlMW`, `fsPrivScalarBoundHndlMW`,
`fig8PrivHndlScalarBoundMW`, `fig8AuthHndlScalarBoundMW`, and `sessionHndlScalarBoundMW` are in the
trusted closure of `libsignal_cli_pq_secure_post_quantum_hndl`; `pqxdhHndlKeyIndMPrimBoundδ` and
all theorems are checked by Lean:
* `routeMPrimToChal`, `routeMPrimToKemCca`, `routeMPrimToHkdfPrf`: route `MPrimGA ℓ Pt` oracle
  calls into `PrimBaseSpec` by evaluating `sessPrimSpec ℓ Pt` at `sP`;
* `KemIndCcaMPrimRAMWithin`, `HkdfPrfMPrimRAMWithin`, `InSecKemIndCcaMPrim`,
  `InSecHkdfPrfMPrim`, and `pqxdhHndlKeyIndMPrimBoundδ` (Kyber-1024 IND-CCA2 + standard-model
  HKDF-SHA256 PRF + collisions + Kyber decapsulation failure; **zero** Gap-DH / X25519 / XEdDSA /
  ROM / `KemShCr` terms);
* `SessHndlMultiWireInSecValues`, `evalSessHndlMPrimInSecs`, and the zero-DDH Forward-Secrecy
  session scalar bound `sessionHndlScalarBoundMW` (7 symmetric/KDF/multi-wire-AEAD primitives;
  **zero** CKA / DDH / hidden-salt terms).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace CryptoVerification.E2E.Abstract

open _root_.MainSecurity (BitCodec TargetRAMWithin ansBudgetSum)
open _root_.SignalPqxdh (PrimBaseSpec QueryBudget Setup primQueryBudget primSpec)
open _root_.SignalPqxdh.Security.Abstract (pqxdhHndlKeyIndAdvantageBoundActiveδ ramWireMin)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv KemIndCca KemIndCcaAdv
  hkdfPrfAnsBudget hkdfPrfSpec hndlHkdfPrfQueryBudget hndlKemDecQueryBudget
  instBitCodecHkdfPrfQuery instBitCodecHkdfPrfSigma instBitCodecKemCcaQuery
  instBitCodecKemCcaSigma kemCcaAnsBudget kemCcaSpec)
open _root_.SessionPrim (sessPrimImpl sessPrimSpec)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto)
open _root_.CryptoGames.Ratchet.LibsignalInst (macForgeryProb)
open _root_.CryptoGames.SM.Construction (healEpoch)
open _root_.CryptoVerification.LibsignalSession (fsSlotCount macForgeryTerm)
open _root_.CryptoVerification.E2E (epoch0ChainForgeryTerm eps0IdealUnit hop2CreateCollTerm
  refineConst spkSwapCreationPointHitTerm spkSwapHiddenScalarGuessTerm spkSwapHybridCount
  spkSwapSpuriousStepTerm)

/-! ## 1. Standard-model HNDL `MPrim` routing and handshake primitive insecurities -/

section MPrimHndlInSec

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  [Inhabited Pt]

/-- Route `unifSpec + (MPrimGA ℓ Pt + C)` into `PrimBaseSpec + C` by evaluating
`sessPrimSpec ℓ Pt` via `sP` and forwarding coins, `primSpec`, and `C` unchanged. -/
def routeMPrimToChal {ιC : Type} (C : OracleSpec ιC) (sP : SessPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + (MPrimGA ℓ Pt + C)) (OracleComp (PrimBaseSpec + C)) where
  toFun
  | .inl u => (query (spec := PrimBaseSpec + C) (.inl (.inl u)) :
      OracleComp (PrimBaseSpec + C) (unifSpec u))
  | .inr (.inl (.inl p)) => (query (spec := PrimBaseSpec + C) (.inl (.inr p)) :
      OracleComp (PrimBaseSpec + C) (primSpec p))
  | .inr (.inl (.inr p)) =>
      simulateQ
        (QueryImpl.mk fun u => (query (spec := PrimBaseSpec + C) (.inl (.inl u)) :
          OracleComp (PrimBaseSpec + C) (unifSpec u)))
        (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam p)
  | .inr (.inr c) => (query (spec := PrimBaseSpec + C) (.inr c) :
      OracleComp (PrimBaseSpec + C) (C c))

/-- Route `unifSpec + (MPrimGA ℓ Pt + kemCcaSpec)` into `PrimBaseSpec + kemCcaSpec`. -/
abbrev routeMPrimToKemCca (sP : SessPrimBundle ℓ Pt) :=
  routeMPrimToChal ℓ Pt kemCcaSpec sP

/-- Route `unifSpec + (MPrimGA ℓ Pt + hkdfPrfSpec)` into `PrimBaseSpec + hkdfPrfSpec`. -/
abbrev routeMPrimToHkdfPrf (sP : SessPrimBundle ℓ Pt) :=
  routeMPrimToChal ℓ Pt hkdfPrfSpec sP

/-- `KemIndCcaAdv` with `sessPrimSpec ℓ Pt` oracle access (`≤ q_sess` calls) in native word-RAM
(`n_in = ramWireMin`, `ansBudgetSum (mprimAnsBudget ℓ) kemCcaAnsBudget`). -/
def KemIndCcaMPrimRAMWithin (sP : SessPrimBundle ℓ Pt) (w T D q_sess : ℕ)
    (A : KemIndCcaAdv) : Prop :=
  ∃ g : (SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.Bytes) →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + kemCcaSpec)) Bool,
    (∀ x, IsQueryBoundP (g x) (fun q => q matches .inr (.inl (.inr _))) q_sess) ∧
    TargetRAMWithin (MPrimGA ℓ Pt + kemCcaSpec) w ramWireMin
      (ansBudgetSum (mprimAnsBudget ℓ) kemCcaAnsBudget) T
      (A.q_dec + A.q_prim + q_sess) D g ∧
    ∀ pk ct ss : SignalPqxdh.Bytes, (BitCodec.encode (pk, ct, ss)).length ≤ ramWireMin →
      A.run pk ct ss = simulateQ (routeMPrimToKemCca ℓ Pt sP) (g (pk, ct, ss))

/-- `HkdfPrfAdv` with `sessPrimSpec ℓ Pt` oracle access (`≤ q_sess` calls) in native word-RAM
(`n_in = 0`, `ansBudgetSum (mprimAnsBudget ℓ) hkdfPrfAnsBudget`). -/
def HkdfPrfMPrimRAMWithin (sP : SessPrimBundle ℓ Pt) (w T D q_sess : ℕ)
    (A : HkdfPrfAdv) : Prop :=
  ∃ g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + hkdfPrfSpec)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl (.inr _))) q_sess ∧
    TargetRAMWithin (MPrimGA ℓ Pt + hkdfPrfSpec) w 0
      (ansBudgetSum (mprimAnsBudget ℓ) hkdfPrfAnsBudget) T
      (A.q_prf + A.q_prim + q_sess) D g ∧
    A.run = simulateQ (routeMPrimToHkdfPrf ℓ Pt sP) (g ())

/-- Standard-model Kyber-1024 `KemIndCca` insecurity over `KemIndCcaMPrimRAMWithin`. -/
noncomputable def InSecKemIndCcaMPrim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_dec q_prim q_sess : ℕ) : ℝ≥0∞ :=
  ⨆ (A : KemIndCcaAdv)
    (_ : A.Bounded ∧ A.q_dec ≤ q_dec ∧ A.q_prim ≤ q_prim)
    (_ : KemIndCcaMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A),
    KemIndCca MP.P A

/-- Standard-model handshake `HkdfPrf` insecurity over `HkdfPrfMPrimRAMWithin` (zero RO). -/
noncomputable def InSecHkdfPrfMPrim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_prf q_prim q_sess : ℕ) : ℝ≥0∞ :=
  ⨆ (A : HkdfPrfAdv)
    (_ : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (_ : HkdfPrfMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A),
    HkdfPrf MP.P A

/-- Standard-model post-quantum HNDL `MPrim` handshake insecurity bound: evaluates
`pqxdhHndlKeyIndAdvantageBoundActiveδ` at `InSecKemIndCcaMPrim`, `InSecHkdfPrfMPrim`, and `0`
(`KemShCr`), charging `cAdvK` extra primitive calls for the multi-session simulator, with **zero**
Gap-DH / X25519 / XEdDSA / ROM terms. -/
noncomputable def pqxdhHndlKeyIndMPrimBoundδ (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (b : QueryBudget) (δ : ℝ≥0∞) (w T D cAdvK : ℕ) : ℝ≥0∞ :=
  pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
    (InSecKemIndCcaMPrim ℓ Pt MP w T D (hndlKemDecQueryBudget S b)
      (primQueryBudget S b + cAdvK) cAdvK)
    (InSecHkdfPrfMPrim ℓ Pt MP w T D (hndlHkdfPrfQueryBudget S b)
      (primQueryBudget S b + cAdvK) cAdvK)
    0

end MPrimHndlInSec

/-! ## 2. Zero-DDH Forward-Secrecy multi-wire session insecurities and scalar bound -/

/-- The 7 symmetric/KDF/multi-wire-AEAD primitive insecurity bounds for zero-DDH Forward-Secrecy
HNDL sessions — intentionally omitting any `cka` (DDH) field and using hoisted `multiWireOtcca`. -/
structure SessHndlMultiWireInSecValues where
  prng : ℝ≥0∞
  chainPrg : ℝ≥0∞
  saltPrf : ℝ≥0∞
  multiWireOtcca : ℝ≥0∞
  rootPrg : ℝ≥0∞
  extractPrf : ℝ≥0∞
  expandPrg : ℝ≥0∞

/-- Native Word-RAM `(w, T, D, q, q_mprim)` insecurity suprema for the 7 zero-DDH
symmetric/KDF/multi-wire-AEAD session primitives (the 7 non-CKA fields of `evalSessMPrimInSecs`,
independent of `qep`). -/
noncomputable def evalSessHndlMPrimInSecs (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimBundle ℓ Pt)
    (q w T D q_mprim : ℕ) : SessHndlMultiWireInSecValues where
  prng := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).prng
  chainPrg := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).chainPrg
  saltPrf := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).saltPrf
  multiWireOtcca := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).multiWireOtcca
  rootPrg := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).rootPrg
  extractPrf := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).extractPrf
  expandPrg := (evalSessMPrimInSecs ℓ Pt MP 0 q w T D q_mprim).expandPrg

/-- Scalar FS-AEAD per-slot bound with multi-wire OT-CCA hoisted outside the per-slot sum. -/
noncomputable def fsSlotScalarBoundHndlMW (qR : ℕ)
    (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  (∑ _k ∈ Finset.range (fsSlotCount qR), (E.chainPrg + 2 * E.saltPrf)) + 2 * E.multiWireOtcca

/-- Scalar FS-AEAD privacy bound (`2 * fsSlotScalarBoundHndlMW + 4 * qd * macForgeryProb`). -/
noncomputable def fsPrivScalarBoundHndlMW (C : Crypto) (qR qd : ℕ)
    (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  2 * fsSlotScalarBoundHndlMW qR E + 4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

/-- Scalar zero-DDH Figure 8 authentication bound (`tL = none` only, zero CKA, hoisted multi-wire). -/
noncomputable def fig8AuthHndlScalarBoundMW (C : Crypto) (qep q : ℕ)
    (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ((∑ _t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
      (2 * E.prng + ∑ _j ∈ Finset.range (q + 1), fsSlotScalarBoundHndlMW qR E))
    + 8 * macForgeryTerm C q)

/-- Scalar zero-DDH Figure 8 privacy bound (`tL = none` only, zero CKA, hoisted multi-wire). -/
noncomputable def fig8PrivHndlScalarBoundMW (C : Crypto) (qep q : ℕ)
    (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ∑ _i ∈ Finset.range ((qep + 1) + 1),
    (2 * E.prng + fsPrivScalarBoundHndlMW C qR q E + 2 * fsPrivScalarBoundHndlMW C qR q E)

/-- Closed-form zero-DDH Forward-Secrecy scalar session bound over the 7 symmetric/KDF/multi-wire
insecurity values `E` (zero `CKA`, zero `DeliverForge`/hidden-salt terms). -/
noncomputable def sessionHndlScalarBoundMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (E : SessHndlMultiWireInSecValues) : ℝ≥0∞ :=
  (2 * fig8AuthHndlScalarBoundMW C qep q E +
      fig8PrivHndlScalarBoundMW C qep q E +
      2 * refineConst C Dh encPt q qep δ +
      2 * (E.rootPrg + q * eps0IdealUnit C.F) +
      2 * E.rootPrg) +
    2 * E.extractPrf +
    2 * E.extractPrf +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ _j ∈ Finset.range spkSwapHybridCount, (E.expandPrg + E.extractPrf)) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

end CryptoVerification.E2E.Abstract
