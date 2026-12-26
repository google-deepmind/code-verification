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
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 -- proof-setup: allow-public-import HndlRes1, kemCcaAdvOf, hkdfPrfAdvOf appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire -- proof-setup: allow-public-import KemCcaAnsHonest, HkdfPrfAnsHonest, KemCcaInHonest, hndlKemCcaWire, hndlHkdfPrfWire appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Post-Quantum HNDL `MPrim` Primitive Insecurities & Semantic Advantage Bridges (`HndlMPrimDefs`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Defines the post-quantum HNDL counterparts of `AbstractInSec`'s `MPrimGA ℓ Pt` primitive
insecurity suprema (mirroring `InSecGapSigMPrim` / `InSecGapDhMPrim` / `pqxdhKeyIndMPrimInSecBoundδ`
verbatim, with **zero** Gap-DH / X25519 / XEdDSA / ROM / `KemShCr` terms) together with their
polymorphic 1-stage `MPrim` transducer evaluation kernels and game-advantage bridges:

1. **`MPrim` Routing, Adversary Classes, & `pqxdhHndlKeyIndMPrimBoundδ` (§1):**
   * `routeMPrimToChal`, `routeMPrimToKemCca`, `routeMPrimToHkdfPrf`: route
     `unifSpec + (MPrimGA ℓ Pt + C)` into `PrimBaseSpec + C` by evaluating `sessPrimSpec ℓ Pt`
     at `sP`.
   * `KemIndCcaMPrimRAMWithin`, `HkdfPrfMPrimRAMWithin`, `InSecKemIndCcaMPrim`,
     `InSecHkdfPrfMPrim`, and `pqxdhHndlKeyIndMPrimBoundδ`.
2. **Honest `MPrim` Predicates & `IsQueryBoundP` Routing Transfers (§2):**
   * `MPrimChalHonest`, `MPrimKemCcaHonest`, `MPrimHkdfPrfHonest`, nonempty `ShortAnsAt`
     witnesses, and `isQueryBoundP_routeMPrimToChal_{chal,prim}_of`.
3. **Lifted 1-Stage `MPrim` HNDL Kernel & Advantage Bridges (§3):**
   * `embedChalHndl`, `mprimHandleLoopHndl`, `mprimEval1Hndl`, `mprimEval1Hndl_honest_congr_adv`,
     `kemIndCca_adv_le_of_mprimEval1Hndl`, and `hkdfPrf_adv_le_of_mprimEval1Hndl`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec GameWireCodec
  OracleRAMTransducer RAMMacros RAMProgram RAMSnapshot ShortAnsAt TargetRAMWithin
  TransducerWireSpec WireCodec ansBudgetSum capQ₀ eqOnAnsAt evalRAMPhase restrictAnsAt
  routeUnifAssoc runRAMHandleLoop specAnsAt stepFuel)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey KeyIndAdversary
  KeyIndQuery PrimBaseSpec Primitives QueryBudget Setup isPrimQuery keyIndSpec kyberCtLen
  kyberPkLen primBaseImpl primImpl primQueryBudget primSpec sampleBytes32 sampleDRKey96
  sampleKemKeyGen)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhHndlKeyIndAdvantageBoundActiveδ
  primAnsBudget ramWireMin)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv HkdfPrfQuery KemCcaQuery KemIndCca KemIndCcaAdv
  hkdfPrfAnsBudget hkdfPrfExp hkdfPrfSpec hndlHkdfPrfQueryBudget hndlKemDecQueryBudget
  instBitCodecHkdfPrfQuery instBitCodecHkdfPrfSigma instBitCodecKemCcaQuery
  instBitCodecKemCcaSigma kemCcaAnsBudget kemCcaSpec kemIndCcaExp)
open _root_.SessionPrim (sessPrimImpl sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessPrimBundle mprimAnsBudget
  sessPrimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_drKey_len_of_32
  encode_option_none_len encode_option_some_len encode_prod_len hkdfDerive96_byte_lens
  mprim_shortAnsAt primImpl_shortAnsAt sessPrimImpl_shortAnsAt shortAnsAt_sigmaCodec_iff
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  isGameKind isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded liftChalPred pqChalAnsBudget
  supportHonest)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  primBaseImpl_liftTarget_inl_run primBaseImpl_liftTarget_inr_mem sampleBytes32_len
  shortAnsNonemptyAt_sum simulateQ_routeUnifAssoc_split
  simulateQ_stateful_capQ_eq_of_restrictAnsAt simulateQ_stateful_eq_of_honest
  unifAssocBridge_toQueryImpl)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (isQueryBoundP_of_bind_right_mem_support
  simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest simulateQ_eq_of_honest
  specHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (eqOnAnsAt_pure_left
  eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest KemCcaAnsHonest KemCcaInHonest
  hkdfPrfChalPreds hndlHkdfPrfWire hndlKemCcaWire kemCcaChalPreds pqChalAnsBudget_eq_hkdfPrf
  pqChalAnsBudget_eq_kemCca shortAnsNonemptyAt_hkdfPrfSpec shortAnsNonemptyAt_kemCcaSpec)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlRAMHandleChainHonestResp
  HndlRAMHandleLoopHonestResp HndlRes1 hkdfPrfAdvOf kemCcaAdvOf)

/-! ## §1. `MPrim` Routing, HNDL Word-RAM Classes, `InSec*MPrim`, & `pqxdhHndlKeyIndMPrimBoundδ` -/

section MPrimHndlInSec

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  [Inhabited Pt]

/-- Route `unifSpec + (MPrimGA ℓ Pt + C)` into `PrimBaseSpec + C` by evaluating
`sessPrimSpec ℓ Pt` via `sP` and forwarding coins, `primSpec`, and `C` unchanged. -/
@[expose] def routeMPrimToChal {ιC : Type} (C : OracleSpec ιC) (sP : SessPrimBundle ℓ Pt) :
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
@[expose] def KemIndCcaMPrimRAMWithin (sP : SessPrimBundle ℓ Pt) (w T D q_sess : ℕ)
    (A : KemIndCcaAdv) : Prop :=
  ∃ g : (Bytes × Bytes × Bytes) → OracleComp (unifSpec + (MPrimGA ℓ Pt + kemCcaSpec)) Bool,
    (∀ x, IsQueryBoundP (g x) (fun q => q matches .inr (.inl (.inr _))) q_sess) ∧
    TargetRAMWithin (MPrimGA ℓ Pt + kemCcaSpec) w ramWireMin
      (ansBudgetSum (mprimAnsBudget ℓ) kemCcaAnsBudget) T
      (A.q_dec + A.q_prim + q_sess) D g ∧
    ∀ pk ct ss : Bytes, (BitCodec.encode (pk, ct, ss)).length ≤ ramWireMin →
      A.run pk ct ss = simulateQ (routeMPrimToKemCca ℓ Pt sP) (g (pk, ct, ss))

/-- `HkdfPrfAdv` with `sessPrimSpec ℓ Pt` oracle access (`≤ q_sess` calls) in native word-RAM
(`n_in = 0`, `ansBudgetSum (mprimAnsBudget ℓ) hkdfPrfAnsBudget`). -/
@[expose] def HkdfPrfMPrimRAMWithin (sP : SessPrimBundle ℓ Pt) (w T D q_sess : ℕ)
    (A : HkdfPrfAdv) : Prop :=
  ∃ g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + hkdfPrfSpec)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl (.inr _))) q_sess ∧
    TargetRAMWithin (MPrimGA ℓ Pt + hkdfPrfSpec) w 0
      (ansBudgetSum (mprimAnsBudget ℓ) hkdfPrfAnsBudget) T
      (A.q_prf + A.q_prim + q_sess) D g ∧
    A.run = simulateQ (routeMPrimToHkdfPrf ℓ Pt sP) (g ())

/-- Standard-model Kyber-1024 `KemIndCca` insecurity over `KemIndCcaMPrimRAMWithin`. -/
@[expose] noncomputable def InSecKemIndCcaMPrim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_dec q_prim q_sess : ℕ) : ℝ≥0∞ :=
  ⨆ (A : KemIndCcaAdv)
    (_ : A.Bounded ∧ A.q_dec ≤ q_dec ∧ A.q_prim ≤ q_prim)
    (_ : KemIndCcaMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A),
    KemIndCca MP.P A

/-- Standard-model handshake `HkdfPrf` insecurity over `HkdfPrfMPrimRAMWithin` (zero RO). -/
@[expose] noncomputable def InSecHkdfPrfMPrim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_prf q_prim q_sess : ℕ) : ℝ≥0∞ :=
  ⨆ (A : HkdfPrfAdv)
    (_ : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (_ : HkdfPrfMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A),
    HkdfPrf MP.P A

/-- **Standard-model post-quantum HNDL `MPrim` handshake insecurity bound**
(`pqxdhHndlKeyIndMPrimBoundδ`): evaluates `pqxdhHndlKeyIndAdvantageBoundActiveδ` at
`InSecKemIndCcaMPrim`, `InSecHkdfPrfMPrim`, and `0` (`KemShCr`), charging `cAdvK` extra
primitive calls for the multi-session simulator, with **zero** Gap-DH / X25519 / XEdDSA / ROM
terms. -/
@[expose] noncomputable def pqxdhHndlKeyIndMPrimBoundδ (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (b : QueryBudget) (δ : ℝ≥0∞) (w T D cAdvK : ℕ) : ℝ≥0∞ :=
  pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
    (InSecKemIndCcaMPrim ℓ Pt MP w T D (hndlKemDecQueryBudget S b)
      (primQueryBudget S b + cAdvK) cAdvK)
    (InSecHkdfPrfMPrim ℓ Pt MP w T D (hndlHkdfPrfQueryBudget S b)
      (primQueryBudget S b + cAdvK) cAdvK)
    0

omit [Inhabited Pt] in
theorem le_inSecKemIndCcaMPrim {MP : ModelPrimBundle ℓ Pt}
    {w T D q_dec q_prim q_sess : ℕ} {A : KemIndCcaAdv}
    (hB : A.Bounded ∧ A.q_dec ≤ q_dec ∧ A.q_prim ≤ q_prim)
    (hR : KemIndCcaMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A) :
    KemIndCca MP.P A ≤ InSecKemIndCcaMPrim ℓ Pt MP w T D q_dec q_prim q_sess :=
  le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

omit [Inhabited Pt] in
theorem le_inSecHkdfPrfMPrim {MP : ModelPrimBundle ℓ Pt}
    {w T D q_prf q_prim q_sess : ℕ} {A : HkdfPrfAdv}
    (hB : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (hR : HkdfPrfMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A) :
    HkdfPrf MP.P A ≤ InSecHkdfPrfMPrim ℓ Pt MP w T D q_prf q_prim q_sess :=
  le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem pqxdhHndlKeyIndAdvantageBoundActiveδ_mono (S : Setup) (q_on : ℕ) (δ : ℝ≥0∞)
    {eCca₁ eCca₂ ePrf₁ ePrf₂ eShcr₁ eShcr₂ : ℝ≥0∞}
    (h1 : eCca₁ ≤ eCca₂) (h2 : ePrf₁ ≤ ePrf₂) (h3 : eShcr₁ ≤ eShcr₂) :
    pqxdhHndlKeyIndAdvantageBoundActiveδ S q_on δ eCca₁ ePrf₁ eShcr₁ ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S q_on δ eCca₂ ePrf₂ eShcr₂ := by
  unfold pqxdhHndlKeyIndAdvantageBoundActiveδ
    _root_.SignalPqxdh.Security.Abstract.pqxdhHndlKeyIndBoundActive
  dsimp only
  gcongr

end MPrimHndlInSec

/-! ## §2. Honest `MPrim` Predicates, Nonempty Witnesses, & `IsQueryBoundP` Transfers -/

section HonestAndQB

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]

private theorem probComp_support_nonempty_h {α : Type} (m : ProbComp α) : ∃ a, a ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind _ _ ih =>
    obtain ⟨a, ha⟩ := ih 0
    exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨0, by simp, ha⟩⟩

/-- Combined `MPrimGA ℓ Pt` implementation in `ProbComp`. -/
@[expose] def mprimProbImpl (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (MPrimGA ℓ Pt) ProbComp :=
  primImpl MP.P +
    sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam

/-- Honest `MPrimGA ℓ Pt` answer predicate at `MP`: realizable by `MP` and within `mprimAnsBudget ℓ`. -/
@[expose] def MPrimAnsHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :
    (q : (MPrimGA ℓ Pt).Domain) → (MPrimGA ℓ Pt).Range q → Prop
  | .inl pq, a => a ∈ support (primImpl MP.P pq) ∧ ShortAnsAt primSpec primAnsBudget pq a
  | .inr spq, a =>
      a ∈ support (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
        MP.sP.decT MP.sP.lam spq) ∧
      ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) spq a

theorem mprimAnsHonest_shortAnsAt {MP : ModelPrimBundle ℓ Pt}
    (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q)
    (h : MPrimAnsHonest ℓ Pt MP q a) : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) q a := by
  rcases q with pq | spq
  · exact (shortAnsAt_sum_inl_iff primSpec (sessPrimSpec ℓ Pt) _ _ pq a).2 h.2
  · exact (shortAnsAt_sum_inr_iff primSpec (sessPrimSpec ℓ Pt) _ _ spq a).2 h.2

theorem mprim_shortAns_nonempty (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) := fun mpq => by
  obtain ⟨a, ha⟩ := probComp_support_nonempty_h (mprimProbImpl ℓ Pt MP mpq)
  exact ⟨a, mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr mpq a ha⟩

/-- Honest `MPrimGA ℓ Pt + C` answer predicate at `MP` relative to `honestChal` on `primSpec + C`. -/
@[expose] def MPrimChalHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    {ιC : Type} (C : OracleSpec ιC) [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    (ansC : C.Domain → ℕ)
    (honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop)
    (MP : ModelPrimBundle ℓ Pt) :
    (q : (MPrimGA ℓ Pt + C).Domain) → (MPrimGA ℓ Pt + C).Range q → Prop
  | .inl mpq, a => MPrimAnsHonest ℓ Pt MP mpq a
  | .inr cq, a => honestChal (.inr cq) a ∧ ShortAnsAt C ansC cq a

/-- Honest `MPrimGA ℓ Pt + kemCcaSpec` answer predicate at `MP`. -/
abbrev MPrimKemCcaHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :=
  MPrimChalHonest ℓ Pt kemCcaSpec kemCcaAnsBudget KemCcaAnsHonest MP

/-- Honest `MPrimGA ℓ Pt + hkdfPrfSpec` answer predicate at `MP`. -/
abbrev MPrimHkdfPrfHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :=
  MPrimChalHonest ℓ Pt hkdfPrfSpec hkdfPrfAnsBudget HkdfPrfAnsHonest MP

theorem mprimChalHonest_shortAnsAt {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    (q : (MPrimGA ℓ Pt + C).Domain) (a : (MPrimGA ℓ Pt + C).Range q)
    (h : MPrimChalHonest ℓ Pt C ansC honestChal MP q a) :
    ShortAnsAt (MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC) q a := by
  rcases q with mpq | cq
  · exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) C _ _ mpq a).2 (mprimAnsHonest_shortAnsAt mpq a h)
  · exact (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) C _ _ cq a).2 h.2

theorem mprimKemCca_shortAns_nonempty (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + kemCcaSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) kemCcaAnsBudget) :=
  shortAnsNonemptyAt_sum (mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr)
    shortAnsNonemptyAt_kemCcaSpec

theorem mprimHkdfPrf_shortAns_nonempty (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + hkdfPrfSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) hkdfPrfAnsBudget) :=
  shortAnsNonemptyAt_sum (mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr)
    shortAnsNonemptyAt_hkdfPrfSpec

private theorem isQueryBoundP_simulateQ_imp {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (P₁ : ι₁ → Prop) [DecidablePred P₁] (P₂ : ι₂ → Bool)
    (h0 : ∀ q, ¬ P₁ q → IsQueryBoundP (impl q) (fun x => P₂ x = true) 0)
    (h1 : ∀ q, P₁ q → IsQueryBoundP (impl q) (fun x => P₂ x = true) 1)
    {α : Type} (X : OracleComp spec₁ α) {m : ℕ} (h : IsQueryBoundP X P₁ m) :
    IsQueryBoundP (simulateQ impl X) (fun x => P₂ x = true) m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure a => rw [simulateQ_pure]; exact (isQueryBoundP_pure _ a 0).mono (Nat.zero_le m)
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h; rw [simulateQ_bind, simulateQ_spec_query]
    by_cases ht : P₁ t
    · have := h.1.resolve_left (not_not.mpr ht)
      exact (isQueryBoundP_bind (h1 t ht) fun v _ => ih v (by simpa [ht] using h.2 v)).mono (by omega)
    · exact (isQueryBoundP_bind (h0 t ht) fun v _ => ih v (by simpa [ht] using h.2 v)).mono (by omega)

private theorem isQueryBoundP_coinZero {ι : Type} {spec : OracleSpec ι}
    (f : QueryImpl unifSpec (OracleComp spec)) (P : ι → Bool)
    (hf : ∀ u, IsQueryBoundP (f u) (fun x => P x = true) 0) {α : Type} (m : ProbComp α) :
    IsQueryBoundP (simulateQ f m) (fun x => P x = true) 0 := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact (isQueryBoundP_bind (hf u) fun v _ => ih v).mono (by omega)

omit [BitCodec Pt] in
private theorem isQueryBoundP_routeMPrimToChal_gen [Inhabited Pt] {ιC : Type} (C : OracleSpec ιC)
    (sP : SessPrimBundle ℓ Pt)
    (P₁ : (unifSpec + (MPrimGA ℓ Pt + C)).Domain → Prop) [DecidablePred P₁]
    (P₂ : (PrimBaseSpec + C).Domain → Bool)
    (hU : ∀ u, P₂ (.inl (.inl u)) = false ∧ ¬ P₁ (.inl u))
    (hS : ∀ spq, ¬ P₁ (.inr (.inl (.inr spq))))
    (hP : ∀ pq, P₂ (.inl (.inr pq)) = true ↔ P₁ (.inr (.inl (.inl pq))))
    (hC : ∀ cq, P₂ (.inr cq) = true ↔ P₁ (.inr (.inr cq)))
    {α : Type} (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) α) {m : ℕ}
    (h : IsQueryBoundP X P₁ m) :
    IsQueryBoundP (simulateQ (routeMPrimToChal ℓ Pt C sP) X) (fun q => P₂ q = true) m := by
  have hq0 : ∀ q : (PrimBaseSpec + C).Domain, P₂ q ≠ true →
      IsQueryBoundP (liftM ((PrimBaseSpec + C).query q) : OracleComp _ _)
        (fun x => P₂ x = true) 0 :=
    fun q hq => (isQueryBoundP_query_iff (spec := PrimBaseSpec + C) _ _ 0).2 (fun h' => absurd h' hq)
  have hq1 : ∀ q : (PrimBaseSpec + C).Domain,
      IsQueryBoundP (liftM ((PrimBaseSpec + C).query q) : OracleComp _ _)
        (fun x => P₂ x = true) 1 :=
    fun _ => (isQueryBoundP_query_iff (spec := PrimBaseSpec + C) _ _ 1).2 (fun _ => Nat.zero_lt_one)
  refine isQueryBoundP_simulateQ_imp (routeMPrimToChal ℓ Pt C sP) P₁ P₂
    (fun t ht => ?_) (fun t ht => ?_) X h
  · rcases t with u | ((pq | spq) | cq)
    · exact hq0 _ (by simp [(hU u).1])
    · exact hq0 _ fun hp => absurd ((hP pq).1 hp) ht
    · exact isQueryBoundP_coinZero _ P₂ (fun u => hq0 _ (by simp [(hU u).1])) _
    · exact hq0 _ fun hc => absurd ((hC cq).1 hc) ht
  · rcases t with u | ((pq | spq) | cq)
    · exact absurd ht (hU u).2
    · exact hq1 _
    · exact absurd ht (hS spq)
    · exact hq1 _

omit [BitCodec Pt] in
theorem isQueryBoundP_routeMPrimToChal_chal_of [Inhabited Pt] {ιC : Type} {C : OracleSpec ιC}
    (sP : SessPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) α) {m : ℕ}
    (h : IsQueryBoundP X (fun t => t matches .inr (.inr _)) m) :
    IsQueryBoundP (simulateQ (routeMPrimToChal ℓ Pt C sP) X) (fun q => q.isRight = true) m :=
  isQueryBoundP_routeMPrimToChal_gen C sP _ (fun q => q.isRight)
    (fun _ => ⟨rfl, by simp⟩) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) X h

omit [BitCodec Pt] in
theorem isQueryBoundP_routeMPrimToChal_prim_of [Inhabited Pt] {ιC : Type} {C : OracleSpec ιC}
    (sP : SessPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) α) {m : ℕ}
    (h : IsQueryBoundP X (fun t => t matches .inr (.inl (.inl _))) m) :
    IsQueryBoundP (simulateQ (routeMPrimToChal ℓ Pt C sP) X) (fun q => isPrimQuery q = true) m :=
  isQueryBoundP_routeMPrimToChal_gen C sP _ isPrimQuery
    (fun _ => ⟨rfl, by simp⟩) (fun _ => by simp) (fun _ => by simp [isPrimQuery])
    (fun _ => by simp [isPrimQuery]) X h

end HonestAndQB

/-! ## §3. Lifted 1-Stage `MPrim` HNDL Kernel & Advantage Bridges -/

section LiftedKernelAndBridges

/-- Embed `unifSpec + (primSpec + C)` into `unifSpec + (MPrimGA ℓ Pt + C)`. -/
@[expose] def embedChalHndl (ℓ : ℕ) (Pt : Type) {ιC : Type} (C : OracleSpec ιC) :
    QueryImpl (unifSpec + (primSpec + C)) (OracleComp (unifSpec + (MPrimGA ℓ Pt + C))) where
  toFun
    | .inl u => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inl u) :
          OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (unifSpec.Range u))
    | .inr (.inl pq) => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr (.inl (.inl pq))) :
          OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (primSpec.Range pq))
    | .inr (.inr cq) => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr (.inr cq)) :
          OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (C.Range cq))

/-- 1-stage `MPrim`-preserving handle loop over `unifSpec + (MPrimGA ℓ Pt + C)`. -/
@[expose] def mprimHandleLoopHndl (ℓ : ℕ) (Pt : Type) {ιG ιC : Type}
    {G : OracleSpec ιG} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {aOut : Type} {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) aOut) :
    ℕ → RAMSnapshot r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (aOut × RAMSnapshot r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (aOut × RAMSnapshot r))
    (fun b _ snap => pure (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inl u) :
            OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (unifSpec.Range u)) >>= fun v => rec v fuel snap
      | .inr (.inl mpq) => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr (.inl mpq)) :
            OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) ((MPrimGA ℓ Pt).Range mpq)) >>= fun a => rec a fuel snap
      | .inr (.inr kq) => match fuel with
          | 0 => pure (cAOut.defaultVal, snap)
          | fuel' + 1 => do
              let (respBits, snap') ← simulateQ (embedChalHndl ℓ Pt C)
                (evalRAMPhase (spec := primSpec + C) w RAMMacros.none handleP (tStep kq) snap (game.encQ kq))
              rec (game.decR kq respBits) fuel' snap') oa

/-- Lifted 1-stage `MPrim` HNDL transducer evaluation (`KemIndCca`, `HkdfPrf`). -/
@[expose] def mprimEval1Hndl (ℓ : ℕ) (Pt : Type) {ιG ιC ιT : Type}
    {G : OracleSpec ιG} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In Out : Type} (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + C) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel : ℕ) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Out := do
  let (_, snap₀) ← simulateQ (embedChalHndl ℓ Pt C)
    (evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.initP R.tInit
      (RAMSnapshot.empty R.r) (ws.cIn.encode x))
  let (b, snap₁) ← mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP
    (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa qFuel snap₀
  let (outBits, _) ← simulateQ (embedChalHndl ℓ Pt C)
    (evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap₁ (ws.cAOut.encode b))
  pure (ws.cOut.decodeOut outBits)

private theorem simulateQ_oq {ι : Type} {spec : OracleSpec ι}
    {M : Type → Type} [Monad M] [LawfulMonad M]
    (impl : QueryImpl spec M) (t : spec.Domain) :
    simulateQ impl (query (spec := spec) t) = impl t :=
  simulateQ_spec_query impl t

private theorem simulateQ_comp {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {M : Type → Type} [Monad M] [LawfulMonad M]
    (f : QueryImpl spec₁ (OracleComp spec₂)) (g : QueryImpl spec₂ M) (h : QueryImpl spec₁ M)
    (hStep : ∀ q, simulateQ g (f q) = h q) {α : Type} (X : OracleComp spec₁ α) :
    simulateQ g (simulateQ f X) = simulateQ h X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, hStep q, simulateQ_bind,
      simulateQ_spec_query]
    exact bind_congr ih

private theorem simulateQ_comp_stateT {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ : Type} (f : QueryImpl spec₁ (OracleComp spec₂))
    (g : QueryImpl spec₂ (StateT σ ProbComp)) (h : QueryImpl spec₁ (StateT σ ProbComp))
    (hStep : ∀ q s, (simulateQ g (f q)).run s = (h q).run s)
    {α : Type} (X : OracleComp spec₁ α) (s : σ) :
    (simulateQ g (simulateQ f X)).run s = (simulateQ h X).run s :=
  congrFun (simulateQ_comp f g h (fun q => funext (hStep q)) X) s

private theorem liftM_eq_simulateQ_inl {ι α : Type} {W : OracleSpec ι} (m : ProbComp α) :
    (liftM m : OracleComp (unifSpec + W) α) =
      simulateQ (QueryImpl.mk fun u => (query (spec := unifSpec + W) (.inl u) : OracleComp _ _)) m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
    change ((query (spec := unifSpec + W) (.inl u) : OracleComp _ _) >>=
      fun v => (liftM (mx v) : OracleComp (unifSpec + W) α)) = _
    rw [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih

private theorem simulateQ_liftCoins_prob {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec ProbComp) (f : QueryImpl unifSpec (OracleComp spec))
    (hf : ∀ u, simulateQ impl (f u) = query u) {α : Type} (m : ProbComp α) :
    simulateQ impl (simulateQ f m) = m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, hf u]; exact bind_congr ih

private theorem simulateQ_stateful_liftCoins {ιC σ α : Type} {C : OracleSpec ιC} (P : Primitives)
    (chalS : QueryImpl C (StateT σ ProbComp)) (m : ProbComp α) (s : σ) :
    (simulateQ (((primBaseImpl P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (QueryImpl.mk fun u => (query (spec := PrimBaseSpec + C) (.inl (.inl u)) :
            OracleComp (PrimBaseSpec + C) (unifSpec u))) m)).run s =
      (StateT.lift m : StateT σ ProbComp α).run s := by
  induction m using OracleComp.inductionOn generalizing s with
  | pure _ => simp [StateT.run_lift]
  | query_bind u _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, simulateQ_oq]
    simp only [QueryImpl.add_apply_inl]
    rw [primBaseImpl_liftTarget_inl_run, StateT.run_lift, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
    simp only [Function.comp_apply, pure_bind]
    exact bind_congr fun v => by rw [ih v s, StateT.run_lift]

private theorem simulateQ_stateful_routeUnifAssoc_liftM {ιC σ α : Type} {C : OracleSpec ιC}
    (P : Primitives) (chalS : QueryImpl C (StateT σ ProbComp)) (m : ProbComp α) (s : σ) :
    (simulateQ (((primBaseImpl P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeUnifAssoc primSpec C)
          (liftM m : OracleComp (unifSpec + (primSpec + C)) α))).run s =
      (StateT.lift m : StateT σ ProbComp α).run s := by
  rw [liftM_eq_simulateQ_inl,
      simulateQ_comp _ (routeUnifAssoc primSpec C)
        (QueryImpl.mk fun u => (query (spec := PrimBaseSpec + C) (.inl (.inl u)) : OracleComp _ _))
        (fun _ => simulateQ_oq _ _) m]
  exact simulateQ_stateful_liftCoins P chalS m s

private theorem liftM_bind_step {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {α aOut β : Type} (F : OracleComp (unifSpec + G) aOut → OracleComp (unifSpec + W) β)
    (hInl : ∀ (u : ℕ) (k : unifSpec.Range u → OracleComp (unifSpec + G) aOut),
      F ((liftM ((unifSpec + G).query (.inl u)) : OracleComp (unifSpec + G) _) >>= k) =
        (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) _) >>= fun v => F (k v))
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) :
    F ((liftM m : OracleComp (unifSpec + G) α) >>= k) =
      (liftM m : OracleComp (unifSpec + W) α) >>= fun a => F (k a) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
    change F (((liftM ((unifSpec + G).query (.inl u)) : OracleComp _ _) >>=
        fun v => (liftM (mx v) : OracleComp (unifSpec + G) α)) >>= k) =
      ((liftM ((unifSpec + W).query (.inl u)) : OracleComp _ _) >>=
        fun v => (liftM (mx v) : OracleComp (unifSpec + W) α)) >>= _
    rw [bind_assoc, bind_assoc, hInl]; exact bind_congr ih

private theorem runRAMHandleLoop_liftM_bind {ιG ιW α aOut : Type} {G : OracleSpec ιG}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W) α) >>= fun a =>
        runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut (k a) fuel snap :=
  liftM_bind_step (fun oa' => runRAMHandleLoop w RAMMacros.none handleP tStep game cAOut oa' fuel snap)
    (fun _ _ => by dsimp only [runRAMHandleLoop]; rw [OracleComp.construct_query_bind]; rfl) m k

private theorem simulateQ_stateless_eq_of_honest {ι : Type} {W : OracleSpec ι}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (impl : QueryImpl W ProbComp) (hHon : ∀ q a, a ∈ support (impl q) → honestW q a)
    {α : Type} {X Y : OracleComp (unifSpec + W) α}
    (hEq : simulateQ (restrictHonest honestW) X = simulateQ (restrictHonest honestW) Y) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y := by
  exact simulateQ_eq_of_honest impl hHon hEq

private theorem mprimAnsHonest_of_mprimProbImpl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q)
    (ha : a ∈ support (mprimProbImpl ℓ Pt MP q)) : MPrimAnsHonest ℓ Pt MP q a := by
  rcases q with pq | spq
  · exact ⟨ha, primImpl_shortAnsAt hP hSpqr pq a ha⟩
  · exact ⟨ha, sessPrimImpl_shortAnsAt ℓ Pt hPt MP.sP.C MP.sP.K MP.sP.Dh
      MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq a ha⟩

private theorem support_embed_restrictHonest {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {H₁ : (q : W₁.Domain) → W₁.Range q → Prop} {H₂ : (q : W₂.Domain) → W₂.Range q → Prop}
    (emb : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + W₂)))
    (hInr : ∀ q a, a ∈ support (simulateQ (restrictHonest H₂) (emb (.inr q))) → H₁ q a)
    {α : Type} (Z : OracleComp (unifSpec + W₁) α) {x : α}
    (hx : x ∈ support (simulateQ (restrictHonest H₂) (simulateQ emb Z))) :
    x ∈ supportHonest H₁ Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ =>
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp [supportHonest]
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, mem_support_bind_iff] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    dsimp only [supportHonest]; rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with u | q
    · exact (mem_support_bind_iff _ _ _).2
        ⟨v, by simp [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest], ih v hxv⟩
    · dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest]
      rw [bind_map_left, mem_support_bind_iff]; exact ⟨⟨v, hInr q v hv⟩, by simp, ih v hxv⟩

private theorem support_embedChalHndl_restrictHonest {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    (hPrimHon : ∀ pq a, a ∈ support (primImpl MP.P pq) → honestChal (.inl pq) a)
    {α : Type} (Z : OracleComp (unifSpec + (primSpec + C)) α) {x : α}
    (hx : x ∈ support (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
        (simulateQ (embedChalHndl ℓ Pt C) Z))) :
    x ∈ supportHonest honestChal Z :=
  support_embed_restrictHonest (embedChalHndl ℓ Pt C) (fun q a ha => by
    rcases q with pq | cq <;>
      (dsimp only [embedChalHndl] at ha; rw [simulateQ_spec_query] at ha
       dsimp only [restrictHonest] at ha; rw [support_map, Set.mem_image] at ha
       obtain ⟨⟨_, h⟩, -, rfl⟩ := ha)
    · exact hPrimHon pq _ h.1
    · exact h.1) Z hx

private theorem simulateQ_routeMPrimToChal_embedChalHndl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιC : Type} (C : OracleSpec ιC) (sP : SessPrimBundle ℓ Pt) {α : Type}
    (Z : OracleComp (unifSpec + (primSpec + C)) α) :
    simulateQ (routeMPrimToChal ℓ Pt C sP) (simulateQ (embedChalHndl ℓ Pt C) Z) =
      simulateQ (routeUnifAssoc primSpec C) Z :=
  simulateQ_comp (embedChalHndl ℓ Pt C) (routeMPrimToChal ℓ Pt C sP) (routeUnifAssoc primSpec C)
    (fun t => by rcases t with _ | (_ | _) <;> exact simulateQ_spec_query _ _) Z

private theorem simulateQ_stateful_routeMPrimToChal {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ιC σ α : Type} {C : OracleSpec ιC}
    (MP : ModelPrimBundle ℓ Pt) (chalS : QueryImpl C (StateT σ ProbComp))
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) α) (s : σ) :
    let uImpl : QueryImpl unifSpec (StateT σ ProbComp) :=
      QueryImpl.mk fun u => ((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) (.inl u)
    let mpLift : QueryImpl (MPrimGA ℓ Pt) (StateT σ ProbComp) :=
      (mprimProbImpl ℓ Pt MP).liftTarget (StateT σ ProbComp)
    (simulateQ (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeMPrimToChal ℓ Pt C MP.sP) X)).run s =
      (simulateQ (uImpl + (mpLift + chalS)) X).run s :=
  simulateQ_comp_stateT (routeMPrimToChal ℓ Pt C MP.sP)
    (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS) _ (fun t s' => by
      rcases t with _ | ((_ | _) | _)
      · dsimp only [routeMPrimToChal]; rw [simulateQ_oq]; rfl
      · dsimp only [routeMPrimToChal]; rw [simulateQ_oq]; rfl
      · exact simulateQ_stateful_liftCoins MP.P chalS _ s'
      · dsimp only [routeMPrimToChal]; rw [simulateQ_oq]; rfl) X s

private theorem simulateQ_stateless_routeMPrimToChal {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ιC α : Type} {C : OracleSpec ιC}
    (MP : ModelPrimBundle ℓ Pt) (chalImpl : QueryImpl C ProbComp)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) α) :
    simulateQ (primBaseImpl MP.P + chalImpl) (simulateQ (routeMPrimToChal ℓ Pt C MP.sP) X) =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + (mprimProbImpl ℓ Pt MP + chalImpl)) X :=
  simulateQ_comp (routeMPrimToChal ℓ Pt C MP.sP) (primBaseImpl MP.P + chalImpl) _ (fun t => by
    rcases t with _ | ((_ | _) | _)
    · exact simulateQ_spec_query _ _
    · exact simulateQ_spec_query _ _
    · exact simulateQ_liftCoins_prob (primBaseImpl MP.P + chalImpl) _ (fun _ => by rw [simulateQ_oq]; rfl) _
    · exact simulateQ_spec_query _ _) X

private theorem simulateQ_stateful_routeMPrimToChal_mprimEval1Hndl {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG ιC ιT σ : Type} {G : OracleSpec ιG} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In Out : Type} (MP : ModelPrimBundle ℓ Pt) (chalS : QueryImpl C (StateT σ ProbComp))
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + C) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel : ℕ) (s₀ : σ) :
    (simulateQ (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeMPrimToChal ℓ Pt C MP.sP) (mprimEval1Hndl ℓ Pt R w ws oa x qFuel))).run s₀ =
      (simulateQ (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeUnifAssoc primSpec C)
          (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x qFuel))).run s₀ := by
  let envS := ((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel : ℕ)
      (snap : RAMSnapshot R.r) (s : σ),
      (simulateQ envS (simulateQ (routeMPrimToChal ℓ Pt C MP.sP)
        (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
          ws.game ws.cAOut oa' fuel snap))).run s =
      (simulateQ envS (simulateQ (routeUnifAssoc primSpec C)
        (runRAMHandleLoop w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game)
          ws.game ws.cAOut (simulateQ (simMPrimAdv ℓ Pt MP G) oa') fuel snap))).run s := by
    intro oa'; induction oa' with
    | pure _ => intro _ _ _; rfl
    | queryBind q _ ih =>
      intro fuel snap s; rcases q with u | ((pq | spq) | kq)
      · change (simulateQ envS (simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inl u) : OracleComp _ _) >>= _))).run s =
          (simulateQ envS (simulateQ _ ((query (spec := unifSpec + (primSpec + C)) (.inl u) : OracleComp _ _) >>= _))).run s
        rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]
        dsimp only [routeMPrimToChal]; rw [simulateQ_oq]
        conv_rhs => rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]
                    dsimp only [routeUnifAssoc]; rw [simulateQ_oq]
        exact bind_congr fun p => ih p.1 fuel snap p.2
      · change (simulateQ envS (simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr (.inl (.inl pq))) : OracleComp _ _) >>= _))).run s =
          (simulateQ envS (simulateQ _ (runRAMHandleLoop _ _ _ _ _ _ ((liftM _ : OracleComp (unifSpec + G) _) >>= _) fuel snap))).run s
        rw [runRAMHandleLoop_liftM_bind]
        conv_lhs => rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]
                    dsimp only [routeMPrimToChal]; rw [simulateQ_oq]
        conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_stateful_routeUnifAssoc_liftM MP.P chalS _ s]
        exact bind_congr fun p => ih p.1 fuel snap p.2
      · change (simulateQ envS (simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr (.inl (.inr spq))) : OracleComp _ _) >>= _))).run s =
          (simulateQ envS (simulateQ _ (runRAMHandleLoop _ _ _ _ _ _ ((liftM _ : OracleComp (unifSpec + G) _) >>= _) fuel snap))).run s
        rw [runRAMHandleLoop_liftM_bind]
        conv_lhs => rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]
                    dsimp only [routeMPrimToChal]; rw [simulateQ_stateful_liftCoins MP.P chalS _ s]
        conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_stateful_routeUnifAssoc_liftM MP.P chalS _ s]
        exact bind_congr fun p => ih p.1 fuel snap p.2
      · cases fuel with
        | zero => rfl
        | succ fuel' =>
          change (simulateQ envS (simulateQ _ (simulateQ (embedChalHndl ℓ Pt C) _ >>= _))).run s =
            (simulateQ envS (simulateQ _ (evalRAMPhase _ _ _ _ _ _ >>= _))).run s
          conv_lhs => rw [simulateQ_bind, simulateQ_routeMPrimToChal_embedChalHndl, simulateQ_bind, StateT.run_bind]
          conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind]
          exact bind_congr fun ⟨⟨respBits, snap'⟩, s'⟩ => ih (ws.game.decR kq respBits) fuel' snap' s'
  unfold mprimEval1Hndl OracleRAMTransducer.evalKernel
  simp only [simulateQ_bind, simulateQ_routeMPrimToChal_embedChalHndl, StateT.run_bind]
  refine bind_congr fun ⟨⟨_, snap₀⟩, s₁⟩ => ?_
  rw [hLoop oa qFuel snap₀ s₁]
  exact bind_congr fun ⟨⟨_, _⟩, _⟩ => by simp only [simulateQ_pure]

private theorem simulateQ_stateless_routeMPrimToChal_mprimEval1Hndl {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG ιC ιT : Type} {G : OracleSpec ιG} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In Out : Type} (MP : ModelPrimBundle ℓ Pt) (chalImpl : QueryImpl C ProbComp)
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + C) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel : ℕ) :
    simulateQ (primBaseImpl MP.P + chalImpl)
        (simulateQ (routeMPrimToChal ℓ Pt C MP.sP) (mprimEval1Hndl ℓ Pt R w ws oa x qFuel)) =
      simulateQ (primBaseImpl MP.P + chalImpl)
        (simulateQ (routeUnifAssoc primSpec C)
          (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x qFuel)) := by
  let chalS : QueryImpl C (StateT Unit ProbComp) := chalImpl.liftTarget (StateT Unit ProbComp)
  have hLiftEq : ∀ Z : OracleComp (PrimBaseSpec + C) Out,
      Prod.fst <$> (simulateQ (((primBaseImpl MP.P).liftTarget (StateT Unit ProbComp)) + chalS) Z).run () =
        simulateQ (primBaseImpl MP.P + chalImpl) Z := fun Z => by
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, simulateQ_bind, simulateQ_spec_query]
      rcases q with _ | _ <;>
        (change (StateT.lift _).run () >>= _ = _; simp only [StateT.run_lift, bind_assoc, pure_bind]; exact bind_congr ih)
  rw [← hLiftEq, ← hLiftEq,
      simulateQ_stateful_routeMPrimToChal_mprimEval1Hndl MP chalS R w ws oa x qFuel ()]

private theorem allGameQueriesFit_of_liftM_bind {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {α β : Type} {n : ℕ} {m : ProbComp α} {k : α → OracleComp (unifSpec + G) β}
    (h : AllGameQueriesFit n ((liftM m : OracleComp (unifSpec + G) α) >>= k)) {a : α}
    (ha : a ∈ support m) :
    AllGameQueriesFit n (k a) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha; simpa using h
  | query_bind _ mx ih =>
    rcases (mem_support_bind_iff _ _ _).1 ha with ⟨v, _, hav⟩
    change ∀ v', AllGameQueriesFit n ((liftM (mx v') : OracleComp (unifSpec + G) α) >>= k) at h
    exact ih v (h v) hav

private theorem liftM_mem_support {ι : Type} {G : OracleSpec ι} {α : Type} {m : ProbComp α} {a : α}
    (hm : a ∈ support m) : a ∈ support (liftM m : OracleComp (unifSpec + G) α) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simpa using hm
  | query_bind u m0 ih =>
    rcases (mem_support_bind_iff _ _ _).1 hm with ⟨v, _, hv⟩
    change a ∈ support ((query (spec := unifSpec + G) (.inl u) : OracleComp _ _) >>= fun v' =>
      (liftM (m0 v') : OracleComp (unifSpec + G) α))
    exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ih v hv⟩

private theorem advGameBounded_step_mprimAnsHonest {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {MP : ModelPrimBundle ℓ Pt} {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    {mpq : (MPrimGA ℓ Pt).Domain}
    {mx : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP G)
        (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inl mpq)) mx)))
    {a : (MPrimGA ℓ Pt).Range mpq} (hHon : MPrimAnsHonest ℓ Pt MP mpq a) :
    AdvGameBounded game qFuel counts n (simulateQ (simMPrimAdv ℓ Pt MP G) (mx a)) := by
  have hStep : ∀ {α : Type} (m : ProbComp α) (k : α → OracleComp (unifSpec + G) Bool) {a : α},
      AdvGameBounded game qFuel counts n ((liftM m : OracleComp (unifSpec + G) α) >>= k) →
      a ∈ support m → AdvGameBounded game qFuel counts n (k a) := by
    rintro _ _ _ _ ⟨ht, hk, hf⟩ ha
    exact ⟨isQueryBoundP_of_bind_right_mem_support _ _ _ (liftM_mem_support ha) ht,
      fun j => isQueryBoundP_of_bind_right_mem_support _ _ _ (liftM_mem_support ha) (hk j),
      allGameQueriesFit_of_liftM_bind hf ha⟩
  rcases mpq with pq | spq
  · exact hStep (primImpl MP.P pq) (fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) hBnd hHon.1
  · exact hStep (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
      MP.sP.lam spq) (fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) hBnd hHon.1

private theorem advGameBounded_step_inl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {MP : ModelPrimBundle ℓ Pt} {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    {u : ℕ} {mx : unifSpec.Range u → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP G)
        (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl u) mx)))
    (v : unifSpec.Range u) :
    AdvGameBounded game qFuel counts n (simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) := by
  obtain ⟨hTot, hK, hFit⟩ := hBnd
  have hSim : simulateQ (simMPrimAdv ℓ Pt MP G)
      (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl u) mx) =
      (liftM ((unifSpec + G).query (.inl u)) >>= fun w => simulateQ (simMPrimAdv ℓ Pt MP G) (mx w)) := rfl
  rw [hSim] at hTot hK hFit
  rw [isQueryBoundP_query_bind_iff] at hTot
  refine ⟨by simpa using hTot.2 v, fun k => ?_, hFit v⟩
  have hk := hK k; rw [isQueryBoundP_query_bind_iff] at hk; simpa [isGameKind] using hk.2 v

private theorem advGameBounded_step_game {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {MP : ModelPrimBundle ℓ Pt} {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    (hKindLt : ∀ t : G.Domain, game.kind t < 2)
    {kq : G.Domain} {mx : G.Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP G)
        (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr kq)) mx))) :
    let k : Fin 2 := ⟨game.kind kq, hKindLt kq⟩
    0 < qFuel ∧ 0 < counts k ∧ (BitCodec.encode kq).length ≤ n ∧
      ∀ resp, AdvGameBounded game (qFuel - 1) (Function.update counts k (counts k - 1)) n
        (simulateQ (simMPrimAdv ℓ Pt MP G) (mx resp)) := by
  intro k
  have hSim : simulateQ (simMPrimAdv ℓ Pt MP G)
      (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr kq)) mx) =
      (liftM ((unifSpec + G).query (.inr kq)) >>= fun w => simulateQ (simMPrimAdv ℓ Pt MP G) (mx w)) := rfl
  rw [hSim] at hBnd; obtain ⟨hTot, hK, hFit⟩ := hBnd; rw [isQueryBoundP_query_bind_iff] at hTot
  simp only [Sum.isRight_inr, ↓reduceIte, not_true_eq_false, false_or] at hTot
  have hk0 := hK k; rw [isQueryBoundP_query_bind_iff] at hk0
  simp only [show isGameKind game k.val (.inr kq) = true by simp [isGameKind, k],
    ↓reduceIte, not_true_eq_false, false_or] at hk0
  change (BitCodec.encode kq).length ≤ n ∧ ∀ resp, AllGameQueriesFit n _ at hFit
  refine ⟨hTot.1, hk0.1, hFit.1, fun resp => ⟨hTot.2 resp, fun k' => ?_, hFit.2 resp⟩⟩
  by_cases hkk : k' = k
  · subst hkk; simpa only [Function.update_self] using hk0.2 resp
  · rw [Function.update_of_ne hkk]; have hk' := hK k'; rw [isQueryBoundP_query_bind_iff] at hk'
    have hkFalse : isGameKind game k'.val (.inr kq) = false := by
      simp only [isGameKind, decide_eq_false_iff_not]; exact fun hEq => hkk (Fin.ext hEq.symm)
    simpa only [hkFalse, Bool.false_eq_true, ↓reduceIte] using hk'.2 resp

private theorem restrictHonest_inr_bind_congr {ι : Type} {W : OracleSpec ι}
    {H : (q : W.Domain) → W.Range q → Prop} {α : Type} (q : W.Domain)
    {k₁ k₂ : W.Range q → OracleComp (unifSpec + W) α}
    (hk : ∀ a, H q a → simulateQ (restrictHonest H) (k₁ a) = simulateQ (restrictHonest H) (k₂ a)) :
    simulateQ (restrictHonest H) ((query (spec := unifSpec + W) (.inr q) : OracleComp _ _) >>= k₁) =
      simulateQ (restrictHonest H) ((query (spec := unifSpec + W) (.inr q) : OracleComp _ _) >>= k₂) := by
  rw [simulateQ_bind, simulateQ_bind, simulateQ_oq]; dsimp only [restrictHonest]
  rw [bind_map_left, bind_map_left]; exact bind_congr fun s => hk s.1 s.2

/-- Per-query `ansA` honest-challenger congruence for `mprimEval1Hndl` under `eqOnAnsAt` on `B`. -/
theorem mprimEval1Hndl_honest_congr_adv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {S : Setup} {ιC ιT : Type}
    {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In Out : Type} (MP : ModelPrimBundle ℓ Pt)
    {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    (hPrimHon : ∀ pq a, a ∈ support (primImpl MP.P pq) → honestChal (.inl pq) a)
    (R : OracleRAMTransducer) (w n qFuel : ℕ) (counts : Fin 2 → ℕ)
    (ansA : (keyIndSpec S).Domain → ℕ)
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hKind : ws.game.kind = fun t => (keyIndQueryKind t).val)
    {honestIn : In → Prop}
    (hHonChain : HndlRAMHandleChainHonestResp ws R w RAMMacros.none 2 qFuel counts n ansA
      honestIn honestChal)
    {X_B Y_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansA) X_B Y_B)
    (hBnd : AdvGameBounded ws.game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y_B))
    {x : In} (hx : honestIn x) :
    simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
        (mprimEval1Hndl ℓ Pt R w ws X_B x qFuel) =
      simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
        (mprimEval1Hndl ℓ Pt R w ws Y_B x qFuel) := by
  have hKindLt : ∀ t : KeyIndQuery S, ws.game.kind t < 2 := fun t => by
    rw [hKind]; exact (keyIndQueryKind t).isLt
  let H_out := MPrimChalHonest ℓ Pt C ansC honestChal MP
  have hLoop : ∀ (oa₁ oa₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) ansA) oa₁ oa₂ →
      AdvGameBounded ws.game fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa₂) →
      HndlRAMHandleLoopHonestResp ws R w RAMMacros.none 2 n ansA honestChal fuel rem snap →
      simulateQ (restrictHonest H_out)
          (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
            ws.game ws.cAOut oa₁ fuel snap) =
        simulateQ (restrictHonest H_out)
          (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
            ws.game ws.cAOut oa₂ fuel snap) := by
    intro oa₁; induction oa₁ with
    | pure _ => intro _ _ _ _ hEq _ _; have h := eqOnAnsAt_pure_left hEq; subst h; rfl
    | queryBind q k₁ ih =>
      intro oa₂ fuel rem snap hEq hB hHR; rcases q with u | (mpq | kq)
      · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
        change simulateQ (restrictHonest H_out) ((query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inl u) : OracleComp _ _) >>= _) =
          simulateQ (restrictHonest H_out) ((query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inl u) : OracleComp _ _) >>= _)
        rw [simulateQ_bind, simulateQ_bind]
        exact bind_congr fun v => ih v (k₂ v) fuel rem snap (hk v) (advGameBounded_step_inl hB v) hHR
      · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
        refine restrictHonest_inr_bind_congr (Sum.inl mpq) fun a ha => ?_
        exact ih a (k₂ a) fuel rem snap
          (hk a ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq a).2
            (mprimAnsHonest_shortAnsAt mpq a ha)))
          (advGameBounded_step_mprimAnsHonest hB ha) hHR
      · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
        cases fuel with
        | zero => rfl
        | succ fuel' =>
          obtain ⟨_, hkPos, hFitQ, hBNext⟩ := advGameBounded_step_game hKindLt hB
          change simulateQ (restrictHonest H_out) (simulateQ (embedChalHndl ℓ Pt C) _ >>= _) =
            simulateQ (restrictHonest H_out) (simulateQ (embedChalHndl ℓ Pt C) _ >>= _)
          rw [simulateQ_bind, simulateQ_bind]
          refine bind_congr_of_forall_mem_support _ fun p hMem => ?_
          obtain ⟨hCanR, hLenR, hHR'⟩ :=
            hHR kq ⟨ws.game.kind kq, hKindLt kq⟩ rfl hkPos (by rwa [hGameEnc]) p
              (support_embedChalHndl_restrictHonest hPrimHon _ hMem)
          have hSh : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ) ansA) (.inr kq) (ws.game.decR kq p.1) := by
            rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff, ← hCanR]; exact hLenR
          exact ih _ _ fuel' _ p.2 (hk _ hSh) (hBNext _) hHR'
  unfold mprimEval1Hndl; simp only [simulateQ_bind]
  refine bind_congr_of_forall_mem_support _ fun ⟨_, snap₀⟩ hMem0 => ?_
  rw [hLoop X_B Y_B qFuel counts snap₀ hEqB hBnd
    (hHonChain x hx _ (support_embedChalHndl_restrictHonest hPrimHon _ hMem0))]

private theorem sampleKemKeyGen_pk_len_local {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {kp : Bytes × Bytes}
    (hkp : kp ∈ support (sampleKemKeyGen P)) : kp.1.length = kyberPkLen := by
  unfold sampleKemKeyGen at hkp
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hkp
  obtain ⟨r, _, hEq⟩ := hkp
  have h1 : kp.1 = (P.kemKeyGen r).1 := congrArg Prod.fst hEq
  rw [h1]
  exact (hP.kemKeyGen_valid r).1

private theorem kemCcaIn_honest_len_le_local {pk ct ss : Bytes}
    (hPk : pk.length = kyberPkLen) (hCt : ct.length = kyberCtLen) (hSs : ss.length = 32) :
    (BitCodec.encode (pk, ct, ss)).length ≤ ramWireMin := by
  rw [encode_prod_len, encode_prod_len]
  dsimp only
  rw [encode_bytes_len, encode_bytes_len, encode_bytes_len, hPk, hCt, hSs]
  unfold kyberPkLen kyberCtLen ramWireMin
  decide

private theorem sampleDRKey96_lens_local {dk : DRKey} (hdk : dk ∈ support sampleDRKey96) :
    dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 := by
  unfold sampleDRKey96 at hdk
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hdk
  obtain ⟨rk, hrk, ck, hck, pq, hpq, rfl⟩ := hdk
  exact ⟨sampleBytes32_len hrk, sampleBytes32_len hck, sampleBytes32_len hpq⟩

/-- **End-to-end `KemIndCca` advantage bridge for `mprimEval1Hndl`.** -/
theorem kemIndCca_adv_le_of_mprimEval1Hndl (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {b : QueryBudget} {w n nIO q_dec q_prim : ℕ}
    (hnIO : ramWireMin ≤ nIO)
    {ansA : (keyIndSpec S).Domain → ℕ}
    (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : AllQueriesFit n B.1.run)
    {X_B g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansA) X_B g_B)
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    {R_cca : OracleRAMTransducer}
    (hRes : HndlRes1 S b w n ansA nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget KemCcaInHonest KemCcaAnsHonest kemCcaChalPreds ![q_dec, q_prim]
      (hndlKemCcaWire (keyIndGame S)) R_cca (KeyIndAdvOK S b))
    {g_nat : (Bytes × Bytes × Bytes) → OracleComp (unifSpec + (MPrimGA ℓ Pt + kemCcaSpec)) Bool}
    {ccaNat : KemIndCcaAdv}
    (hRunNat : ∀ pk ct ss : Bytes, (BitCodec.encode (pk, ct, ss)).length ≤ ramWireMin →
      ccaNat.run pk ct ss = simulateQ (routeMPrimToKemCca ℓ Pt MP.sP) (g_nat (pk, ct, ss)))
    (hObs : ∀ x : Bytes × Bytes × Bytes, KemCcaInHonest x → (BitCodec.encode x).length ≤ ramWireMin →
      simulateQ (restrictHonest (MPrimKemCcaHonest ℓ Pt MP)) (g_nat x) =
        simulateQ (restrictHonest (MPrimKemCcaHonest ℓ Pt MP))
          (mprimEval1Hndl ℓ Pt R_cca w (hndlKemCcaWire (keyIndGame S)) X_B x b.q_total)) :
    KemIndCca MP.P (kemCcaAdvOf w R_cca (keyIndGame S) B.1.run b.q_total q_dec q_prim) ≤
      KemIndCca MP.P ccaNat := by
  have hAdvBnd := keyIndBoundedAdv_advGameBounded B hFitB
  have hAdvBndG : AdvGameBounded (hndlKemCcaWire (keyIndGame S)).game b.q_total
      (keyIndKindCounts b) n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by
    rw [← hSimB]; exact hAdvBnd
  suffices hExp : kemIndCcaExp MP.P
      (kemCcaAdvOf w R_cca (keyIndGame S) B.1.run b.q_total q_dec q_prim) =
      kemIndCcaExp MP.P ccaNat by
    unfold KemIndCca; rw [hExp]
  unfold kemIndCcaExp
  refine bind_congr_of_forall_mem_support _ fun bBit _ =>
    bind_congr_of_forall_mem_support _ fun kp hkp =>
    bind_congr_of_forall_mem_support _ fun r _ => ?_
  rcases hEnc : MP.P.kemEncaps kp.1 r with _ | ⟨ss0, ctStar⟩
  · rfl
  · dsimp only
    refine bind_congr_of_forall_mem_support _ fun ss1 hss1 => ?_
    have hPkLen : kp.1.length = kyberPkLen := sampleKemKeyGen_pk_len_local hP hkp
    have hEncLen := hP.kemEncaps_len kp.1 r ss0 ctStar hEnc
    have hSs1Len : ss1.length = 32 := sampleBytes32_len hss1
    let ssStar := if bBit then ss0 else ss1
    have hSsLen : ssStar.length = 32 := by
      dsimp only [ssStar]; cases bBit <;> [exact hSs1Len; exact hEncLen.1]
    have hHonIn : KemCcaInHonest (kp.1, ctStar, ssStar) := ⟨hPkLen, hEncLen.2, hSsLen⟩
    have hFitIn : (BitCodec.encode (kp.1, ctStar, ssStar)).length ≤ ramWireMin :=
      kemCcaIn_honest_len_le_local hPkLen hEncLen.2 hSsLen
    let decImpl : QueryImpl kemCcaSpec ProbComp := QueryImpl.mk fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (MP.P.kemDecaps kp.2 ct)
    have hDecHon : ∀ (cq : kemCcaSpec.Domain) a, a ∈ support (decImpl cq) →
        KemCcaAnsHonest (.inr cq) a ∧ ShortAnsAt kemCcaSpec kemCcaAnsBudget cq a := by
      intro cq a ha
      rcases cq with ⟨ct⟩
      dsimp only [decImpl] at ha
      split_ifs at ha with hRej
      · simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha
        refine ⟨trivial, ?_⟩
        rw [shortAnsAt_sigmaCodec_iff]
        change (BitCodec.encode (none : Option Bytes)).length ≤ 2 ^ 17
        rw [encode_option_none_len]; decide
      · simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha
        rcases hDec : MP.P.kemDecaps kp.2 ct with _ | ss
        · refine ⟨by simp [KemCcaAnsHonest], ?_⟩
          rw [shortAnsAt_sigmaCodec_iff]
          change (BitCodec.encode (none : Option Bytes)).length ≤ 2 ^ 17
          rw [encode_option_none_len]; decide
        · have hLenSs := hP.kemDecaps_len kp.2 ct ss hDec
          refine ⟨by simp [KemCcaAnsHonest, hLenSs], ?_⟩
          rw [shortAnsAt_sigmaCodec_iff]
          change (BitCodec.encode (some ss)).length ≤ 2 ^ 17
          rw [encode_option_some_len, encode_bytes_len, hLenSs]; decide
    have hHonOrig : ∀ (q : (primSpec + kemCcaSpec).Domain) a, a ∈ support ((primImpl MP.P + decImpl) q) →
        ShortAnsAt (primSpec + kemCcaSpec) (ansBudgetSum primAnsBudget kemCcaAnsBudget) q a := by
      intro q a ha
      rcases q with q₁ | cq
      · exact (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt hP hSpqr q₁ a ha)
      · exact (shortAnsAt_sum_inr_iff ..).2 (hDecHon cq a ha).2
    have hHonMP : ∀ (q : (MPrimGA ℓ Pt + kemCcaSpec).Domain) a,
        a ∈ support ((mprimProbImpl ℓ Pt MP + decImpl) q) → MPrimKemCcaHonest ℓ Pt MP q a := by
      intro q a ha
      rcases q with mpq | cq
      · exact mprimAnsHonest_of_mprimProbImpl hPt hP hSpqr mpq a ha
      · exact hDecHon cq a ha
    have hHonTot := (hObs (kp.1, ctStar, ssStar) hHonIn hFitIn).trans
      (mprimEval1Hndl_honest_congr_adv MP (fun _ _ ha => ⟨MP.P, hP, hSpqr, ha⟩)
        R_cca w n b.q_total (keyIndKindCounts b) ansA (hndlKemCcaWire (keyIndGame S)) rfl rfl
        hRes.honestResp hEqB hAdvBndG hHonIn)
    have hSplitEq : ((QueryImpl.mk (spec := unifSpec) fun u0 => primBaseImpl MP.P (.inl u0)) +
          ((QueryImpl.mk (spec := primSpec) fun q₁ => primBaseImpl MP.P (.inr q₁)) + decImpl)) =
        (QueryImpl.ofLift unifSpec ProbComp + (primImpl MP.P + decImpl)) := by
      apply QueryImpl.ext; intro q; rcases q with _ | (_ | _) <;> rfl
    refine congrArg (· >>= _) ?_
    rw [hRunNat kp.1 ctStar ssStar hFitIn]
    dsimp only [kemCcaAdvOf, OracleRAMTransducer.eval]
    rw [show (hndlKemCcaWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec kemCcaSpec from
      unifAssocBridge_toQueryImpl _ _]
    unfold capQ₀
    rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, hSplitEq]
    rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ hHonOrig _ fun j => by
      have hQ0 := hRes.queryCaps (kp.1, ctStar, ssStar) hHonIn (hFitIn.trans hnIO) B.1.run hAdvBnd B.2 j
      rw [pqChalAnsBudget_eq_kemCca] at hQ0
      exact isQueryBoundP_mono_pred _ (fun t ht => by
        fin_cases j <;> (rcases t with _ | (_ | _) <;>
          simp [assocDom, isPrimQuery, liftChalPred, kemCcaChalPreds] at ht ⊢)) hQ0]
    rw [← hSplitEq, ← simulateQ_routeUnifAssoc_split]; conv_lhs => rw [hSimB]
    rw [← simulateQ_stateless_routeMPrimToChal_mprimEval1Hndl MP decImpl R_cca w
          (hndlKemCcaWire (keyIndGame S)) g_B (kp.1, ctStar, ssStar) b.q_total,
        simulateQ_stateless_routeMPrimToChal MP decImpl _,
        simulateQ_stateless_routeMPrimToChal MP decImpl (g_nat (kp.1, ctStar, ssStar))]
    exact simulateQ_stateless_eq_of_honest (mprimProbImpl ℓ Pt MP + decImpl) hHonMP hHonTot.symm

/-- **End-to-end `HkdfPrf` advantage bridge for `mprimEval1Hndl`.** -/
theorem hkdfPrf_adv_le_of_mprimEval1Hndl (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {b : QueryBudget} {w n nIO q_prf q_prim : ℕ}
    {ansA : (keyIndSpec S).Domain → ℕ}
    (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : AllQueriesFit n B.1.run)
    {X_B g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansA) X_B g_B)
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    {R_prf : OracleRAMTransducer}
    (hRes : HndlRes1 S b w n ansA nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget (fun _ => True) HkdfPrfAnsHonest hkdfPrfChalPreds ![q_prf, q_prim]
      (hndlHkdfPrfWire (keyIndGame S)) R_prf (KeyIndAdvOK S b))
    {g_nat : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + hkdfPrfSpec)) Bool}
    {prfNat : HkdfPrfAdv}
    (hRunNat : prfNat.run = simulateQ (routeMPrimToHkdfPrf ℓ Pt MP.sP) (g_nat ()))
    (hObs : simulateQ (restrictHonest (MPrimHkdfPrfHonest ℓ Pt MP)) (g_nat ()) =
      simulateQ (restrictHonest (MPrimHkdfPrfHonest ℓ Pt MP))
        (mprimEval1Hndl ℓ Pt R_prf w (hndlHkdfPrfWire (keyIndGame S)) X_B () b.q_total)) :
    HkdfPrf MP.P (hkdfPrfAdvOf w R_prf (keyIndGame S) B.1.run b.q_total q_prf q_prim) ≤
      HkdfPrf MP.P prfNat := by
  have hAdvBnd := keyIndBoundedAdv_advGameBounded B hFitB
  have hAdvBndG : AdvGameBounded (hndlHkdfPrfWire (keyIndGame S)).game b.q_total
      (keyIndKindCounts b) n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by
    rw [← hSimB]; exact hAdvBnd
  suffices hExp : hkdfPrfExp MP.P
      (hkdfPrfAdvOf w R_prf (keyIndGame S) B.1.run b.q_total q_prf q_prim) =
      hkdfPrfExp MP.P prfNat by
    unfold HkdfPrf; rw [hExp]
  unfold hkdfPrfExp
  refine bind_congr_of_forall_mem_support _ fun bBit _ =>
    bind_congr_of_forall_mem_support _ fun ss _ => ?_
  let P_dk : DRKey → Prop := fun dk =>
    dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32
  let implPrf : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    QueryImpl.mk fun q => do
      if bBit then
        return MP.P.hkdfDerive96 (q.buildIkm ss)
      else
        let cache ← get
        match cache.find? (fun (q', _) => q' == q) with
        | some (_, dk) => return dk
        | none =>
          let dk ← liftM sampleDRKey96
          set ((q, dk) :: cache)
          return dk
  let chalOrig : QueryImpl (primSpec + hkdfPrfSpec)
      (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    (QueryImpl.mk (spec := primSpec) fun q₁ => ((primBaseImpl MP.P).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp)) (.inr q₁)) +
      implPrf
  let mpLift : QueryImpl (MPrimGA ℓ Pt) (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    (mprimProbImpl ℓ Pt MP).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp)
  have hPrfStep : ∀ (s : List (HkdfPrfQuery × DRKey)), (∀ e ∈ s, P_dk e.2) →
      ∀ (cq : hkdfPrfSpec.Domain) out, out ∈ support ((implPrf cq).run s) →
        (HkdfPrfAnsHonest (.inr cq) out.1 ∧ ShortAnsAt hkdfPrfSpec hkdfPrfAnsBudget cq out.1) ∧
        (∀ e ∈ out.2, P_dk e.2) := by
    intro s hs cq out hout
    have hV_s : P_dk out.1 ∧ ∀ e ∈ out.2, P_dk e.2 := by
      dsimp only [implPrf] at hout
      cases bBit
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          pure_bind] at hout
        cases hF : s.find? (fun (q', _) => q' == cq) with
        | some p =>
          rw [hF] at hout
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
          subst hout
          exact ⟨hs p (List.mem_of_find?_eq_some hF), hs⟩
        | none =>
          rw [hF] at hout
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
            mem_support_bind_iff, mem_support_pure_iff] at hout
          obtain ⟨⟨dk, s'⟩, hdk, _, hEq⟩ := hout
          change (dk, s') ∈ support (sampleDRKey96 >>= fun a => pure (a, s)) at hdk
          simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hdk
          obtain ⟨dk', hdk', rfl, rfl⟩ := hdk
          rcases out with ⟨o1, o2⟩
          rcases hEq with ⟨rfl, hEq⟩
          injection hEq with h1 h2; subst h1; subst h2
          have hLens := sampleDRKey96_lens_local hdk'
          exact ⟨hLens, fun e he => by
            rcases List.mem_cons.1 he with rfl | he'
            · exact hLens
            · exact hs e he'⟩
      · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact ⟨hkdfDerive96_byte_lens hP (cq.buildIkm ss), hs⟩
    refine ⟨⟨hV_s.1, ?_⟩, hV_s.2⟩
    unfold ShortAnsAt
    let dk : DRKey := out.1
    change (BitCodec.encode cq ++ BitCodec.encode dk).length ≤ (BitCodec.encode cq).length + 2 ^ 17
    rw [List.length_append, encode_drKey_len_of_32 hV_s.1]
    exact Nat.add_le_add_left (by decide) _
  have hHonOrig : ∀ (s : List (HkdfPrfQuery × DRKey)), (∀ e ∈ s, P_dk e.2) →
      ∀ (q : (primSpec + hkdfPrfSpec).Domain) out, out ∈ support ((chalOrig q).run s) →
        ShortAnsAt (primSpec + hkdfPrfSpec) (ansBudgetSum primAnsBudget hkdfPrfAnsBudget) q out.1 ∧
        (∀ e ∈ out.2, P_dk e.2) := by
    intro s hs q out hout
    rcases q with q₁ | cq
    · obtain ⟨ha, hsEq⟩ := primBaseImpl_liftTarget_inr_mem hout; rw [hsEq]
      exact ⟨(shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt hP hSpqr q₁ out.1 ha), hs⟩
    · obtain ⟨h1, h2⟩ := hPrfStep s hs cq out hout
      exact ⟨(shortAnsAt_sum_inr_iff ..).2 h1.2, h2⟩
  have hHonMP : ∀ (s : List (HkdfPrfQuery × DRKey)), (∀ e ∈ s, P_dk e.2) →
      ∀ (q : (MPrimGA ℓ Pt + hkdfPrfSpec).Domain) out, out ∈ support (((mpLift + implPrf) q).run s) →
        MPrimHkdfPrfHonest ℓ Pt MP q out.1 ∧ (∀ e ∈ out.2, P_dk e.2) := by
    intro s hs q out hout
    rcases q with mpq | cq
    · change out ∈ support ((StateT.lift (mprimProbImpl ℓ Pt MP mpq)).run s) at hout
      simp only [StateT.run_lift, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨a, ha, rfl⟩ := hout
      exact ⟨mprimAnsHonest_of_mprimProbImpl hPt hP hSpqr mpq a ha, hs⟩
    · exact hPrfStep s hs cq out hout
  have hHonTot := hObs.trans
    (mprimEval1Hndl_honest_congr_adv MP (fun _ _ ha => ⟨MP.P, hP, hSpqr, ha⟩)
      R_prf w n b.q_total (keyIndKindCounts b) ansA (hndlHkdfPrfWire (keyIndGame S)) rfl rfl
      hRes.honestResp hEqB hAdvBndG trivial)
  refine congrArg (· >>= _) ?_
  rw [hRunNat]; dsimp only [hkdfPrfAdvOf, OracleRAMTransducer.eval]
  rw [show (hndlHkdfPrfWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec hkdfPrfSpec from
    unifAssocBridge_toQueryImpl _ _]
  unfold capQ₀; rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split]
  have hLhsEq :
      (simulateQ
        ((QueryImpl.mk (spec := unifSpec) fun u => ((primBaseImpl MP.P).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp)) (.inl u)) +
          chalOrig)
        (MainSecurity.capQ (fun j t => ![fun q => q.isRight, isPrimQuery] j (assocDom t)) ![q_prf, q_prim]
          (fun t => Sum.casesOn t (fun _ => default) fun val => Sum.casesOn val (fun _ => default) fun _ => default)
          (R_prf.evalKernel w RAMMacros.none (hndlHkdfPrfWire (keyIndGame S)) (fun _ => B.1.run) () b.q_total))).run [] =
      (simulateQ
        ((QueryImpl.mk (spec := unifSpec) fun u => ((primBaseImpl MP.P).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp)) (.inl u)) +
          chalOrig)
        (R_prf.evalKernel w RAMMacros.none (hndlHkdfPrfWire (keyIndGame S)) (fun _ => B.1.run) () b.q_total)).run [] :=
    simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run MP.P)
      hHonOrig _ (fun j => by
        have hQ0 := hRes.queryCaps () trivial (Nat.zero_le _) B.1.run hAdvBnd B.2 j
        rw [pqChalAnsBudget_eq_hkdfPrf] at hQ0
        exact isQueryBoundP_mono_pred _ (fun t ht => by
          fin_cases j <;> (rcases t with _ | (_ | _) <;>
            simp [assocDom, isPrimQuery, liftChalPred, hkdfPrfChalPreds] at ht ⊢)) hQ0)
      [] (fun _ h => by simp at h)
  refine hLhsEq.trans ?_
  rw [← simulateQ_routeUnifAssoc_split]; conv_lhs => rw [hSimB]
  rw [← simulateQ_stateful_routeMPrimToChal_mprimEval1Hndl MP implPrf R_prf w
        (hndlHkdfPrfWire (keyIndGame S)) g_B () b.q_total [],
      simulateQ_stateful_routeMPrimToChal MP implPrf _ []]
  refine (simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run MP.P) hHonMP
    hHonTot.symm [] (fun _ h => by simp at h)).trans ?_
  exact (simulateQ_stateful_routeMPrimToChal MP implPrf (g_nat ()) []).symm

end LiftedKernelAndBridges

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs
