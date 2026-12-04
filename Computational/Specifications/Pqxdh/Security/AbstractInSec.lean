/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Specifications.Pqxdh.Security.NativeCodecs
public import Computational.Specifications.Pqxdh.Security.BoundsNative
public import Computational.Specifications.Assumptions.KemCorrect
public import Computational.Specifications.Assumptions.KeyInd1KeyRo

/-!
# PQXDH Abstract Word-RAM Primitive Insecurities & Budgets (Layer 2)

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md` and
`Computational/Specifications/Pqxdh/Security/HeadlineClean.lean`.

Contains the DSL-free setup/wire bounds (`SetupFits32`, `ramWireMin`, `authWireMin`,
`SpqrOutBounded`), per-query answer budgets (`primAnsBudget`, `sigAndDdhAnsBudget`,
`prfMsgKeysAnsBudget`, `prfHmacAnsBudget`, `keyIndAnsBudget`), the 7 standalone PQXDH primitive
Word-RAM adversary classes and `InSec*` suprema, `pqxdhKeyIndInSecBoundδ`, and the split-aware
time/addressability/advice budgets (`pqxdhTimeH`, `pqxdhAddrBudget`, `pqxdhDescH`).
The retired legacy standalone `KeyInd` wrappers (`InSecKeyInd1KeyReal`, `KeyIndRoSoundAt`) and
monolithic Lemma 1 headline statements have been removed from `Computational/Specifications/`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security.Abstract

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.NativeCodecs

/-! ## 1. Setup & wire bounds, `SpqrOutBounded`, game sigma codecs, and per-query answer budgets -/

/-- Setup replication-count bound (`≤ 2 ^ 32` per slot type) ensuring every `Fin` index fits in a
32-bit counter on `RAMWordWindow`. -/
def SetupFits32 (S : Setup) : Prop :=
  S.N_id ≤ 2 ^ 32 ∧ S.N_recv ≤ 2 ^ 32 ∧ S.N_opk ≤ 2 ^ 32 ∧ S.N_no_opk ≤ 2 ^ 32 ∧
    S.N_send_opk ≤ 2 ^ 32 ∧ S.N_send_no_opk ≤ 2 ^ 32

/-- Smallest permitted wire-bit bound `n` (`2 ^ 16`) for `KeyInd` and fixed-size primitive challenges. -/
def ramWireMin : ℕ := 2 ^ 16

/-- Smallest permitted wire-bit bound `n` (`2 ^ 19`) for `Auth` (`PreKeyMsg` answers up to
`authMaxWireLen = 8192` bytes per blob). -/
def authWireMin : ℕ := 2 ^ 19

/-- **Unguarded SPQR initial-step output-length bound (`SpqrOutBounded P`):** `spqrInitSend` and
`spqrInitRecv` outputs grow at most linearly in their inputs plus `8128` / `8160` bytes (giving
`≤ 8192 = authMaxWireLen` bytes on `32`-byte keys/coins, satisfied by `modelPrims` at `0` and by
echo/ideal roundtrip witnesses). Needed because `WellFormedSpqr` constrains only `salt.length ≤ 32`,
while `primSpec` exposes `.spqrInitSend` and `.spqrInitRecv` in all 7 PQXDH primitive games. -/
def SpqrOutBounded (P : Primitives) : Prop :=
  (∀ k r stA salt? pqMsg,
    P.spqrInitSend k r = some (stA, salt?, pqMsg) →
    stA.length ≤ k.length + r.length + 8128 ∧ pqMsg.length ≤ k.length + r.length + 8128) ∧
  (∀ k m stB salt?,
    P.spqrInitRecv k m = some (stB, salt?) →
    stB.length ≤ k.length + m.length + 8160)

/-- Native query/answer sigma codec for `keyIndSpec S`. -/
@[reducible] instance instBitCodecKeyIndSigma (S : Setup) :
    BitCodec (Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q) :=
  instBitCodecSingleOracleSigma (Q := KeyIndQuery S) (R := KeyIndResponse)

/-- Native query/answer sigma codec for `authSpec S`. -/
@[reducible] instance instBitCodecAuthSigma (S : Setup) :
    BitCodec (Σ q : (authSpec S).Domain, (authSpec S).Range q) :=
  instBitCodecSingleOracleSigma (Q := AuthQuery S) (R := AuthResponse)

/-- Per-query answer-bit budget on `primSpec`: `2 * |encode q| + 2 ^ 18` on the 4 variable-length
operations (`spqrInitSend`, `spqrInitRecv`, `aeadEnc`, `aeadDec`) and `2 ^ 17` on all 15 fixed-size
operations. -/
def primAnsBudget (q : PrimQuery) : ℕ :=
  match q with
  | .spqrInitSend _ _ | .spqrInitRecv _ _ | .aeadEnc _ _ _ | .aeadDec _ _ _ =>
      2 * (BitCodec.encode q).length + 2 ^ 18
  | _ => 2 ^ 17

/-- Per-query answer-bit budget (`2 ^ 17`) on `sigAndDdhSpec`. -/
def sigAndDdhAnsBudget : (SigQuery ⊕ DdhQuery) → ℕ := fun _ => 2 ^ 17

/-- Per-query answer-bit budget (`2 ^ 17`) on `prfMsgKeysSpec`. -/
def prfMsgKeysAnsBudget : PrfMsgKeysQuery → ℕ := fun _ => 2 ^ 17

/-- Per-query answer-bit budget (`2 ^ 17`) on `prfHmacSpec`. -/
def prfHmacAnsBudget : PrfHmacQuery → ℕ := fun _ => 2 ^ 17

/-- Per-query answer-bit budget (`2 ^ 17`) on `keyIndSpec S` (when `keyIndSpec S` is queried in
multi-session composition). -/
def keyIndAnsBudget (S : Setup) : KeyIndQuery S → ℕ := fun _ => 2 ^ 17

/-! ## 2. Native word-RAM classes & `InSec*` functions for the 7 PQXDH primitive games -/

/-- `GapSigEufCmaAdv` runs in native word-RAM time `T` and description `D` (`n_in = ramWireMin`). -/
def GapSigNativeRAMWithin (w T D : ℕ) (A : GapSigEufCmaAdv) : Prop :=
  ∃ g : Bytes → OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) (Bytes × Bytes),
    TargetRAMWithin (primSpec + sigAndDdhSpec) w ramWireMin
      (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) T (A.q_sig + A.q_ddh + A.q_prim) D g ∧
    ∀ pk : Bytes, (BitCodec.encode pk).length ≤ ramWireMin →
      A.run pk = simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g pk)

/-- `GapDhWithSignAdv` runs in native word-RAM time `T` and description `D` (`n_in = ramWireMin`). -/
def GapDhNativeRAMWithin (w T D : ℕ) (A : GapDhWithSignAdv) : Prop :=
  ∃ g : (Bytes × Bytes) → OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) Bytes,
    TargetRAMWithin (primSpec + sigAndDdhSpec) w ramWireMin
      (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) T (A.q_ddh + A.q_sig + A.q_prim) D g ∧
    ∀ U V : Bytes, (BitCodec.encode (U, V)).length ≤ ramWireMin →
      A.run U V = simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g (U, V))

/-- Two-stage `KemShCrAdv` runs in combined native word-RAM time `T` and description `D`
(`n_in₁ = n_in₂ = ramWireMin`). -/
def KemShCrNativeRAMWithin (w T D : ℕ) (A : KemShCrAdv) : Prop :=
  ∃ (chooseW : (Bytes × Bytes) → OracleComp (unifSpec + primSpec) (Bytes × A.State))
    (findW : A.State → (Bytes × Bytes) → OracleComp (unifSpec + primSpec) Bytes),
    TargetRAMWithin2 primSpec w ramWireMin ramWireMin primAnsBudget T A.q_prim D chooseW findW ∧
    (∀ pk sk : Bytes, (BitCodec.encode (pk, sk)).length ≤ ramWireMin →
      A.choosePk pk sk = chooseW (pk, sk)) ∧
    ∀ (st : A.State) (ss ct : Bytes), (BitCodec.encode (ss, ct)).length ≤ ramWireMin →
      A.findCollision st ss ct = findW st (ss, ct)

/-- `PrfCkAdv` runs in native word-RAM time `T` and description `D` (`n_in = ramWireMin`). -/
def PrfCkNativeRAMWithin (w T D : ℕ) (A : PrfCkAdv) : Prop :=
  ∃ g : (Bytes × Bytes) → OracleComp (unifSpec + primSpec) Bool,
    TargetRAMWithin primSpec w ramWireMin primAnsBudget T A.q_prim D g ∧
    ∀ mkSeed ck : Bytes, (BitCodec.encode (mkSeed, ck)).length ≤ ramWireMin →
      A.dist mkSeed ck = g (mkSeed, ck)

/-- `PrfMsgKeysAdv` runs in native word-RAM time `T` and description `D` (`n_in = 0`). -/
def PrfMsgKeysNativeRAMWithin (w T D : ℕ) (A : PrfMsgKeysAdv) : Prop :=
  ∃ g : Unit → OracleComp (unifSpec + (primSpec + prfMsgKeysSpec)) Bool,
    TargetRAMWithin (primSpec + prfMsgKeysSpec) w 0
      (ansBudgetSum primAnsBudget prfMsgKeysAnsBudget) T (A.q_prf + A.q_prim) D g ∧
    A.run = simulateQ (routeUnifAssoc primSpec prfMsgKeysSpec) (g ())

/-- Two-stage `AeadIndCpaAdv` runs in combined native word-RAM time `T` and description `D`
(`n_in₁ = 0`, `n_in₂ = n + 2 ^ 16` covering challenge ciphertexts of plaintexts `(m₀, m₁)` with
`9 * m₀.length ≤ n` and `9 * m₁.length ≤ n`: under `CryptoWellFormedPrimitivesδ P`, `ct` has at most
`m_b.length + 24` bytes, so `(BitCodec.encode (some ct)).length ≤ n + 218 ≤ n + 2 ^ 16`, whereas
the `Auth` AEAD reduction forwards `(m₀, m₁)` from an `n`-bit `sendOPK`/`sendNoOPK` query). -/
def AeadCpaNativeRAMWithin (w n T D : ℕ) (A : AeadIndCpaAdv) : Prop :=
  (∀ x ∈ support A.choose, 9 * x.2.1.length ≤ n ∧ 9 * x.2.2.1.length ≤ n) ∧
  ∃ (chooseW : Unit → OracleComp (unifSpec + primSpec) ((Bytes × Bytes × Bytes) × A.State))
    (distW : A.State → Option Bytes → OracleComp (unifSpec + primSpec) Bool),
    TargetRAMWithin2 primSpec w 0 (n + 2 ^ 16) primAnsBudget T A.q_prim D chooseW distW ∧
    (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> A.choose = chooseW () ∧
    ∀ (st : A.State) (c? : Option Bytes), (BitCodec.encode c?).length ≤ n + 2 ^ 16 →
      A.dist st c? = distW st c?

/-- `PrfHmacAdv` runs in native word-RAM time `T` and description `D` (`n_in = 0`). -/
def PrfHmacNativeRAMWithin (w T D : ℕ) (A : PrfHmacAdv) : Prop :=
  ∃ g : Unit → OracleComp (unifSpec + (primSpec + prfHmacSpec)) Bool,
    TargetRAMWithin (primSpec + prfHmacSpec) w 0
      (ansBudgetSum primAnsBudget prfHmacAnsBudget) T (A.q_prf + A.q_prim) D g ∧
    A.run = simulateQ (routeUnifAssoc primSpec prfHmacSpec) (g ())

/-- XEdDSA `GapSigEufCma` insecurity over `(T, D, q_sig, q_ddh, q_prim)`-bounded word-RAM adversaries. -/
noncomputable def InSecGapSig (P : Primitives) (w T D q_sig q_ddh q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : GapSigEufCmaAdv)
    (_ : A.Bounded ∧ A.q_sig ≤ q_sig ∧ A.q_ddh ≤ q_ddh ∧ A.q_prim ≤ q_prim)
    (_ : GapSigNativeRAMWithin w T D A),
    GapSigEufCma P P.isValidDhTriple A

/-- X25519 `GapDhWithSign` insecurity over `(T, D, q_ddh, q_sig, q_prim)`-bounded word-RAM adversaries. -/
noncomputable def InSecGapDh (P : Primitives) (w T D q_ddh q_sig q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : GapDhWithSignAdv)
    (_ : A.Bounded ∧ A.q_ddh ≤ q_ddh ∧ A.q_sig ≤ q_sig ∧ A.q_prim ≤ q_prim)
    (_ : GapDhNativeRAMWithin w T D A),
    GapDhWithSign P P.isValidDhTriple P.pow8 A

/-- Kyber-1024 `KemShCr` insecurity over `(T, D, q_prim)`-bounded 2-stage word-RAM adversaries. -/
noncomputable def InSecKemShCr (P : Primitives) (w T D q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : KemShCrAdv) (_ : A.Bounded ∧ A.q_prim ≤ q_prim) (_ : KemShCrNativeRAMWithin w T D A),
    KemShCr P A

/-- `PrfChainKey` insecurity over `(T, D, q_prim)`-bounded word-RAM adversaries. -/
noncomputable def InSecPrfCk (P : Primitives) (w T D q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : PrfCkAdv) (_ : A.Bounded ∧ A.q_prim ≤ q_prim) (_ : PrfCkNativeRAMWithin w T D A),
    PrfChainKey P A

/-- `PrfMsgKeys` insecurity over `(T, D, q_prf, q_prim)`-bounded word-RAM adversaries. -/
noncomputable def InSecPrfMsgKeys (P : Primitives) (w T D q_prf q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : PrfMsgKeysAdv) (_ : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (_ : PrfMsgKeysNativeRAMWithin w T D A),
    PrfMsgKeys P A

/-- `AeadIndCpa` insecurity over `(T, D, q_prim)`-bounded 2-stage word-RAM adversaries at `n`. -/
noncomputable def InSecAeadCpa (P : Primitives) (w n T D q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : AeadIndCpaAdv) (_ : A.Bounded ∧ A.q_prim ≤ q_prim) (_ : AeadCpaNativeRAMWithin w n T D A),
    AeadIndCpa P A

/-- `PrfHmac` insecurity over `(T, D, q_prf, q_prim)`-bounded word-RAM adversaries. -/
noncomputable def InSecPrfHmac (P : Primitives) (w T D q_prf q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : PrfHmacAdv) (_ : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (_ : PrfHmacNativeRAMWithin w T D A),
    PrfHmac P A

/-- `pqxdhKeyIndAdvantageBoundActiveδ` evaluated at `(InSecGapSig, InSecKemShCr, InSecGapDh)`.
Two-stage `InSecKemShCr` receives `2 * T` for the static `T₁ + T₂ ≤ 2 * T` per-stage split of
`TargetRAMWithin2` (`T₁ = T`, `T₂ = T`; `RAMWidthOK w (2 * T_H) n` holds under `16 * pqxdhAddrBudget`). -/
noncomputable def pqxdhKeyIndInSecBoundδ (S : Setup) (P : Primitives)
    (b : QueryBudget) (δ : ℝ≥0∞) (w T D : ℕ) : ℝ≥0∞ :=
  pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ
    (InSecGapSig P w T D (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b)
      (gdhPrimQueryBudget S b))
    (InSecKemShCr P w (2 * T) D (primQueryBudget S b))
    (InSecGapDh P w T D (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv)
      (gdhPrimQueryBudget S b))

/-! ## 4. Split-aware time budgets & parameterized advice budgets -/

/-- Advice budget (`2 ^ 27` bits = `16 MiB`, via `PqMFTightHeadline`) for the 3 macro-free
`KeyInd` reductions on `RAMWordWindow`. -/
def keyIndAdviceBudget : ℕ := 2 ^ 27

/-- Advice budget (`2 ^ 30` bits = `128 MiB`, via `PqMFTightHeadline`) for the 7 macro-free
`Auth` reductions on `RAMWordWindow`. -/
def authAdviceBudget : ℕ := 2 ^ 30

/-- **Split-aware PQXDH reduction time budget (`pqxdhTimeH`):** takes the minimum of the uniform
(`stepCostBudgetRAM`) and per-kind (`stepCostBudgetSplitRAM`, near-linear in `q_off`) step budgets,
scaling both `b.q_total` and `c` against I/O allowance `nIO`. -/
def pqxdhTimeH (S : Setup) (b : QueryBudget) (q_off T_A nIO : ℕ) : ℕ :=
  let c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off)
  T_A + 4 * ramTime c b.q_total nIO + linkOverhead b.q_total nIO + c * (nIO + 64)

/-- Split-aware data-memory addressability step budget (`pqxdhAddrBudget`), equal to
`pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO`: dominates both `pqxdhTimeH` at `b.q_ro`
(`KeyInd`/`Hndl`/`Hybrid`) and `pqxdhTimeH` at `b.q_ro + b.q_roRoot` (`Auth`) while staying
near-linear in offline random-oracle queries `b.q_ro` / `b.q_roRoot`. -/
def pqxdhAddrBudget (S : Setup) (b : QueryBudget) (T_A nIO : ℕ) : ℕ :=
  pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO

/-- PQXDH single-hop linked description budget (`ramLinkFactor * D_A + D_red + ramComposeD`),
accounting for return-index query-site stubbing in the call-free `OracleWordRAM` instruction set. -/
def pqxdhDescH (D_red D_A : ℕ) : ℕ :=
  ramLinkFactor * D_A + D_red + ramComposeD

end SignalPqxdh.Security.Abstract
