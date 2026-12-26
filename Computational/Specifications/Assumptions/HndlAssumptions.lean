/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.AbstractInSec

/-!
# Post-Quantum HNDL Standard-Model Primitive Assumptions and Handshake Game (`HndlAssumptions`)

**Trusted in part.** Standard-model (zero random oracle) post-quantum harvest-now-decrypt-later
(HNDL) cryptographic primitive games, native word-RAM insecurity suprema, and one-key real-HKDF
HNDL handshake game companion to `Assumptions.lean` and `Pqxdh/Security/HeadlineClean.lean`. The
22 `KemIndCca` and `HkdfPrf` definitions/instances (full list in
`Computational/docs/TRUSTED_BASE.md`) are unfolded by `libsignal_cli_pq_secure_post_quantum_hndl`
(Theorem 2c); the standalone `RootKdfPrf` and `KeyInd1KeyHndl` definitions and all theorems are
checked by Lean. Its import closure contains nothing from `Proofs/ReductionDsl/` (checked by
`scripts/check_dsl_free_closure.py`).

* **Kyber-1024 IND-CCA2 (`KemIndCca`, `InSecKemIndCca`):** single-challenge concrete IND-CCA2 game
  over `P.kemKeyGen`, `P.kemEncaps`, and `P.kemDecaps` with a decapsulation oracle rejecting the
  challenge ciphertext `ctStar` and non-`kyberCtLen` ciphertexts (`n_in = ramWireMin = 2 ^ 16`,
  accommodating `(pk, ctStar, ssStar)` in `28,515` bits; answer budget `2 ^ 17`).
* **Standard-model PQXDH handshake HKDF PRF (`HkdfPrf`, `InSecHkdfPrf`):** multi-query real-or-random
  PRF experiment for `P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)` keyed on the uniform
  32-byte KEM shared secret `ss` in the trailing IKM slot, with public adversary-chosen 32-byte
  X25519 outputs `(dh1, dh2, dh3 [, dh4])` and **zero random oracle**.
* **Standard-model Epoch-1 Root KDF PRF (`RootKdfPrf`, `InSecRootKdfPrf`):** multi-query
  real-or-random PRF experiment for `P.rootCreateChain rk dh` keyed on the uniform 32-byte root key
  `rk` (HKDF-SHA256 salt / HMAC key) with public adversary-chosen X25519 ratchet output `dh`.
* **1-Key Real-HKDF HNDL Handshake Game (`KeyInd1KeyHndl`, `InSecKeyInd1KeyHndl`):** runs
  single-scalar identities (`pqxdhKeyIndImpl1KeyReal`'s `.initPrin`) atop `pqxdhKeyIndImpl false`
  (`useRo = false`, real `P.hkdfDerive96`, `.roQuery` disabled, `.revealDhSecrets` **enabled**
  returning `(ikDhSks, spkSks, opkSks, ekSks)`), evaluating post-quantum freshness (`s.fresh &&
  s.pqspkHonest` on tested initiators and partnered-initiator freshness on tested responders).
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Hndl

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity
open SignalPqxdh SignalPqxdh.NativeCodecs SignalPqxdh.Security.Abstract

/-! ## 1. Standard-Model Kyber-1024 `KemIndCca` & `InSecKemIndCca` -/

/-- Decapsulation oracle query in the standard-model Kyber-1024 IND-CCA2 experiment. -/
inductive KemCcaQuery where
  | decaps (ct : Bytes)
  deriving DecidableEq, Repr

/-- Decapsulation oracle interface returning `Option Bytes` (32-byte shared secret on valid
non-challenge ciphertexts, `none` on rejection). -/
@[reducible] def kemCcaSpec : OracleSpec KemCcaQuery := fun _ => Option Bytes

/-- Adversary against single-challenge Kyber-1024 IND-CCA2 with explicit decapsulation (`q_dec`)
and primitive-oracle (`q_prim`) query budgets. Receives `(pk, ctStar, ssStar)`. -/
structure KemIndCcaAdv where
  run    : Bytes → Bytes → Bytes → OracleComp (PrimBaseSpec + kemCcaSpec) Bool
  q_dec  : Nat
  q_prim : Nat

/-- Every run of `A` respects its declared `q_dec` and `q_prim` query budgets. -/
def KemIndCcaAdv.Bounded (A : KemIndCcaAdv) : Prop :=
  (∀ pk ct ss, OracleComp.IsQueryBoundP (A.run pk ct ss) (fun q => q.isRight = true) A.q_dec) ∧
  (∀ pk ct ss, OracleComp.IsQueryBoundP (A.run pk ct ss) (fun q => isPrimQuery q = true) A.q_prim)

/-- Single-challenge Kyber-1024 IND-CCA2 experiment: samples `(pk, sk) ← sampleKemKeyGen P` and an
honest encapsulation `(ss0, ctStar) ← P.kemEncaps pk r` (returning a uniform coin if encapsulation
returns `none`), presents `(pk, ctStar, if b then ss0 else ss1)` to `A` alongside a decapsulation
oracle rejecting `ctStar` and ciphertexts of length `≠ kyberCtLen`, and checks `b' == b`. -/
def kemIndCcaExp (P : Primitives) (A : KemIndCcaAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (pk, sk) ← sampleKemKeyGen P
  let r ← sampleCoins32
  let some (ss0, ctStar) := P.kemEncaps pk r | do let coin ← $ᵗ Bool; return coin
  let ss1 ← sampleBytes32
  let ssStar := if b then ss0 else ss1
  let decImpl : QueryImpl kemCcaSpec ProbComp := QueryImpl.mk fun (.decaps ct) =>
    if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps sk ct)
  let b' ← simulateQ (primBaseImpl P + decImpl) (A.run pk ctStar ssStar)
  return (b' == b)

/-- IND-CCA2 distinguishing advantage (`boolBias`) of `A` against Kyber-1024. -/
noncomputable def KemIndCca (P : Primitives) (A : KemIndCcaAdv) : ℝ≥0∞ :=
  𝒟[kemIndCcaExp P A].boolBias

instance instBitCodecKemCcaQuery : BitCodec KemCcaQuery where
  encode | .decaps ct => enc ct
  decode bs := (dec Bytes bs).map fun (ct, r) => (.decaps ct, r)

instance instBitCodecKemCcaSigma :
    BitCodec (Σ q : kemCcaSpec.Domain, kemCcaSpec.Range q) :=
  @sigmaCodec _ kemCcaSpec _ (fun _ => inferInstanceAs (BitCodec (Option Bytes)))

/-- Per-query answer-bit budget (`2 ^ 17`) on `kemCcaSpec` (honest answers are `≤ 290` bits). -/
def kemCcaAnsBudget : KemCcaQuery → ℕ := fun _ => 2 ^ 17

/-- `KemIndCcaAdv` runs in native word-RAM time `T` and description `D` (`n_in = ramWireMin`). -/
def KemIndCcaNativeRAMWithin (w T D : ℕ) (A : KemIndCcaAdv) : Prop :=
  ∃ g : (Bytes × Bytes × Bytes) → OracleComp (unifSpec + (primSpec + kemCcaSpec)) Bool,
    TargetRAMWithin (primSpec + kemCcaSpec) w ramWireMin
      (ansBudgetSum primAnsBudget kemCcaAnsBudget) T (A.q_dec + A.q_prim) D g ∧
    ∀ pk ct ss : Bytes, (BitCodec.encode (pk, ct, ss)).length ≤ ramWireMin →
      A.run pk ct ss = simulateQ (routeUnifAssoc primSpec kemCcaSpec) (g (pk, ct, ss))

/-- Kyber-1024 `KemIndCca` insecurity over `(T, D, q_dec, q_prim)`-bounded native word-RAM
adversaries. -/
noncomputable def InSecKemIndCca (P : Primitives) (w T D q_dec q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : KemIndCcaAdv)
    (_ : A.Bounded ∧ A.q_dec ≤ q_dec ∧ A.q_prim ≤ q_prim)
    (_ : KemIndCcaNativeRAMWithin w T D A),
    KemIndCca P A

/-! ## 2. Standard-Model Handshake `HkdfPrf` (Keyed on KEM `ss`, Zero RO) & `InSecHkdfPrf` -/

/-- Evaluation query for the standard-model PQXDH handshake HKDF PRF (`HkdfPrf`), keyed by the
32-byte KEM shared secret `ss` in the trailing IKM slot of `buildSecrets`, with public
adversary-chosen 32-byte X25519 outputs `(dh1, dh2, dh3)` (no-OPK mode, 160-byte IKM) or
`(dh1, dh2, dh3, dh4)` (with-OPK mode, 192-byte IKM). Fixed 32-byte DH vectors make `buildIkm`
strictly injective on queries, avoiding trivial concatenation-aliasing attacks. -/
inductive HkdfPrfQuery where
  | eval3 (dh1 dh2 dh3 : List.Vector UInt8 32)
  | eval4 (dh1 dh2 dh3 dh4 : List.Vector UInt8 32)
  deriving DecidableEq

/-- Assembles the concrete 160-byte (3-DH) or 192-byte (4-DH) `ikm` buffer passed to
`P.hkdfDerive96` from public DH query `q` and secret 32-byte KEM shared secret `ss`. -/
def HkdfPrfQuery.buildIkm (q : HkdfPrfQuery) (ss : Bytes) : Bytes :=
  match q with
  | .eval3 dh1 dh2 dh3 => buildSecrets dh1.toList dh2.toList dh3.toList none ss
  | .eval4 dh1 dh2 dh3 dh4 => buildSecrets dh1.toList dh2.toList dh3.toList (some dh4.toList) ss

/-- Oracle interface for `HkdfPrf` (96-byte `DRKey` outputs). -/
@[reducible] def hkdfPrfSpec : OracleSpec HkdfPrfQuery := fun _ => DRKey

/-- Distinguisher against standard-model `HkdfPrf` with `q_prf` PRF queries and `q_prim`
primitive-oracle queries. -/
structure HkdfPrfAdv where
  run    : OracleComp (PrimBaseSpec + hkdfPrfSpec) Bool
  q_prf  : Nat
  q_prim : Nat

/-- Query-budget compliance: at most `A.q_prf` PRF queries and `A.q_prim` primitive queries. -/
def HkdfPrfAdv.Bounded (A : HkdfPrfAdv) : Prop :=
  OracleComp.IsQueryBoundP A.run (fun q => q.isRight = true) A.q_prf ∧
  OracleComp.IsQueryBoundP A.run (fun q => isPrimQuery q = true) A.q_prim

/-- Real-or-random PRF experiment for `q ↦ P.hkdfDerive96 (q.buildIkm ss)` under a uniform 32-byte
KEM shared secret `ss` versus a lazy random function into uniform 96-byte `DRKey`s (zero random
oracle). -/
def hkdfPrfExp (P : Primitives) (A : HkdfPrfAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let ss ← sampleBytes32
  let impl : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    QueryImpl.mk fun q => do
      if b then
        return P.hkdfDerive96 (q.buildIkm ss)
      else
        let cache ← get
        match cache.find? (fun (q', _) => q' == q) with
        | some (_, dk) => return dk
        | none =>
          let dk ← liftM sampleDRKey96
          set ((q, dk) :: cache)
          return dk
  let fullImpl := (primBaseImpl P).liftTarget
      (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) + impl
  let (b', _) ← (simulateQ fullImpl A.run).run []
  return (b' == b)

/-- Standard-model PRF distinguishing advantage (`boolBias`) against `P.hkdfDerive96` keyed on the
32-byte KEM shared secret slot `ss`. -/
noncomputable def HkdfPrf (P : Primitives) (A : HkdfPrfAdv) : ℝ≥0∞ :=
  𝒟[hkdfPrfExp P A].boolBias

instance instBitCodecHkdfPrfQuery : BitCodec HkdfPrfQuery where
  encode
    | .eval3 d1 d2 d3 => enc (0 : Nat) ++ enc d1 ++ enc d2 ++ enc d3
    | .eval4 d1 d2 d3 d4 => enc (1 : Nat) ++ enc d1 ++ enc d2 ++ enc d3 ++ enc d4
  decode bs := do
    let (t, r) ← dec Nat bs
    match t with
    | 0 => do
        let (d1, r) ← dec (List.Vector UInt8 32) r
        let (d2, r) ← dec (List.Vector UInt8 32) r
        let (d3, r) ← dec (List.Vector UInt8 32) r
        some (.eval3 d1 d2 d3, r)
    | 1 => do
        let (d1, r) ← dec (List.Vector UInt8 32) r
        let (d2, r) ← dec (List.Vector UInt8 32) r
        let (d3, r) ← dec (List.Vector UInt8 32) r
        let (d4, r) ← dec (List.Vector UInt8 32) r
        some (.eval4 d1 d2 d3 d4, r)
    | _ => none

instance instBitCodecHkdfPrfSigma :
    BitCodec (Σ q : hkdfPrfSpec.Domain, hkdfPrfSpec.Range q) :=
  @sigmaCodec _ hkdfPrfSpec _ (fun _ => inferInstanceAs (BitCodec DRKey))

/-- Per-query answer-bit budget (`2 ^ 17`) on `hkdfPrfSpec` (honest `DRKey`s are `867` bits). -/
def hkdfPrfAnsBudget : HkdfPrfQuery → ℕ := fun _ => 2 ^ 17

/-- `HkdfPrfAdv` runs in native word-RAM time `T` and description `D` (`n_in = 0`). -/
def HkdfPrfNativeRAMWithin (w T D : ℕ) (A : HkdfPrfAdv) : Prop :=
  ∃ g : Unit → OracleComp (unifSpec + (primSpec + hkdfPrfSpec)) Bool,
    TargetRAMWithin (primSpec + hkdfPrfSpec) w 0
      (ansBudgetSum primAnsBudget hkdfPrfAnsBudget) T (A.q_prf + A.q_prim) D g ∧
    A.run = simulateQ (routeUnifAssoc primSpec hkdfPrfSpec) (g ())

/-- Standard-model `HkdfPrf` insecurity over `(T, D, q_prf, q_prim)`-bounded native word-RAM
adversaries. -/
noncomputable def InSecHkdfPrf (P : Primitives) (w T D q_prf q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : HkdfPrfAdv)
    (_ : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (_ : HkdfPrfNativeRAMWithin w T D A),
    HkdfPrf P A

/-! ## 3. Standard-Model Epoch-1 `RootKdfPrf` (Keyed on Root Key `rk`) & `InSecRootKdfPrf` -/

/-- Evaluation query for the standard-model Epoch-1 Root KDF PRF (`RootKdfPrf`), keyed by the
uniform 32-byte root key `rk` (the HKDF-SHA256 salt / HMAC key) on adversary-chosen X25519 ratchet
output `dh`. -/
inductive RootKdfPrfQuery where
  | eval (dh : Bytes)
  deriving DecidableEq, Repr

/-- Oracle interface for `RootKdfPrf` (`(rk1, ck1)` 64-byte pair outputs). -/
@[reducible] def rootKdfPrfSpec : OracleSpec RootKdfPrfQuery := fun _ => Bytes × Bytes

/-- Distinguisher against standard-model `RootKdfPrf` with `q_prf` PRF queries and `q_prim`
primitive-oracle queries. -/
structure RootKdfPrfAdv where
  run    : OracleComp (PrimBaseSpec + rootKdfPrfSpec) Bool
  q_prf  : Nat
  q_prim : Nat

/-- Query-budget compliance: at most `A.q_prf` PRF queries and `A.q_prim` primitive queries. -/
def RootKdfPrfAdv.Bounded (A : RootKdfPrfAdv) : Prop :=
  OracleComp.IsQueryBoundP A.run (fun q => q.isRight = true) A.q_prf ∧
  OracleComp.IsQueryBoundP A.run (fun q => isPrimQuery q = true) A.q_prim

/-- Real-or-random PRF experiment for `dh ↦ P.rootCreateChain rk dh` under a uniform 32-byte root
key `rk` versus a lazy random function into independent uniform 32-byte pairs `(rk1, ck1)`. -/
def rootKdfPrfExp (P : Primitives) (A : RootKdfPrfAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let rk ← sampleBytes32
  let impl : QueryImpl rootKdfPrfSpec (StateT (List (Bytes × (Bytes × Bytes))) ProbComp) :=
    QueryImpl.mk fun (.eval dh) => do
      if b then
        return P.rootCreateChain rk dh
      else
        let cache ← get
        match cache.find? (fun (d, _) => d == dh) with
        | some (_, out) => return out
        | none =>
          let rk1 ← liftM sampleBytes32
          let ck1 ← liftM sampleBytes32
          set ((dh, (rk1, ck1)) :: cache)
          return (rk1, ck1)
  let fullImpl := (primBaseImpl P).liftTarget
      (StateT (List (Bytes × (Bytes × Bytes))) ProbComp) + impl
  let (b', _) ← (simulateQ fullImpl A.run).run []
  return (b' == b)

/-- Standard-model PRF distinguishing advantage (`boolBias`) against `P.rootCreateChain rk ·`. -/
noncomputable def RootKdfPrf (P : Primitives) (A : RootKdfPrfAdv) : ℝ≥0∞ :=
  𝒟[rootKdfPrfExp P A].boolBias

instance instBitCodecRootKdfPrfQuery : BitCodec RootKdfPrfQuery where
  encode | .eval dh => enc dh
  decode bs := (dec Bytes bs).map fun (dh, r) => (.eval dh, r)

instance instBitCodecRootKdfPrfSigma :
    BitCodec (Σ q : rootKdfPrfSpec.Domain, rootKdfPrfSpec.Range q) :=
  @sigmaCodec _ rootKdfPrfSpec _ (fun _ => inferInstanceAs (BitCodec (Bytes × Bytes)))

/-- Per-query answer-bit budget (`2 ^ 17`) on `rootKdfPrfSpec` (honest pairs are `578` bits). -/
def rootKdfPrfAnsBudget : RootKdfPrfQuery → ℕ := fun _ => 2 ^ 17

/-- `RootKdfPrfAdv` runs in native word-RAM time `T` and description `D` (`n_in = 0`). -/
def RootKdfPrfNativeRAMWithin (w T D : ℕ) (A : RootKdfPrfAdv) : Prop :=
  ∃ g : Unit → OracleComp (unifSpec + (primSpec + rootKdfPrfSpec)) Bool,
    TargetRAMWithin (primSpec + rootKdfPrfSpec) w 0
      (ansBudgetSum primAnsBudget rootKdfPrfAnsBudget) T (A.q_prf + A.q_prim) D g ∧
    A.run = simulateQ (routeUnifAssoc primSpec rootKdfPrfSpec) (g ())

/-- Standard-model `RootKdfPrf` insecurity over `(T, D, q_prf, q_prim)`-bounded native word-RAM
adversaries. -/
noncomputable def InSecRootKdfPrf (P : Primitives) (w T D q_prf q_prim : ℕ) : ℝ≥0∞ :=
  ⨆ (A : RootKdfPrfAdv)
    (_ : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (_ : RootKdfPrfNativeRAMWithin w T D A),
    RootKdfPrf P A

/-! ## 4. 1-Key Real-HKDF HNDL Handshake Game (`KeyInd1KeyHndl`) & `InSecKeyInd1KeyHndl` -/

/-- Key-indistinguishability oracle with single-scalar X25519/XEdDSA identities, concrete
`P.hkdfDerive96` (`useRo = false`, zero random oracle), `.roQuery` disabled (`.noneResp`), and
`.revealDhSecrets` **enabled** returning `(ikDhSks, spkSks, opkSks, ekSks)`. Delegates `.initPrin`
to `pqxdhKeyIndImpl1KeyReal` and every other query to `pqxdhKeyIndImpl false S P` (mirroring
`pqxdhKeyIndImpl1KeyRo` at `useRo = false`). -/
def pqxdhKeyIndImpl1KeyHndl (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := QueryImpl.mk fun q =>
  match q with
  | .initPrin u => pqxdhKeyIndImpl1KeyReal S P (.initPrin u)
  | q => pqxdhKeyIndImpl false S P q

/-- One-key HNDL key-indistinguishability experiment over handshake oracle `ki`: runs `A` from
`KeyIndState.empty S secb` and returns a uniform coin if any tested session fails post-quantum HNDL
freshness (`useRo = false`, requiring `s.fresh && s.pqspkHonest` on tested initiators and
partnered-initiator HNDL freshness on tested responders), or `b' == secb` otherwise. -/
def pqxdhKeyInd1KeyHndlExpForHandshake (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (A : KeyIndAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  let allTestedClean :=
    finalSt.sessions.all (fun s =>
      !s.tested ||
        isKeyIndInitStillFresh P false finalSt.principals finalSt.spkBundles finalSt.respSessions s) &&
    finalSt.respSessions.all (fun r =>
      !r.tested ||
        isKeyIndRespStillFresh P false finalSt.principals finalSt.spkBundles finalSt.sessions r)
  if !allTestedClean then
    let coin ← $ᵗ Bool
    return coin
  else
    return (b' == secb)

/-- One-key real-HKDF HNDL key-indistinguishability experiment (`pqxdhKeyIndImpl1KeyHndl`). -/
def pqxdhKeyInd1KeyHndlExp (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  pqxdhKeyInd1KeyHndlExpForHandshake S P (pqxdhKeyIndImpl1KeyHndl S P) A

/-- Distinguishing advantage (`boolBias`) of `A` in the 1-key real-HKDF HNDL handshake game
`pqxdhKeyInd1KeyHndlExp`. -/
noncomputable def KeyInd1KeyHndl (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ≥0∞ :=
  𝒟[pqxdhKeyInd1KeyHndlExp S P A].boolBias

/-- Alias matching `KeyInd1KeyRealAdvantage` / `KeyInd1KeyRoAdvantage` naming. -/
noncomputable abbrev KeyInd1KeyHndlAdvantage (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ℝ≥0∞ :=
  KeyInd1KeyHndl S P A

/-- Answer-bit allowance for `.revealDhSecrets` in `KeyInd1KeyHndl`: covers `.dhSecretsResp`,
which returns at most `min (min b.q_on b.q_total) S.N_dh` 32-byte X25519 scalars
(`≤ 14 + 290 * n_dh` bits), plus fixed-size `KeyIndResponse` headroom. -/
def hndlKeyIndAnsBound (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  n + 290 * min (min b.q_on b.q_total) S.N_dh + 2 ^ 16

/-- Per-query answer-bit budget on `keyIndSpec S` in the HNDL handshake game:
* `.revealDhSecrets`: `hndlKeyIndAnsBound S b n` (scales with active X25519 scalar count),
* `.genSPK`, `.initiateOPK`, `.initiateNoOPK`: `2 ^ 15` (`32,768` bits = `512` words at `w = 64`;
  actual nominal Kyber-1024 bundles/headers are `≤ 17,000` bits),
* all other 10 queries (`.initPrin`, `.corruptIK`, `.genOPK`, `.acceptOPK`, `.acceptNoOPK`,
  `.testSession`, `.roQuery`, `.revealSessionKey`, `.registerKey`, `.revealSpkSk`): `2 ^ 10`
  (`1,024` bits = `16` words at `w = 64`; actual nominal answers are `≤ 880` bits). -/
def hndlKeyIndAnsBudget (S : Setup) (b : QueryBudget) (n : ℕ) : KeyIndQuery S → ℕ
  | .revealDhSecrets => hndlKeyIndAnsBound S b n
  | .genSPK _ _ | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => 2 ^ 15
  | _ => 2 ^ 10

/-- Per-query I/O bit allowance for HNDL `KeyInd` reductions (`hndlKeyIndAnsBound S b n + 2 ^ 18`). -/
def hndlKeyIndIOBound (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  hndlKeyIndAnsBound S b n + 2 ^ 18

/-- Decapsulation-oracle query budget for the `KemIndCca` hybrid reductions in HNDL `KeyInd`:
bounded by `min (min b.q_on b.q_total) S.N_recv_tot` (every `accept*` is an online query). -/
def hndlKemDecQueryBudget (S : Setup) (b : QueryBudget) : Nat :=
  min (min b.q_on b.q_total) S.N_recv_tot

/-- PRF-oracle query budget for the standard-model `HkdfPrf` hybrid reductions in HNDL `KeyInd`:
covers every active initiator and responder session (`min (min b.q_on b.q_total) S.N_sess_tot + 1`). -/
def hndlHkdfPrfQueryBudget (S : Setup) (b : QueryBudget) : Nat :=
  min (min b.q_on b.q_total) S.N_sess_tot + 1

/-- **Protocol-level 1-key real-HKDF HNDL handshake insecurity** (`InSecKeyInd1KeyHndl`): supremum
of `KeyInd1KeyHndl S P B` over the cost-bounded native word-RAM adversary class
`(w, n, ansBudget = hndlKeyIndAnsBudget S b n, T, D, b, addrBound = 4 * 2 ^ (w - 4))`, mirroring
`InSecKeyInd1KeyReal` for downstream composition and CLI theorems. -/
noncomputable def InSecKeyInd1KeyHndl (S : Setup) (P : Primitives)
    (w n T D : ℕ) (b : QueryBudget) : ℝ≥0∞ :=
  ⨆ (B : BoundedAdv (KeyIndAdversary S) b)
    (_ : GameAdvRAMWithinAt (keyIndSpec S) (4 * 2 ^ (w - 4)) w n (hndlKeyIndAnsBudget S b n)
      T b.q_total D B.1.run),
    KeyInd1KeyHndl S P B.1

end SignalPqxdh.Hndl
