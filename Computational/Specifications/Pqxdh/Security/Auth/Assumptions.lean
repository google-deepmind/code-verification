/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.Assumptions
public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import Computational.Specifications.Pqxdh.Bound
public import LibsignalBinary.Specifications.CryptoGames.AEAD.EffSalt

/-!
# PQXDH First-Message Key-Schedule and AEAD Assumptions

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Part 1 of `Pqxdh/Security/Auth/Game.lean`: `AeadIndCpa`, `PrfHmac`, `PrfChainKey`, `PrfMsgKeys`, and the first root-KDF oracle.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

open scoped ENNReal
open OracleComp OracleSpec ENNReal

/-! ## Key-schedule and AEAD assumptions -/

/-! ### First-message AEAD (`AeadIndCpa`) -/

/-- Two-stage adversary against one-time left-or-right IND-CPA of the first-message AEAD:
    `choose` outputs `(ad, m0, m1, st)` and `dist` guesses the challenge bit from `st` and the
    challenge ciphertext. -/
structure AeadIndCpaAdv where
  State  : Type := Bytes
  choose : OracleComp PrimBaseSpec (Bytes × Bytes × Bytes × State)
  dist   : State → Option Bytes → OracleComp PrimBaseSpec Bool
  /-- Primitive-oracle budget per stage. -/
  q_prim : Nat

/-- Query-budget compliance: `choose` and `dist` each make at most `A.q_prim` primitive queries. -/
def AeadIndCpaAdv.Bounded (A : AeadIndCpaAdv) : Prop :=
  OracleComp.IsQueryBoundP A.choose (fun q => isPrimQuery₀ q = true) A.q_prim ∧
  (∀ st c, OracleComp.IsQueryBoundP (A.dist st c) (fun q => isPrimQuery₀ q = true) A.q_prim)

/-- One-time left-or-right IND-CPA experiment under uniform 80-byte `MessageKeys`; returns a
    uniform coin if `m0.length ≠ m1.length`. -/
def aeadIndCpaExp (P : Primitives) (A : AeadIndCpaAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let mk ← sampleMessageKeys80
  let (ad, m0, m1, st) ← simulateQ (primBaseImpl P) A.choose
  if m0.length != m1.length then do let coin ← $ᵗ Bool; return coin
  let ct := P.aeadEnc mk ad (if b then m1 else m0)
  let b' ← simulateQ (primBaseImpl P) (A.dist st (some ct))
  return (b' == b)

/-- One-time left-or-right IND-CPA advantage against the first-message AEAD. -/
noncomputable def AeadIndCpa (P : Primitives) (A : AeadIndCpaAdv) : ℝ≥0∞ :=
  𝒟[aeadIndCpaExp P A].boolBias

/-! ### HMAC-SHA256 PRF (`PrfHmac`) -/

/-- Evaluation query for `PrfHmac`. -/
inductive PrfHmacQuery where
  | eval (msg : Bytes)
  deriving DecidableEq, Repr

/-- Oracle interface for `PrfHmac` (32-byte outputs). -/
@[reducible] def prfHmacSpec : OracleSpec PrfHmacQuery := fun _ => Bytes

/-- Distinguisher against the PRF security of `hmacSha256Ref P k ·`. -/
structure PrfHmacAdv where
  run    : OracleComp (PrimBaseSpec + prfHmacSpec) Bool
  q_prf  : Nat
  q_prim : Nat

/-- Query-budget compliance: at most `A.q_prf` PRF queries and `A.q_prim` primitive queries. -/
def PrfHmacAdv.Bounded (A : PrfHmacAdv) : Prop :=
  OracleComp.IsQueryBoundP A.run (fun q => q.isRight = true) A.q_prf ∧
  OracleComp.IsQueryBoundP A.run (fun q => isPrimQuery q = true) A.q_prim

/-- Real-or-random PRF experiment for `hmacSha256Ref P k ·` under a uniform 32-byte key `k` versus
    a lazy random function with 32-byte outputs. -/
def prfHmacExp (P : Primitives) (A : PrfHmacAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let k ← sampleBytes32
  let impl : QueryImpl prfHmacSpec (StateT (List (Bytes × Bytes)) ProbComp) :=
    QueryImpl.mk fun (.eval msg) => do
      if b then
        return hmacSha256Ref P k msg
      else
        let cache ← get
        match cache.find? (fun (m, _) => m == msg) with
        | some (_, t) => return t
        | none =>
          let t ← liftM sampleBytes32
          set ((msg, t) :: cache)
          return t
  let fullImpl := (primBaseImpl P).liftTarget (StateT (List (Bytes × Bytes)) ProbComp) + impl
  let (b', _) ← (simulateQ fullImpl A.run).run []
  return (b' == b)

/-- PRF advantage against HMAC-SHA256 under a uniform 32-byte key, used for `MessageKeys.macKey`
    on the length-delimited `aeadMacInput` (DEV-PQ31) in first-message ciphertext integrity. -/
noncomputable def PrfHmac (P : Primitives) (A : PrfHmacAdv) : ℝ≥0∞ :=
  𝒟[prfHmacExp P A].boolBias

/-! ### Chain-key PRF (`PrfChainKey`) -/

/-- Distinguisher for `PrfChainKey` on a real or uniform 32-byte pair `(mkSeed, ckNext)`. -/
structure PrfCkAdv where
  dist   : Bytes → Bytes → OracleComp PrimBaseSpec Bool
  q_prf  : Nat := 1
  q_prim : Nat

/-- Query-budget compliance: `dist` makes at most `A.q_prim` primitive queries. -/
def PrfCkAdv.Bounded (A : PrfCkAdv) : Prop :=
  ∀ a b, OracleComp.IsQueryBoundP (A.dist a b) (fun q => isPrimQuery₀ q = true) A.q_prim

/-- Real-or-random PRF experiment for `ck ↦ (chainKdfSeed ck, chainKdfNext ck)` under a uniform
    32-byte chain key `ck`. -/
def prfCkExp (P : Primitives) (A : PrfCkAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let ck ← sampleBytes32
  let (mkSeed, ckNext) ←
    if b then
      pure (P.chainKdfSeed ck, P.chainKdfNext ck)
    else do
      let r1 ← sampleBytes32
      let r2 ← sampleBytes32
      pure (r1, r2)
  let b' ← simulateQ (primBaseImpl P) (A.dist mkSeed ckNext)
  return (b' == b)

/-- PRF advantage against the chain KDF `(chainKdfSeed, chainKdfNext)`. -/
noncomputable def PrfChainKey (P : Primitives) (A : PrfCkAdv) : ℝ≥0∞ :=
  𝒟[prfCkExp P A].boolBias

/-! ### Message-key PRF (`PrfMsgKeys`) -/

/-- Effective 32-byte HKDF salt of an optional SPQR salt (`none ↦ 0^32`, `some s ↦ s` zero-padded
    to 32 bytes; RFC 2104 §2, RFC 5869 §2.2). For `s.length ≤ 32`, `deriveMsgKeysRef` at `s?`
    agrees with `deriveMsgKeysRef` at `some (effectiveHkdfSaltBytes s?).toList`. -/
def effectiveHkdfSaltBytes (salt? : Option Bytes) : List.Vector UInt8 32 := CryptoGames.effectiveHkdfSalt salt?

/-- Evaluation query `deriveMsgKeys(mkSeed, some salt)` at a 32-byte effective salt (DEV-LS25).
    Indexing by `{0,1}^256` avoids collisions between equivalent raw salts (`none`, `some []`,
    `some 0^32`) and matches the dual-PRF assumption on HMAC in its message slot (Bellare,
    Bernstein, Gajland, Saha, BBGS'23, Theorem 11). -/
inductive PrfMsgKeysQuery where
  | derive (salt : List.Vector UInt8 32)
  deriving DecidableEq

/-- Oracle signature for `PrfMsgKeysQuery`, returning 80-byte `MessageKeys`. -/
@[reducible] def prfMsgKeysSpec : OracleSpec PrfMsgKeysQuery := fun _ => MessageKeys

/-- Distinguisher against `PrfMsgKeys` with access to `derive` and the primitive oracle. -/
structure PrfMsgKeysAdv where
  run    : OracleComp (PrimBaseSpec + prfMsgKeysSpec) Bool
  q_prf  : Nat
  q_prim : Nat

/-- Query-budget compliance: at most `A.q_prf` PRF queries and `A.q_prim` primitive queries. -/
def PrfMsgKeysAdv.Bounded (A : PrfMsgKeysAdv) : Prop :=
  OracleComp.IsQueryBoundP A.run (fun q => q.isRight = true) A.q_prf ∧
  OracleComp.IsQueryBoundP A.run (fun q => isPrimQuery q = true) A.q_prim

/-- Real-or-random PRF experiment for `deriveMsgKeys mkSeed (some ·)` under a uniform 32-byte
    `mkSeed` versus a lazy random function into uniform 80-byte `MessageKeys`. -/
def prfMsgKeysExp (P : Primitives) (A : PrfMsgKeysAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let mkSeed ← sampleBytes32
  let impl : QueryImpl prfMsgKeysSpec
      (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
    QueryImpl.mk fun (.derive salt) => do
      if b then
        return P.deriveMsgKeys mkSeed (some salt.toList)
      else
        let cache ← get
        match cache.find? (fun (s, _) => s == salt) with
        | some (_, out) => return out
        | none =>
          let out ← liftM sampleMessageKeys80
          set ((salt, out) :: cache)
          return out
  let fullImpl := (primBaseImpl P).liftTarget
      (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + impl
  let (b', _) ← (simulateQ fullImpl A.run).run []
  return (b' == b)

/-- PRF advantage against `deriveMsgKeys(mkSeed, ·)` over 32-byte effective salts. -/
noncomputable def PrfMsgKeys (P : Primitives) (A : PrfMsgKeysAdv) : ℝ≥0∞ :=
  𝒟[prfMsgKeysExp P A].boolBias

/-! ## First root-KDF oracle -/

/-- Evaluates the first `rootCreateChain(rk, dh)` step of a session either concretely
    (`useRo = false`) or via a lazy caching random oracle (`useRo = true`). -/
def evalRootKdfOrRo (useRo : Bool) (P : Primitives)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (rk dh : Bytes) : ProbComp ((Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) := do
  if !useRo then
    return (P.rootCreateChain rk dh, rootRoCache)
  else
    match rootRoCache.find? (fun (inp, _) => inp == (rk, dh)) with
    | some (_, out) => return (out, rootRoCache)
    | none =>
      let rk1 ← sampleBytes32
      let ck1 ← sampleBytes32
      return ((rk1, ck1), ((rk, dh), (rk1, ck1)) :: rootRoCache)

end SignalPqxdh
