/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.Auth.Assumptions
public import Computational.Specifications.Pqxdh.Security.Auth.State
public import Computational.Specifications.Pqxdh.Security.Auth.Oracle

/-!
# The One-Key First-Message `Auth` Game (Lemma 1, Second Conjunct)

**Trusted: the statement.** Re-exports `Auth/{Assumptions,State,Oracle}` and defines the `Auth`
query-budget predicates, closed-form advantage bound `pqxdhAuthBound`, and one-key game
`pqxdhAuthImpl1Key` / `Auth1KeyAdvantage`. See `Computational/docs/TRUSTED_BASE.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

open scoped ENNReal
open OracleComp OracleSpec ENNReal

/-! ## Query-budget predicates -/

/-- Predicate identifying handshake-HKDF random-oracle queries (`.roQuery`) in `AuthQuery S`. -/
def isAuthRoQuery {S : Setup} : (Nat ⊕ AuthQuery S) → Prop
  | .inr (.roQuery _) => True
  | _                 => False

instance {S : Setup} : DecidablePred (@isAuthRoQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isAuthRoQuery]; infer_instance
  · cases q <;> simp only [isAuthRoQuery] <;> infer_instance

/-- Predicate identifying root-KDF random-oracle queries (`.roRootQuery`) in `AuthQuery S`. -/
def isAuthRoRootQuery {S : Setup} : (Nat ⊕ AuthQuery S) → Prop
  | .inr (.roRootQuery _ _) => True
  | _                       => False

instance {S : Setup} : DecidablePred (@isAuthRoRootQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isAuthRoRootQuery]; infer_instance
  · cases q <;> simp only [isAuthRoRootQuery] <;> infer_instance

/-- Predicate identifying initiator send queries (`.sendOPK` / `.sendNoOPK`) in `AuthQuery S`. -/
def isAuthSendQuery {S : Setup} : (Nat ⊕ AuthQuery S) → Prop
  | .inr (.sendOPK _ _ _ _ _)   => True
  | .inr (.sendNoOPK _ _ _ _ _) => True
  | _                           => False

instance {S : Setup} : DecidablePred (@isAuthSendQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isAuthSendQuery]; infer_instance
  · cases q <;> simp only [isAuthSendQuery] <;> infer_instance

/-- Predicate identifying responder receive queries (`.recvOPK` / `.recvNoOPK`) in `AuthQuery S`. -/
def isAuthRecvQuery {S : Setup} : (Nat ⊕ AuthQuery S) → Prop
  | .inr (.recvOPK _ _ _ _)   => True
  | .inr (.recvNoOPK _ _ _ _) => True
  | _                         => False

instance {S : Setup} : DecidablePred (@isAuthRecvQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isAuthRecvQuery]; infer_instance
  · cases q <;> simp only [isAuthRecvQuery] <;> infer_instance

/-- Online (non-random-oracle) game queries in `AuthQuery S`: every `.inr q` except the offline
    random-oracle queries `.roQuery` and `.roRootQuery`. -/
def isAuthOnlineQuery {S : Setup} : (Nat ⊕ AuthQuery S) → Prop
  | .inr (.roQuery _)       => False
  | .inr (.roRootQuery _ _) => False
  | .inr _                  => True
  | .inl _                  => False

instance {S : Setup} : DecidablePred (@isAuthOnlineQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isAuthOnlineQuery]; infer_instance
  · cases q <;> simp only [isAuthOnlineQuery] <;> infer_instance

/-- Query-budget compliance for `AuthAdversary S`: bounds `HkdfRO` (`b.q_ro`), `RootKdfRO`
    (`b.q_roRoot`), initiator (`S.N_send_tot`), responder (`S.N_recv_tot`), total game
    (`b.q_total`), and online non-RO (`b.q_on`, `isAuthOnlineQuery`) queries. Every online query is
    a game query, so any adversary bounded at `b.q_total` satisfies `q_on` at
    `{ b with q_on := b.q_total }`, and `pqxdhAuthAdvantageBoundδ` does not depend on `q_on`. -/
instance {S : Setup} : HasQueryBound (AuthAdversary S) where
  QueryBounded A b :=
    OracleComp.IsQueryBoundP A.run isAuthRoQuery b.q_ro ∧
    OracleComp.IsQueryBoundP A.run isAuthSendQuery S.N_send_tot ∧
    OracleComp.IsQueryBoundP A.run isAuthRecvQuery S.N_recv_tot ∧
    OracleComp.IsQueryBoundP A.run isAuthRoRootQuery b.q_roRoot ∧
    OracleComp.IsQueryBoundP A.run (fun q => isGameQuery q = true) b.q_total ∧
    OracleComp.IsQueryBoundP A.run isAuthOnlineQuery b.q_on

/-! ## Closed-form advantage bound -/

/-- Statistical `boolBias` term for the first-step root-KDF random oracle across `S.N_sess_tot`
    sessions and `q_roRoot` adversary `.roRootQuery` calls: bounds root-key guesses and session
    input collisions over 32-byte root keys. -/
noncomputable def rootKdfRoTerm (S : Setup) (q_roRoot : ℕ) : ℝ≥0∞ :=
  2 * (S.N_sess_tot : ℝ≥0∞) * ((q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256

/-- Closed-form `boolBias` advantage bound for `Auth`, which extends `pqxdhKeyIndBound` with:
    - `2 · N_send_tot · N_recv_tot / 2^250` for cofactor-8 X25519 collisions between fresh
      initiator ephemeral keys and prior responder receives;
    - `rootKdfRoTerm S q_roRoot` for the first root-KDF random-oracle step;
    - `2 · N_sess_tot · (epsPrfCk + epsPrfMsgKeys)` for the chain-key and message-key PRF steps;
    - `2 · N_send_tot · epsAeadCpa` for left-or-right payload privacy on fresh sends; and
    - `2 · (2 · N_sess_tot · epsPrfHmac + N_recv_tot / 2^64)` for 8-byte HMAC tag forgery across
      at most `N_recv_tot` receives. -/
noncomputable def pqxdhAuthBound
    (S : Setup) (q_roRoot : ℕ)
    (epsSig epsKemShCr epsGapDh
     epsPrfCk epsPrfMsgKeys epsAeadCpa epsPrfHmac : ℝ≥0∞) : ℝ≥0∞ :=
  pqxdhKeyIndBound S epsSig epsKemShCr epsGapDh +
  2 * (S.N_send_tot : ℝ≥0∞) * (S.N_recv_tot : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 250 +
  rootKdfRoTerm S q_roRoot +
  2 * (S.N_sess_tot : ℝ≥0∞) * epsPrfCk +
  2 * (S.N_sess_tot : ℝ≥0∞) * epsPrfMsgKeys +
  2 * (S.N_send_tot : ℝ≥0∞) * epsAeadCpa +
  2 * (2 * (S.N_sess_tot : ℝ≥0∞) * epsPrfHmac + (S.N_recv_tot : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64)

/-! ## One-key `Auth` game -/

/-- Runs the `Auth` experiment of `pqxdhAuthExpCore` against an arbitrary `authSpec S`
    implementation `impl`. -/
def pqxdhAuthExpCoreWith (useRo checkAuth : Bool) (S : Setup) (P : Primitives)
    (impl : QueryImpl (authSpec S) (StateT (AuthState S) ProbComp)) (A : AuthAdversary S) :
    ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := AuthState.empty S secb
  let impl' := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthState S) ProbComp) +
    impl
  let (b', finalSt) ← (simulateQ impl' A.run).run initSt
  let allChallengedClean := finalSt.sessions.all (fun s =>
    !s.challenged || authInitCorruptionClause P useRo finalSt.principals s)
  if checkAuth && finalSt.hasWonAuth then
    return true
  else if !allChallengedClean then
    let coin ← $ᵗ Bool
    return coin
  else
    return (b' == secb)

/-- One-key `Auth` oracle (DEV-C5): `.initPrin u` samples a single Curve25519 scalar `secIKA0`
    for both X25519 and XEdDSA (`secIKAsign := secIKA0`, `ikSignPk := ikAPk = P.x25519Base secIKA0`),
    and delegates all other queries to `pqxdhAuthImpl true true S P`. -/
def pqxdhAuthImpl1Key (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthState S) ProbComp) := QueryImpl.mk fun q =>
  match q with
  | .initPrin u => do
    let st ← get
    if st.principals.any (fun (idx, _) => idx == u.val) then
      return .noneResp
    let secIKA0 ← liftM sampleScalar32
    let ikAPk := P.x25519Base secIKA0
    let entry : PrincipalEntry := {
      secIKA0    := secIKA0
      ikAPk      := ikAPk
      secIKAsign := secIKA0
      ikSignPk   := ikAPk
      corrupted  := false
    }
    set { st with principals := (u.val, entry) :: st.principals }
    return .initPrinResp ikAPk ikAPk
  | q => pqxdhAuthImpl true true S P q

/-- One-key `Auth` experiment (`pqxdhAuthExpCoreWith true true` on `pqxdhAuthImpl1Key`). -/
def pqxdhAuth1KeyExp (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp Bool :=
  pqxdhAuthExpCoreWith true true S P (pqxdhAuthImpl1Key S P) A

/-- Advantage `|2 Pr[win] - 1|` (`boolBias`) of `A` in `pqxdhAuth1KeyExp`. -/
noncomputable def Auth1KeyAdvantage (S : Setup) (P : Primitives) (A : AuthAdversary S) : ℝ≥0∞ :=
  𝒟[pqxdhAuth1KeyExp S P A].boolBias

end SignalPqxdh
