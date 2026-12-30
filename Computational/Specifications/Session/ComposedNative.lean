/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.StatementIdsModel
public import Computational.Specifications.Session.SpkHop2Red
public import Computational.Specifications.Session.SpkModelNative
public import Computational.Specifications.Session.ACD19.Ratchet.LibsignalBoundNative
public import LibsignalBinary.Specifications.LibsignalSpqrV1.KemFailFind
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
public import Computational.Specifications.Pqxdh.Game
public import Computational.Specifications.Session.ACD19.SM.Theorem8And12Statements
public import Computational.Specifications.Game.StatementPqOomFlag
public import VCVio.EvalDist.ProbabilityNotation

/-!
# DSL-free session-statement components

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. The promoted abstract word-RAM
headline statements (`Session/HeadlineClean.lean`, `Composition/HeadlineClean.lean`,
`LibsignalCli/HeadlineKeygenClean.lean`) unfold `Encaps1Total`, `refineConst`, `eps0IdealUnit`, and
`DhKerUniform`; the remaining `RefuseB0.*`, `prefix*Avg`, `paramsV1`, and legacy coin-logged
definitions (`smSchemeCoinLogged`, `gameRCoinLogged`, `GameRCoinLoggedFaithful`,
`sessionKemFailProb`) are retained for proof-internal compatibility and checked by Lean. Its import
closure contains nothing from `Proofs/ReductionDsl/`.

The definitions below were moved verbatim (same names, same namespace) out of
`Computational/Proofs/LegacySpec/Session/StatementComposed.lean` and
`Computational/Proofs/LegacySpec/Session/StatementSession.lean` (which import this file), so
that the word-RAM session statements can use them without importing `ReductionDsl`:

* ML-KEM encapsulation totality `Encaps1Total`;
* the early-corruption refusal wrapper `RefuseB0.refuseCorrB0` (DEV-LS33, DEV-LS34);
* the context-mixture averages `prefixPrgAvg`, `prefixPrfAvg`, `prefixWireAvg`, `prefixAdvAvg`;
* the session parameters `paramsV1`, the refinement slack `refineConst`, and the uniform-PRG MAC
  pass probability `eps0IdealUnit` (DEV-LS23);
* the scalar-independence hypothesis `DhKerUniform`;
* the send-coin-logged game `gameRCoinLogged`, its faithfulness statement
  `GameRCoinLoggedFaithful`, and the ML-KEM failure term `sessionKemFailProb` (DEV-KFF1).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1

/-! ## ML-KEM encapsulation totality -/

/-- `K.encaps1` succeeds on every 64-byte header (satisfied by libcrux ML-KEM-768, which checks
only header length). -/
def Encaps1Total (K : LibsignalSpqrV1.MlKem) : Prop :=
  ∀ (hdr : Bytes) (rand : List.Vector (BitVec 8) 32),
    hdr.length = 64 → (K.encaps1 hdr rand).isSome

/-! ## Early-corruption refusal wrapper -/

namespace RefuseB0

/-- Observable game-state shadow tracked by `refuseCorrB0`: party epochs, within-epoch indices,
and in-transit `(pos, ct)` pairs. -/
structure RefuseState (C : Type) where
  epoch : Party → ℕ := fun _ => 0
  idx : Party → ℕ := fun _ => 0
  trans : List (SM.Pos × C) := []

namespace RefuseState

variable {C : Type}

/-- Updates `RefuseState` after an accepted `transmit` or `chall` returning `some c`. -/
def onSend (rs : RefuseState C) (P : Party) (c : C) : RefuseState C :=
  let ep' :=
    if P.sendsIn (rs.epoch P + 1) then Function.update rs.epoch P (rs.epoch P + 1) else rs.epoch
  let idx₀ := if P.sendsIn (rs.epoch P + 1) then Function.update rs.idx P 0 else rs.idx
  let pos : SM.Pos := ⟨P, ep' P, idx₀ P + 1⟩
  { epoch := ep'
    idx := Function.update idx₀ P (idx₀ P + 1)
    trans := (pos, c) :: rs.trans }

/-- Updates `RefuseState` when `P` accepts a message at position `pos`. -/
def onAccept (rs : RefuseState C) (P : Party) (pos : SM.Pos) : RefuseState C :=
  { rs with
    epoch := Function.update rs.epoch P (max (rs.epoch P) pos.epoch)
    trans := rs.trans.filter (fun pc => pc.1 != pos) }

/-- Updates `RefuseState` after an accepted `deliver-P(c)`. -/
def onDeliver [DecidableEq C] (rs : RefuseState C) (P : Party) (c : C) : RefuseState C :=
  match rs.trans.find? (fun pc => pc.1.sender == P.other && decide (pc.2 = c)) with
  | some (pos, _) => rs.onAccept P pos
  | none => rs

end RefuseState

/-- Stateful monad tracking `RefuseState C` while translating `SM.spec` queries. -/
abbrev RefuseM (St Msg Coins C : Type) := StateT (RefuseState C) (SM.AdversaryComp St Msg Coins C)

/-- Forwards `transmit` queries and records accepted ciphertexts in `RefuseState`. -/
def refuseTransmit {St Msg Coins C : Type} :
    QueryImpl ((Party × Msg × Option Coins) →ₒ Option C) (RefuseM St Msg Coins C) :=
  QueryImpl.mk fun ⟨P, m, r⟩ => do
    let res ← StateT.lift (SM.transmitQuery (St := St) P m r)
    match res with
    | some c =>
      let rs ← get
      set (rs.onSend P c)
    | none => pure ()
    return res

/-- Forwards `chall` queries and records accepted challenge ciphertexts in `RefuseState`. -/
def refuseChall {St Msg Coins C : Type} :
    QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C) (RefuseM St Msg Coins C) :=
  QueryImpl.mk fun ⟨P, m₀, m₁, r⟩ => do
    let res ← StateT.lift (SM.challQuery (St := St) P m₀ m₁ r)
    match res with
    | some c =>
      let rs ← get
      set (rs.onSend P c)
    | none => pure ()
    return res

/-- Forwards `deliver` queries and updates `RefuseState` when a ciphertext is accepted. -/
def refuseDeliver {St Msg Coins C : Type} [DecidableEq C] :
    QueryImpl ((Party × C) →ₒ Option (SM.RecvResult Msg)) (RefuseM St Msg Coins C) :=
  QueryImpl.mk fun ⟨P, c⟩ => do
    let res ← StateT.lift (SM.deliverQuery (St := St) (Coins := Coins) P c)
    match res with
    | some (.accepted _ _ _) =>
      let rs ← get
      set (rs.onDeliver P c)
    | _ => pure ()
    return res

/-- Forwards `inject` queries and updates `RefuseState` when a forged ciphertext is accepted. -/
def refuseInject {St Msg Coins C : Type} :
    QueryImpl ((Party × C) →ₒ Option (SM.RecvResult Msg)) (RefuseM St Msg Coins C) :=
  QueryImpl.mk fun ⟨P, c⟩ => do
    let res ← StateT.lift (SM.injectQuery (St := St) (Coins := Coins) P c)
    match res with
    | some (.accepted t' i' _) =>
      let rs ← get
      set (rs.onAccept P ⟨P.other, t', i'⟩)
    | _ => pure ()
    return res

/-- Locally refuses `corr-B` when `epoch .B == 0` (DEV-LS33) or `epoch .A < 10` (DEV-LS34), and
forwards all other corruption queries. -/
def refuseCorr {St Msg Coins C : Type} :
    QueryImpl (Party →ₒ Option St) (RefuseM St Msg Coins C) :=
  QueryImpl.mk fun P => do
    let rs ← get
    if (P == .B && (rs.epoch .B == 0)) || (P == .B && decide (rs.epoch .A < 10)) then
      return none
    else
      StateT.lift (SM.corrQuery (Msg := Msg) (Coins := Coins) (C := C) P)

/-- Combined `QueryImpl` assembling `refuseTransmit`, `refuseChall`, `refuseDeliver`,
`refuseInject`, and `refuseCorr` over `unifSpec + SM.spec`. -/
def refuseCorrB0Impl {St Msg Coins C : Type} [DecidableEq C] :
    QueryImpl (unifSpec + SM.spec St Msg Coins C) (RefuseM St Msg Coins C) :=
  let c : QueryImpl unifSpec (RefuseM St Msg Coins C) := QueryImpl.mk fun n =>
    StateT.lift (query (spec := unifSpec + SM.spec St Msg Coins C) (.inl n))
  let i₁ : QueryImpl ((Party × Msg × Option Coins) →ₒ Option C) (RefuseM St Msg Coins C) :=
    refuseTransmit
  let i₂ : QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C) (RefuseM St Msg Coins C) :=
    refuseChall
  let i₃ : QueryImpl ((Party × C) →ₒ Option (SM.RecvResult Msg)) (RefuseM St Msg Coins C) :=
    refuseDeliver
  let i₄ : QueryImpl ((Party × C) →ₒ Option (SM.RecvResult Msg)) (RefuseM St Msg Coins C) :=
    refuseInject
  let i₅ : QueryImpl (Party →ₒ Option St) (RefuseM St Msg Coins C) :=
    refuseCorr
  HAdd.hAdd c (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd i₁ i₂) i₃) i₄) i₅)

/-- Wraps `A` so that `corr-B` queries refused by `noBobCorrInEpoch0` (DEV-LS33) or
`noBobCorrWhileAliceBelowEpoch10` (DEV-LS34) return `none` without querying the game. -/
def refuseCorrB0 {St Msg Coins C : Type} [DecidableEq C]
    (A : SM.Adversary St Msg Coins C) : SM.Adversary St Msg Coins C :=
  (simulateQ refuseCorrB0Impl A).run' {}

end RefuseB0

/-! ## Mixture averaging and SPQR V1 session bound -/

/-- Averages a family of PRG distinguishers `D o` over a prefix distribution `oa`. -/
def prefixPrgAvg {α R : Type} (oa : ProbComp α) (D : α → PRGScheme.PRGAdversary R) :
    PRGScheme.PRGAdversary R := fun r => oa >>= fun o => D o r

/-- Averages a family of PRF adversaries `D o` over a prefix distribution `oa`. -/
def prefixPrfAvg {α Input Tag : Type} (oa : ProbComp α)
    (D : α → MACScheme.PRFAdversary Input Tag) :
    MACScheme.PRFAdversary Input Tag :=
  bind (m := OracleComp (unifSpec + MACScheme.prfSpec Input Tag))
    (liftM oa : OracleComp (unifSpec + MACScheme.prfSpec Input Tag) α) D

/-- Averages a family of wire OT-CCA adversaries `A o` over a prefix distribution `oa`. -/
def prefixWireAvg {α AD H M M' T : Type} (oa : ProbComp α)
    (A : α → WireAEAD.WireAdversary AD H M M' T) :
    WireAEAD.WireAdversary AD H M M' T :=
  bind (m := OracleComp (unifSpec + WireAEAD.wireSpec AD H M M' T))
    (liftM oa : OracleComp (unifSpec + WireAEAD.wireSpec AD H M M' T) α) A

/-- Averages a family of adversaries in an arbitrary game with coins `unifSpec`. -/
def prefixAdvAvg {ι : Type} {spec : OracleSpec ι} {α β : Type} (oa : ProbComp α)
    (D : α → OracleComp (unifSpec + spec) β) : OracleComp (unifSpec + spec) β :=
  bind (m := OracleComp (unifSpec + spec)) (liftM oa : OracleComp (unifSpec + spec) α) D

/-! ## Session parameters, refinement slack, and DH kernel hypothesis -/

/-- Session parameters for identity keys `idA`, `idB` with SPQR V1 (`spqrV1SessionUniformCoins Z.F K`). -/
abbrev paramsV1 (Z : Crypto) (K : LibsignalSpqrV1.MlKem)
    (idA idB : IdentityKey) : LibsignalSession.Params Bytes (BitVec 512) :=
  paramsIdsWithSpqr Z (LibsignalSpqrV1.spqrV1SessionUniformCoins Z.F K) idA idB

/-- Context-independent session-to-Fig. 8 refinement slack: spurious DH-step terms plus the
ratchet-key collision bound `(qep + 2) * (q + qep + 2) * δ`. -/
noncomputable def refineConst {Pt : Type} [DecidableEq Pt] [Zero Pt] (Z : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (q qep : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  forgedEpochStartSpuriousStepTerm Z.F encPt Dh q + spuriousStepTerm Z.F encPt Dh q qep +
    (qep + 2) * (q + qep + 2) * δ

/-- Worst-case probability that uniform PRG output passes `wireMacVerifiesTest`, over chain
counters `c < 2 ^ 32` and wire lengths `ser.length < 2 ^ 32` (DEV-LS23). -/
noncomputable def eps0IdealUnit (F : ShaState → List (BitVec 8) → ShaState) : ℝ≥0∞ :=
  ⨆ (c : ℕ) (_ : c < 2 ^ 32) (salt : Salt) (ids : SerializedIdentityKeys) (ser : List (BitVec 8))
    (_ : ser.length < 2 ^ 32) (tag : BitVec 64),
    𝒟[PRGScheme.prgIdealExperiment (wireMacVerifiesTest F c salt ids ser tag)] {true}

/-- Scalar-independence of DH equality fibers (`Dh.dh x Q = Dh.dh x Q' ↔ Dh.dh s Q = Dh.dh s Q'`),
used in hop 2 to relabel the epoch-0 random function across scalars.

For clamped x-only X25519 on the prime-order subgroup `Pt` (`0` plus the `(ℓ - 1) / 2` pairs
`{±P}` of order `ℓ = 2 ^ 252 + 27742317777372353535851937790883648493`), every clamped scalar
`c = 8m` (`2 ^ 251 ≤ m < 2 ^ 252`) satisfies `gcd(c, ℓ) = 1`, so `Q ↦ u(c · Q)` is a bijection on
`Pt` (`δ = 2 ^ (-250)`). The carrier `Pt` must be restricted to this prime-order subgroup under
clamped scalars: nonzero `E[8]` or twist `E'[4]` torsion points are annihilated by `8m` (which
violates `dh x Q ≠ 0`), mixed-order or twist cosets separate uniform `Pt` challenges from honest
basepoint multiples in `CKA.corrGame`, and unclamped scalars fail at `x ≡ 0 (mod ℓ)`. -/
def DhKerUniform {Pt : Type} (Dh : DHFun (BitVec 256) Pt) : Prop :=
  ∀ (s x : BitVec 256) (Q Q' : Pt), Dh.dh x Q = Dh.dh x Q' ↔ Dh.dh s Q = Dh.dh s Q'

/-- Whether an `SM.spec` oracle query supplies adversary-chosen send coins (`r = some _`) to
`transmit` or `chall`. -/
def smSpecChoosesCoins {St Msg Coins C : Type} :
    (SM.spec St Msg Coins C).Domain → Bool
  | .inl (.inl (.inl (.inl (_, _, r)))) => r.isSome
  | .inl (.inl (.inl (.inr (_, _, _, r)))) => r.isSome
  | _ => false

/-- Whether a `(unifSpec + SM.spec)` adversary query supplies adversary-chosen send coins
(`r = some _`) to `transmit` or `chall`. -/
def smChoosesCoins {St Msg Coins C : Type} :
    (unifSpec + SM.spec St Msg Coins C).Domain → Bool
  | .inr q => smSpecChoosesCoins (St := St) q
  | .inl _ => false

/-- Honest-send-coin predicate on an `SM.Adversary`: every `transmit` and `chall` query passes
`r = none`, so the game draws fresh uniform SPQR V1 send coins (`$ᵗ BitVec 512`). Matches
`CryptoGames.SM.HonestCoins` (`DEV-LS1`, `DEV-LS35`). -/
def SMHonestSendCoins {St Msg Coins C : Type} (A : SM.Adversary St Msg Coins C) : Prop :=
  A.IsQueryBoundP (fun t => smChoosesCoins (St := St) t = true) 0

/-! ## Send-coin-logged R-game and ML-KEM failure term -/

/-- Monadic wrapper around `sm` over `WriterT (List Coins) ProbComp` that appends each `send`'s
coins `r` to the log and leaves `receive` unlogged. -/
def smSchemeCoinLogged {Key St Msg Coins RCoins C : Type} (sm : SMSchemeR Key St Msg Coins RCoins C) :
    SMSchemeRM (WriterT (List Coins) ProbComp) Key St Msg Coins RCoins C where
  initA := sm.initA
  initB := sm.initB
  send st m r := do
    MonadWriter.tell [r]
    return sm.send st m r
  receive st c rc := return sm.receive st c rc

/-- Real-or-random game `SM.gameR` instrumented via `smSchemeCoinLogged` to return both the game
outcome and the ordered list of coins for every honest or adversarial send that reaches `sm.send`
(after `cfg.sendOK`, `win`, and epoch-management checks). -/
def gameRCoinLogged {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (A : SM.Adversary St Msg Coins C) : ProbComp (Bool × List Coins) :=
  WriterT.run do
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let k ← liftM ($ᵗ Key : ProbComp Key)
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (SM.GameState St Msg C) (WriterT (List Coins) ProbComp)) +
      oracleImplRM (smSchemeCoinLogged sm) Δ qep cfg
    let (b', s) ← (simulateQ impl A).run ((smSchemeCoinLogged sm).initState k b)
    return (b == b' || s.win)

/-- Faithfulness of `gameRCoinLogged`: projecting to the Boolean outcome yields the exact
distribution of `SM.gameR`. -/
def GameRCoinLoggedFaithful : Prop :=
  ∀ {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (A : SM.Adversary St Msg Coins C),
    𝒟[Prod.fst <$> gameRCoinLogged sm Δ qep cfg A] = 𝒟[SM.gameR sm Δ qep cfg A]

/-- Probability, in `gameRCoinLogged` on `sessionSchemeFixedSpk` mixed over `oa` with adversaries
`A o`, that some ordered pair of 64-byte SPQR V1 send tapes (`coinBytes`) triggers an ML-KEM
decryption failure (`K.KemFailBad`). -/
noncomputable def sessionKemFailProb {α : Type} (C : Crypto) (K : LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  Pr{let z ← oa >>= fun o =>
      gameRCoinLogged
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
          ℓ (s o))
        3 qep (configRefuseEarlyBobCorr decT encT)
        (A o)}[K.KemFailBad (z.2.map LibsignalSpqrV1.coinBytes) = true]

end CryptoVerification.E2E
