/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.BinaryHarnessNative.Driver

/-!
# Composed CLI Game Query and Composition Cost Budgets (DSL-Free)

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Part 3 of `BinaryHarnessNative.lean`: wire-to-model adapter interfaces, closed-form adapter/composition cost budgets, query-bound predicates, and `compositionLocalStart`.
-/

@[expose] public section

set_option autoImplicit false
open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SignalSession (stdinCapBytes)

/-! ## Wire-to-model adapter interfaces and cost budgets -/

/-- Non-coin game oracle interface over wire-byte party state `BinState`. -/
@[reducible] def bhGameSpec (S : SignalPqxdh.Setup) (ℓ : ℕ) (PQC : Type) :=
  SignalPqxdh.keyIndSpec S + bhDrCtlSpec S + cliGameDrSpec ℓ PQC

/-- Indexed multi-instance secure-messaging oracle signature over model party state `GhostState Bytes`. -/
@[reducible] def bhModelDrSpecWithSpqr (ℓ : ℕ) (PQC : Type) :
    OracleSpec (ℕ × (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Domain) :=
  fun x => (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Range x.2

/-- Non-coin game oracle interface over model party state `GhostState Bytes`. -/
@[reducible] def bhTargetGameSpec (S : SignalPqxdh.Setup) (ℓ : ℕ) (PQC : Type) :=
  SignalPqxdh.keyIndSpec S + bhDrCtlSpec S + bhModelDrSpecWithSpqr ℓ PQC

/-- Unwraps the session identifier carried by a `BHDRCtlQuery.startDR` query. -/
def bhCtlUnStart {S : SignalPqxdh.Setup} : BHDRCtlQuery S → SignalPqxdh.SessionId S
  | .startDR sid => sid

/-- Query-kind classifier shared by `bhGameSpec` and `bhTargetGameSpec`: offline `KeyInd`
random-oracle queries (`.roQuery`) have kind `1`, and all online queries (non-RO `KeyInd`,
`startDR`, and per-instance SM) have kind `0`. -/
def bhQueryKind {S : SignalPqxdh.Setup} {ι : Type} :
    (SignalPqxdh.KeyIndQuery S ⊕ BHDRCtlQuery S) ⊕ ι → Fin 2
  | .inl (.inl (.roQuery _)) => 1
  | _ => 0

/-- Per-kind query budgets under `bhQueryKind`: kind `0` bounds online queries
(`min b.q_on b.q_total` non-RO `KeyInd` queries plus `qStart` promotions and `qDR` SM queries), and
kind `1` bounds offline `.roQuery` calls (`min b.q_ro b.q_total`). -/
def bhKindCounts (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ) : Fin 2 → ℕ
  | 0 => min b.q_on b.q_total + qStart + qDR
  | 1 => min b.q_ro b.q_total

/-- Step-cost budget for a `CliToModelAdapterProg`, clamping mirrored `KeyInd` table sizes at
`min b.q_total S.N_*`. -/
def bhAdapterCostBudget (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR ℓ : ℕ) : ℕ :=
  let M_id := min b.q_total S.N_id
  let M_spk := min b.q_total S.N_spk_tot
  let M_opk := min b.q_total S.N_opk_tot
  let M_send := min b.q_total S.N_send_tot
  2 ^ 6 * (b.q_total + qStart + qDR + 1) *
    (2 * M_id + 56 * M_spk + 3 * M_opk + 2 * M_send +
      2 * Nat.log 2 S.N_id + 8 * Nat.log 2 S.N_spk_tot +
      2 * Nat.log 2 S.N_opk_tot + 2 * Nat.log 2 S.N_send_tot +
      4 * qStart + 4 * ℓ + 2 ^ 12)

/-- Per-kind step-cost budget for a `CliToModelAdapterProg` under `bhQueryKind`: clamps mirrored
`KeyInd` table sizes at the online count `M_on = min b.q_on b.q_total` and charges a constant
`2 ^ 12` per offline `.roQuery` call (`M_ro = min b.q_ro b.q_total`), since offline hash queries
are forwarded without mutating adapter tables. The proofs meet this with
`cliToModelAdapterProgTblRo`, whose `.ki` arm sends `.roQuery` around the base-state mirror update;
`cliToModelAdapterProgTblRo_eval_eq` proves it has the same `eval` as `cliToModelAdapterProgTbl`
(`Proofs/E2E/Dsl/CliAdapterTblByKind.lean`). -/
def bhAdapterCostBudgetByKind (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR ℓ : ℕ) : ℕ :=
  let M_on := min b.q_on b.q_total
  let M_ro := min b.q_ro b.q_total
  let M_id := min M_on S.N_id
  let M_spk := min M_on S.N_spk_tot
  let M_opk := min M_on S.N_opk_tot
  let M_send := min M_on S.N_send_tot
  2 ^ 6 * (M_on + qStart + qDR + 1) *
      (2 * M_id + 56 * M_spk + 3 * M_opk + 2 * M_send +
        2 * Nat.log 2 S.N_id + 8 * Nat.log 2 S.N_spk_tot +
        2 * Nat.log 2 S.N_opk_tot + 2 * Nat.log 2 S.N_send_tot +
        4 * qStart + 4 * ℓ + 2 ^ 12) +
    2 ^ 12 * M_ro

/-! ## Query budgets, model-state driver, and composition cost budgets -/

/-- Indicator returning `true` iff a `cliGameSpec` query targets promoted SM instance `k`. -/
def bhIsInstQueryWithSpqr {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type} (k : ℕ) :
    (cliGameSpec S ℓ PQC).Domain → Bool
  | .inr ⟨i, _⟩ => i == k
  | _ => false

/-- Global query-count bounds on `A` across random-oracle, handshake, `startDR`, and SM queries
(`DEV-PQ14`). -/
def CliGameAdversaryQueryBounded {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (A : CliGameAdversary S ℓ PQC) (b : SignalPqxdh.QueryBudget) (qDR : ℕ) : Prop :=
  OracleComp.IsQueryBoundP A.run
    (fun q => q matches .inl (.inl (.inr (.roQuery _)))) b.q_ro ∧
  OracleComp.IsQueryBoundP A.run
    (fun q => q matches .inl (.inl (.inr (.initiateOPK ..)))
      || q matches .inl (.inl (.inr (.initiateNoOPK ..)))) S.N_send_tot ∧
  OracleComp.IsQueryBoundP A.run
    (fun q => q matches .inl (.inl (.inr (.acceptOPK ..)))
      || q matches .inl (.inl (.inr (.acceptNoOPK ..)))) S.N_recv_tot ∧
  OracleComp.IsQueryBoundP A.run (fun q => q matches .inl (.inl (.inr _))) b.q_total ∧
  -- Online (non-RO) `KeyInd` query bound
  OracleComp.IsQueryBoundP A.run
    (fun q => q matches .inl (.inl (.inr _))
      && !(q matches .inl (.inl (.inr (.roQuery _))))) b.q_on ∧
  OracleComp.IsQueryBoundP A.run (fun q => q matches .inl (.inr _)) S.N_send_tot ∧
  OracleComp.IsQueryBoundP A.run (fun q => q matches .inr _) qDR

/-- Global and per-instance query-count bounds on `A` for at most `qStart` promoted instances
(`DEV-C13`). -/
def CliGameAdversaryPerInstanceBounded {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (A : CliGameAdversary S ℓ PQC)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : Prop :=
  CliGameAdversaryQueryBounded A b (∑ k ∈ Finset.range qStart, qs k) ∧
  OracleComp.IsQueryBoundP A.run (fun q => q matches .inl (.inr _)) qStart ∧
  ∀ k < qStart, OracleComp.IsQueryBoundP A.run (fun q => bhIsInstQueryWithSpqr k q) (qs k)

/-- `KeyInd` query budget of the composed reduction, adding up to `2 * min qStart S.N_send_tot`
queries for the `testSession` and `revealSpkSk` issued by each `startDR` (`DEV-C9`). -/
def keyIndReductionBudget (S : SignalPqxdh.Setup) (qStart : ℕ) (b : SignalPqxdh.QueryBudget) :
    SignalPqxdh.QueryBudget :=
  { b with
    q_total := b.q_total + 2 * min qStart S.N_send_tot
    q_on    := b.q_on + 2 * min qStart S.N_send_tot }

/-- Reassociate `A.run` into `unifSpec + bhGameSpec S ℓ PQC`. -/
def cliGameAdversaryReassoc {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (A : CliGameAdversary S ℓ PQC) :
    OracleComp (unifSpec + bhGameSpec S ℓ PQC) Bool :=
  simulateQ
    (QueryImpl.mk fun q => match q with
      | .inl (.inl (.inl n)) =>
        query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inl n)
      | .inl (.inl (.inr kq)) =>
        query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inr (.inl (.inl kq)))
      | .inl (.inr cq) =>
        query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inr (.inl (.inr cq)))
      | .inr dq =>
        query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inr (.inr dq)))
    A.run

/-- Promoted Double Ratchet instance over `GhostState Bytes` in `BHE2EDrvState`. -/
structure BHModelInst (S : SignalPqxdh.Setup) (ℓ : ℕ) where
  sid : SignalPqxdh.SessionId S
  hdr : SignalPqxdh.HandshakeHdr
  idA : IdentityKey
  idB : IdentityKey
  spkCoins : BitVec 256
  gs : Option (SM.GameState (GhostState Bytes) (Plain ℓ) Bytes)

/-- State of the model-state E2E driver and composition reductions. -/
structure BHE2EDrvState (S : SignalPqxdh.Setup) (ℓ : ℕ) extends ModelDriverBase S where
  corrPrins : List (Fin S.N_id) := []
  revealedSpks : List (Fin S.N_id × Fin S.N_recv) := []
  consumedOpks : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk) := []
  insts : List (BHModelInst S ℓ) := []
  instMeta : List (ModelDriverInstanceMeta S) := []
  st : SignalPqxdh.KeyIndState S := SignalPqxdh.KeyIndState.empty S false
  b : Bool := false
  paused : Bool := false

/-- Descriptive alias for `BHModelInst` (promoted Double Ratchet instance over `GhostState Bytes`). -/
abbrev ComposedModelInstance (S : SignalPqxdh.Setup) (ℓ : ℕ) := BHModelInst S ℓ

/-- Descriptive alias for `BHE2EDrvState` (state of the composed model-state E2E driver). -/
abbrev ComposedDriverState (S : SignalPqxdh.Setup) (ℓ : ℕ) := BHE2EDrvState S ℓ

/-- Default `none` response for a missing or unclean model-state SM instance. -/
def bhModelSmDefault {ℓ : ℕ} {PQC : Type} :
    (x : (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Domain) →
    (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Range x
  | .inl (.inl (.inl (.inl _))) | .inl (.inl (.inl (.inr _))) | .inl (.inl (.inr _))
  | .inl (.inr _) | .inr _ => none

/-- Sum-flattened response of a single-instance `GhostState Bytes` SM query. -/
abbrev BHE2ESmResp (ℓ : ℕ) :=
  Option Bytes × Option (SM.RecvResult (Plain ℓ)) × Option (GhostState Bytes)

/-- Packs a dependent `SM.spec` response into the uniform product `BHE2ESmResp ℓ`. -/
def bhPackSmResp {ℓ : ℕ} {PQC : Type} :
    (q : (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Domain) →
    (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Range q → BHE2ESmResp ℓ
  | .inl (.inl (.inl (.inl _))), r => (r, none, none)
  | .inl (.inl (.inl (.inr _))), r => (r, none, none)
  | .inl (.inl (.inr _)), r => (none, r, none)
  | .inl (.inr _), r => (none, r, none)
  | .inr _, r => (none, none, r)

/-- Unpacks a `BHE2ESmResp ℓ` back into the dependent range type of `SM.spec` query `q`. -/
def bhUnpackSmResp {ℓ : ℕ} {PQC : Type} :
    (q : (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Domain) →
    BHE2ESmResp ℓ → (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Range q
  | .inl (.inl (.inl (.inl _))), (r, _, _) => r
  | .inl (.inl (.inl (.inr _))), (r, _, _) => r
  | .inl (.inl (.inr _)), (_, r, _) => r
  | .inl (.inr _), (_, r, _) => r
  | .inr _, (_, _, r) => r

/-- Mirror a `KeyInd` query/response pair into `BHE2EDrvState`. -/
def bhE2EMirror {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ)
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) : BHE2EDrvState S ℓ :=
  let base' := bhBaseMirror σ.toModelDriverBase q r
  let corr' :=
    match q, r with | .corruptIK u, .corrResp _ _ => u :: σ.corrPrins | _, _ => σ.corrPrins
  let revSpks' := match q, r with
    | .revealSpkSk u j, .spkSkResp _ => (u, j) :: σ.revealedSpks
    | _, _ => σ.revealedSpks
  let consumedOpks' := match q, r with
    | .acceptOPK k j o _, .acceptFreshResp => (k, j, o) :: σ.consumedOpks
    | .acceptOPK k j o _, .drKeyResp _ => (k, j, o) :: σ.consumedOpks
    | _, _ => σ.consumedOpks
  { σ with toModelDriverBase := base', corrPrins := corr', revealedSpks := revSpks',
           consumedOpks := consumedOpks' }

/-- Per-instance cleanliness check on `BHE2EDrvState` (`DEV-C17`): post-accept SPK reveals do not
invalidate an already-accepted session. -/
def bhE2EDrvInstClean {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) (i : ℕ) : Bool :=
  match σ.insts[i]?, σ.instMeta[i]? with
  | some d, some im =>
    (bhDrvSessionInitPrin? d.sid).isSome && !im.ikACorrAtAccept &&
      (match im.respPrin, im.respSpkIdx with
       | some u, some j => im.bobAccepted || !σ.revealedSpks.contains (u, j)
       | _, _ => false)
  | _, _ => true

/-- Whether some promoted instance in `σ` with challenge bit `b` has `gs.win = true`. -/
def bhE2EDrvWon {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) (b : Bool) : Bool :=
  σ.insts.any (fun d => match d.gs with | some gs => gs.b == b && gs.win | none => false)

/-- Session-promotion guard on `BHE2EDrvState` (`DEV-C9`, `DEV-C10`, `DEV-C20`), mirroring
`bhDrvGuard`. -/
def bhE2EGuard {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) :
    Option (SignalPqxdh.HandshakeHdr × SignalPqxdh.PreKeyBundleInput ×
      (Fin S.N_id × Fin S.N_recv)) :=
  if σ.insts.any (fun d => d.sid == sid) then none
  else
    match σ.sends.find? (fun (s, _, _) => s == sid) with
    | none => none
    | some (_, bnd, hdr) =>
      if σ.insts.any (fun d => d.hdr.ekAPk == hdr.ekAPk) then none
      else
        match σ.bundles.find? (fun ((_, j), (spkB, pqspkB)) =>
            spkB == bnd.spkB && pqspkB == bnd.pqspkB &&
            hdr.spkId == UInt32.ofNat j.val &&
            hdr.pqspkId == UInt32.ofNat j.val) with
        | none => none
        | some ((u, j), _) =>
          if σ.prins.any (fun (u', pk) => u' == u && pk == bnd.ikB) &&
             bhBaseOpkOk σ.toModelDriverBase u j bnd &&
             bhOpkAvailable σ.instMeta σ.consumedOpks u j bnd &&
             (bnd.opkB?.isSome || !σ.corrPrins.contains u) then
            some (hdr, bnd, (u, j))
          else none

/-- Whether the initiator identity key of `d` belongs to a corrupted principal in `σ`. -/
def bhE2EInstIkACorr {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ)
    (d : BHModelInst S ℓ) : Bool :=
  (match bhDrvSessionInitPrin? d.sid with | some u => σ.corrPrins.contains u | none => true) ||
  σ.prins.any (fun (u, pk) => pk == d.hdr.ikAPk && σ.corrPrins.contains u)

/-- Execute one model-state SM query on promoted instance `i` of `BHE2EDrvState` (`DEV-C11`,
`DEV-C19`). -/
def bhE2EStepLocalSm {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (q : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    ProbComp (BHE2ESmResp ℓ × BHE2EDrvState S ℓ) := do
  if !bhE2EDrvInstClean σ i then return ((none, none, none), σ)
  else
    match σ.insts[i]?, σ.instMeta[i]? with
    | some d, some im =>
      if !im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d then
        let imCorr := { im with bobAccepted := true, ikACorrAtAccept := true }
        let σ' := { σ with instMeta := σ.instMeta.set i imCorr }
        return ((none, none, none), σ')
      else
        match d.gs with
        | none => return ((none, none, none), σ)
        | some gs =>
          let spqr := LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K
          let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
          let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
          let runStd (q' : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
              (σ0 : BHE2EDrvState S ℓ) : ProbComp (BHE2ESmResp ℓ × BHE2EDrvState S ℓ) := do
            let (r, gs') ← (SM.oracleImplR sch (2 + 1) qep cfg q').run gs
            let accepted := bhIsBobAcceptSMResp q' r
            let im' := if !im.bobAccepted && accepted then
                { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ0 d }
              else im
            let σ1 := { σ0 with insts := σ0.insts.set i { d with gs := some gs' },
                                instMeta := σ0.instMeta.set i im' }
            return (bhPackSmResp q' r, σ1)
          match q with
          | .inl (.inl (.inr (.A, c))) =>
            if (bhDecodePreKeyMsgE c).isSome then return ((none, none, none), σ)
            else runStd q σ
          | .inl (.inr (.A, c)) =>
            if (bhDecodePreKeyMsgE c).isSome then return ((none, none, none), σ)
            else runStd q σ
          | .inl (.inl (.inr (.B, c))) =>
            if !im.bobAccepted then
              match bhDecodePreKeyMsgE c with
              | some m =>
                if c == wirePrekey ::
                    (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr m.inner).bytes then
                  runStd (.inl (.inl (.inr (.B, m.inner)))) σ
                else return ((none, none, none), σ)
              | none => return ((none, none, none), σ)
            else
              match bhDecodePreKeyMsgE c with
              | some m =>
                if bhHdrOfPreKeyMsg m == d.hdr then
                  runStd (.inl (.inl (.inr (.B, m.inner)))) σ
                else return ((none, none, none), σ)
              | none => runStd (.inl (.inl (.inr (.B, c)))) σ
          | .inl (.inr (.B, c)) =>
            if !im.bobAccepted then return ((none, none, none), σ)
            else
              match bhDecodePreKeyMsgE c with
              | some m =>
                if bhHdrOfPreKeyMsg m == d.hdr && shortCiphertext c &&
                   decide (m.inner.length + 2048 < 2 ^ 32) then
                  runStd (.inl (.inr (.B, m.inner))) σ
                else return ((none, none, none), σ)
              | none => runStd (.inl (.inr (.B, c))) σ
          | _ => runStd q σ
    | _, _ => return ((none, none, none), σ)

/-- Complete `startDR sid` on `BHE2EDrvState` from `KeyInd` responses `(kr1, kr2)` and Alice's
ratchet seed `aliceCoins`. -/
def bhE2EFinishStartSpk {S : SignalPqxdh.Setup} {ℓ : ℕ} (C : Crypto) (K : LibsignalSpqrV1.MlKem)
    (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ) (sid : SignalPqxdh.SessionId S)
    (kr1 kr2 : SignalPqxdh.KeyIndResponse) (aliceCoins : BitVec 256) :
    Option ℕ × BHE2EDrvState S ℓ :=
  match bhE2EGuard σ sid, kr1, kr2 with
  | some (hdr, bnd, (u, j)), .drKeyResp dk, .spkSkResp spkSk =>
    if dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
       dk.pqrKey.length == 32 && spkSk.length == 32 then
      let idA := bhIdKeyOf hdr.ikAPk; let idB := bhIdKeyOf bnd.ikB
      let spkCoins := bhBytesWord spkSk
      let kS : SampledSessionKey := bhKeySOf dk aliceCoins
      let spqr := LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K
      let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr idA idB) ℓ spkCoins
      let gs := bMode?.map (fun b => SM.initState sch.sendPart kS b)
      let inst : BHModelInst S ℓ := { sid, hdr, idA, idB, spkCoins, gs }
      let im : ModelDriverInstanceMeta S :=
        { respPrin := some u, respSpkIdx := some j, instOpkId? := hdr.opkId? }
      (some σ.insts.length,
       { σ with insts := σ.insts ++ [inst], instMeta := σ.instMeta ++ [im] })
    else (none, σ)
  | _, _, _ => (none, σ)

/-- Step-cost budget for the model-state composition reductions, bounding per-query dispatch and
clamped table scans (`min b.q_total S.N_*`, `min qStart nSend`) together with the post-game
`allTestedSessionsFresh` pass. -/
def bhE2ECostBudget (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) : ℕ :=
  let nId := min b.q_total S.N_id
  let nSpk := min b.q_total S.N_spk_tot
  let nOpk := min b.q_total S.N_opk_tot
  let nSend := min b.q_total S.N_send_tot
  let nRecv := min b.q_total S.N_recv_tot
  let nInst := min qStart nSend
  2 ^ 10 * (b.q_total + qStart + qDR + 1) *
      (b.q_total + nOpk + nInst + qInst + Nat.log 2 qep +
        10 * (nId + nSpk + nSend + nRecv) + maxForwardJumps + ℓ + 1) +
    2 ^ 13 * nInst * (nId + nSpk + nRecv + 1)

/-- Per-kind step-cost budget for the model-state composition reductions under `bhQueryKind`:
clamps session and key table scans at the online count `M_on = min b.q_on b.q_total`
(`Q_on = M_on + qStart + qDR`), adds logarithmic random-oracle table lookup/insert cost across at
most `M_ro + 2 * Q_on + 1` entries (`M_ro = min b.q_ro b.q_total`), and retains the post-game
`allTestedSessionsFresh` pass. -/
def bhE2ECostBudgetByKindN (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) : ℕ :=
  let M_on := min b.q_on b.q_total
  let M_ro := min b.q_ro b.q_total
  let Q_on := M_on + qStart + qDR
  let nId := min M_on S.N_id
  let nSpk := min M_on S.N_spk_tot
  let nOpk := min M_on S.N_opk_tot
  let nSend := min M_on S.N_send_tot
  let nRecv := min M_on S.N_recv_tot
  let nInst := min qStart nSend
  2 ^ 10 * (Q_on + 1) *
      (M_on + nOpk + nInst + qInst + Nat.log 2 qep +
        10 * (nId + nSpk + nSend + nRecv) + maxForwardJumps + ℓ + 1) +
    2 ^ 13 * (M_ro + Q_on) * ((Nat.log 2 (M_ro + 2 * Q_on + 1) + 1) + 4) +
    2 ^ 13 * nInst * (nId + nSpk + nRecv + 1)

/-- Evaluate a coin-only stage-1 computation in `ProbComp` by answering unused SM queries with
`bhModelSmDefault`. -/
def stageOneAsProbComp {ℓ : ℕ} {PQC α : Type}
    (oa : OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes) α) :
    ProbComp α :=
  simulateQ
    (QueryImpl.ofLift unifSpec ProbComp +
      (QueryImpl.mk fun q => pure (bhModelSmDefault q) :
        QueryImpl (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes) ProbComp))
    oa


/-- Local `startDR sid` promotion step on `BHE2EDrvState S ℓ` against handshake oracle `ki`, used by
the reference model game `modelIface`. Returns `(none, { σ with st := st1 })` immediately when
`testSession sid` does not yield `.drKeyResp dk` (for concrete `pqxdhKeyIndImpl*`, `st1 = σ.st`),
without invoking `revealSpkSk` or sampling ratchet coins. -/
def compositionLocalStart {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (bMode? : Option Bool)
    (σ : BHE2EDrvState S ℓ) (sid : SignalPqxdh.SessionId S) :
    ProbComp (Option ℕ × BHE2EDrvState S ℓ) := do
  match bhE2EGuard σ sid with
  | none => return (none, σ)
  | some (_, _, (u, j)) =>
    match ← (ki (.testSession sid)).run σ.st with
    | (.drKeyResp dk, st1) =>
      let (kr2, st2) ← (ki (.revealSpkSk u j)).run st1
      let ac ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      return bhE2EFinishStartSpk C K bMode? { σ with st := st2 } sid (.drKeyResp dk) kr2 ac
    | (_, st1) => return (none, { σ with st := st1 })

end CryptoVerification.E2E
