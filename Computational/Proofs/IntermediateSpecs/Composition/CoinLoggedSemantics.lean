/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.ModelIface
public import Computational.Specifications.Assumptions.KeyInd1KeyReal
public import Computational.Specifications.Session.ComposedNative

/-!
# Send-Coin-Logged Multi-Session Model Semantics (`ModelKemFailProb`, `DEV-KFF1`)

**Checked by Lean.** Promoted Layer 2–4 headlines no longer use `ModelKemFailProb` (they assume
honest uniform SPQR V1 send coins and charge the advice-independent statistical bound
`2 * qDR * δ_spqr` via `MlKem.CorrectWith`; `DEV-KFF1`). This file retains the per-session-tagged
legacy coin-logged multi-session model experiment (`CoinLogM`, `bhE2EStepLocalSmCoinLogged`,
`bhE2EDrvImplWithCoinLogged`, `modelExpCoinLogged`, and `ModelKemFailProb`) for legacy Form-1 /
nested-bridge compatibility only.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open SignalPqxdh
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.E2E

/-! ## 3. Per-session send-coin-logged multi-session model experiment (`ModelKemFailProb`) -/

/-- `WriterT` monad accumulating session-tagged `(sessionIdx, coins)` 512-bit SPQR V1 send coins
over `ProbComp` (per-session tagged to avoid cross-session coin pooling). -/
abbrev CoinLogM : Type → Type := WriterT (List (ℕ × BitVec 512)) ProbComp

/-- Monadic wrapper around `sm` tagging each send coin with its promoted session index `i`. -/
def smSchemeTaggedCoinLogged {Key St Msg Coins RCoins C : Type} (i : ℕ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) :
    SMSchemeRM (WriterT (List (ℕ × Coins)) ProbComp) Key St Msg Coins RCoins C where
  initA := sm.initA
  initB := sm.initB
  send st m r := do
    MonadWriter.tell [(i, r)]
    return sm.send st m r
  receive st c rc := return sm.receive st c rc

/-- Extracts the ordered list of send coins emitted by session `i` from a session-tagged coin log. -/
def perSessionCoinLog (i : ℕ) (log : List (ℕ × BitVec 512)) : List (BitVec 512) :=
  (log.filter (fun p => p.1 == i)).map Prod.snd

/-- Returns `true` iff some individual promoted session's own 64-byte SPQR V1 send tapes trigger
`K.KemFailBad` (strictly per-session; never pairs tapes across distinct sessions). -/
def modelCoinLogBad (K : MlKem) (log : List (ℕ × BitVec 512)) : Bool :=
  (log.map Prod.fst).any fun i =>
    K.KemFailBad ((perSessionCoinLog i log).map coinBytes)

/-- Send-coin-logged counterpart of `bhE2EStepLocalSm` (`Game/BinaryHarnessNative.lean`). -/
def bhE2EStepLocalSmCoinLogged {S : Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (q : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    CoinLogM (BHE2ESmResp ℓ × BHE2EDrvState S ℓ) := do
  if !bhE2EDrvInstClean σ i then return ((none, none, none), σ)
  else
    match σ.insts[i]?, σ.instMeta[i]? with
    | some d, some im =>
      if !im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d then
        let imCorr := { im with bobAccepted := true, ikACorrAtAccept := true }
        return ((none, none, none), { σ with instMeta := σ.instMeta.set i imCorr })
      else
        match d.gs with
        | none => return ((none, none, none), σ)
        | some gs =>
          let spqr := spqrV1SessionUniformCoins C.F K
          let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
          let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
          let runStd (q' : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
              (σ0 : BHE2EDrvState S ℓ) : CoinLogM (BHE2ESmResp ℓ × BHE2EDrvState S ℓ) := do
            let (r, gs') ← (oracleImplRM (smSchemeTaggedCoinLogged i sch) (2 + 1) qep cfg q').run gs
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

/-- Send-coin-logged counterpart of `bhE2EDrvImplWith` (`Game/ModelIface.lean`). -/
def bhE2EDrvImplWithCoinLogged {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ) CoinLogM) := QueryImpl.mk fun q =>
  match q with
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σ ← get
    if !bhDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← StateT.lift (liftM ((ki kq).run σ.st))
      set (bhE2EMirror { σ with st := st' } kq kr)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σ ← get
    let (idx?, σ') ← StateT.lift (liftM (compositionLocalStart ki C K (some σ.b) σ sid))
    set σ'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σ ← get
    let (sr, σ') ← StateT.lift (bhE2EStepLocalSmCoinLogged C K qep decT encT σ i sq)
    set σ'
    return bhUnpackSmResp sq sr

/-- Per-session send-coin-logged multi-session model experiment matching `modelIface` (`secb = true`). -/
def modelExpCoinLogged {Pt : Type} (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    ProbComp (Bool × List (ℕ × BitVec 512)) :=
  WriterT.run do
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let (b', σ) ← (simulateQ (bhE2EDrvImplWithCoinLogged P ki C K qep decT encT) B).run
      { b := b, st := KeyIndState.empty S true }
    if !allTestedSessionsFresh P σ.st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || bhE2EDrvWon σ b)

/-- Probability that some single promoted session's ordered 64-byte SPQR V1 send tapes in
`modelExpCoinLogged` trigger `K.KemFailBad` (strictly per-session; no cross-session pooling). -/
noncomputable def ModelKemFailProb {Pt : Type} (S : Setup) (P : Primitives)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool) : ℝ≥0∞ :=
  Pr{let z ← modelExpCoinLogged S P (pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
      (modelAdvRun A)}[modelCoinLogBad K z.2 = true]

end CryptoVerification.E2E.Abstract
