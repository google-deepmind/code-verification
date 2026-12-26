/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElf
public import Computational.Proofs.LegacySpec.Session.StatementSession
public import Computational.Specifications.Game.ModelIface
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
# Parametric Per-Session Halt Tracker and Online Coin-Log Coupling

Defines `SessionHaltTracker`, `ValidSessionHaltTracker`, `AgreeInv`, and the coupled
coin-logged and session-tracked R-game and E2E oracles for `MainHaltedOnline`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.MainHaltedCoupling

open scoped ENNReal
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoGames.SM (
  Adversary ConfigR GameState RecvResult corrR deliverR initState injectR samIfNec
)
open CryptoVerification.E2E (
  BHE2EDrvState BHE2ESmResp BHModelInst Bytes ModelDriverInstanceMeta SMSchemeRM SampledSessionKey
  allTestedSessionsFresh bhDecodePreKeyMsgE bhDrvKiQueryOk bhE2EDrvInstClean bhE2EDrvWon
  bhE2EFinishStartSpk bhE2EGuard bhE2EInstIkACorr bhE2EMirror bhExpectedPreKeyMsg bhHdrOfPreKeyMsg
  bhInitRegId bhIsBobAcceptSMResp bhIsBobRecvSMQuery bhKeySOf bhKiRefusedByInstMeta bhPackSmResp
  bhTargetGameSpec bhUnpackSmResp challRM compositionLocalStart configRefuseEarlyBobCorr deliverRM
  injectRM liftStateT oracleImplRM paramsIdsWithSpqr sessionSchemeFixedSpk shortCiphertext
  smSchemeCoinLogged transmitRM wirePrekey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open MeasureTheory (Measure ae_iff lintegral_congr lintegral_congr_ae lintegral_indicator)

/-! ## Monotone bad-log predicates and `SessionHaltTracker` -/

/-- Monotone-sticky (`false`-prefix-closed) boolean log predicate. -/
structure ValidBadLog {α : Type} (badLog : List α → Bool) : Prop where
  nil_false : badLog [] = false
  append_left_false : ∀ (w w' : List α), badLog (w ++ w') = false → badLog w = false

theorem ValidBadLog.snoc_false {α : Type} {badLog : List α → Bool} (h : ValidBadLog badLog)
    (w : List α) (x : α) (hx : badLog (w ++ [x]) = false) : badLog w = false :=
  h.append_left_false w [x] hx

abbrev kemFailBadLog (K : MlKem) (w : List (BitVec 512)) : Bool :=
  K.KemFailBad (w.map coinBytes)

theorem kemFailBad_eq_false_of_subset (K : MlKem) {t₁ t₂ : List Bytes}
    (hsub : ∀ x ∈ t₁, x ∈ t₂) (h₂ : K.KemFailBad t₂ = false) :
    K.KemFailBad t₁ = false := by
  simp only [MlKem.KemFailBad, List.any_eq_false, Bool.not_eq_true] at h₂ ⊢
  exact fun a ha b hb => h₂ a (hsub a ha) b (hsub b hb)

theorem kemFailBadLog_eq_false_of_subset (K : MlKem) {w₁ w₂ : List (BitVec 512)}
    (hsub : ∀ c ∈ w₁, c ∈ w₂) (h₂ : kemFailBadLog K w₂ = false) :
    kemFailBadLog K w₁ = false :=
  kemFailBad_eq_false_of_subset K (fun _ hx => by
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact List.mem_map.mpr ⟨c, hsub c hc, rfl⟩) h₂

theorem validBadLog_kemFailBadLog (K : MlKem) : ValidBadLog (kemFailBadLog K) where
  nil_false := by simp [kemFailBadLog, MlKem.KemFailBad]
  append_left_false w w' h :=
    kemFailBadLog_eq_false_of_subset K (fun c hc => List.mem_append_left w' hc) h

/-- Per-session deterministic R-game halt tracker over state `τ`. -/
structure SessionHaltTracker (St Msg Coins C Key τ : Type) where
  init : Key → τ
  checkSend : GameState St Msg C → Party → Coins → τ → Bool × τ
  commitSend : GameState St Msg C → Party → Coins → C → τ → τ
  onDeliver : GameState St Msg C → Party → C → Option (RecvResult Msg) → τ → τ

/-- Soundness invariant connecting `T : SessionHaltTracker` to global `badGlobal`. -/
structure ValidSessionHaltTracker {St Msg Coins C Key τ : Type}
    (badGlobal : List Coins → Bool) (T : SessionHaltTracker St Msg Coins C Key τ)
    (TrInv : τ → List Coins → Prop) : Prop where
  inv_init : ∀ (k : Key) (gLog : List Coins), TrInv (T.init k) gLog
  inv_mono : ∀ {tr : τ} {gLog : List Coins} (c : Coins), TrInv tr gLog → TrInv tr (gLog ++ [c])
  inv_deliver : ∀ s₀ P c res {tr : τ} {gLog : List Coins},
    TrInv tr gLog → TrInv (T.onDeliver s₀ P c res tr) gLog
  send_good : ∀ s₁ P coins {tr : τ} {gLog : List Coins}, TrInv tr gLog →
    (badGlobal (gLog ++ [coins]) = false → (T.checkSend s₁ P coins tr).1 = false) ∧
    TrInv (T.checkSend s₁ P coins tr).2 (gLog ++ [coins]) ∧
    ∀ ct : C, TrInv (T.commitSend s₁ P coins ct tr) (gLog ++ [coins])

def coinLogSessionTracker {St Msg Coins C Key : Type} (badLog : List Coins → Bool) :
    SessionHaltTracker St Msg Coins C Key (List Coins) where
  init _ := []
  checkSend _ _ coins log := let log' := log ++ [coins]; (badLog log', log')
  commitSend _ _ coins _ log := log ++ [coins]
  onDeliver _ _ _ _ log := log

def smSchemeTrackState {τ Key St Msg Coins RCoins C : Type}
    (sm : SMSchemeR Key St Msg Coins RCoins C) :
    SMSchemeRM (StateT τ ProbComp) Key St Msg Coins RCoins C where
  initA := sm.initA
  initB := sm.initB
  send st m r := pure (sm.send st m r)
  receive st c rc := pure (sm.receive st c rc)

/-- Online-halted `transmit` oracle driven by `T : SessionHaltTracker`. -/
@[expose] def transmitRSessionTracked {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Option Coins) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT τ ProbComp)) :=
  QueryImpl.mk fun ⟨P, m, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      let tr₀ ← StateT.lift get
      let (isBad, trHalt) := T.checkSend s₁ P coins tr₀
      if isBad then
        StateT.lift (set trHalt)
        return none
      else
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)
        StateT.lift (set (T.commitSend s₁ P coins out.2 tr₀))
        return some out.2

/-- Online-halted `chall` oracle driven by `T : SessionHaltTracker`. -/
@[expose] def challRSessionTracked {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT τ ProbComp)) :=
  QueryImpl.mk fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)) then return none
      let tr₀ ← StateT.lift get
      let (isBad, trHalt) := T.checkSend s₁ P coins tr₀
      if isBad then
        StateT.lift (set trHalt)
        return none
      else
        let m := (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)
        StateT.lift (set (T.commitSend s₁ P coins out.2 tr₀))
        return some out.2

/-- `deliver` oracle driven by `T : SessionHaltTracker`: runs `deliverR` and passively updates `τ`. -/
@[expose] def deliverRSessionTracked {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
      (StateT (GameState St Msg C) (StateT τ ProbComp)) :=
  QueryImpl.mk fun ⟨P, c⟩ => do
    let s₀ ← get
    let tr₀ ← StateT.lift get
    let res ← liftStateT (deliverR sm cfg (P, c))
    StateT.lift (set (T.onDeliver s₀ P c res tr₀))
    return res

/-- Full R-game oracle handler driven by `T : SessionHaltTracker`. -/
@[expose] def oracleImplRSessionTracked {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (CryptoGames.SM.spec St Msg Coins C)
      (StateT (GameState St Msg C) (StateT τ ProbComp)) :=
  transmitRSessionTracked T sm Δ qep cfg + challRSessionTracked T sm Δ qep cfg +
    deliverRSessionTracked T sm cfg +
    ((QueryImpl.mk fun q => liftStateT (injectR sm Δ qep cfg q)) :
      QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
        (StateT (GameState St Msg C) (StateT τ ProbComp))) +
    ((QueryImpl.mk fun P => liftStateT (corrR cfg P)) :
      QueryImpl (Party →ₒ Option St)
        (StateT (GameState St Msg C) (StateT τ ProbComp)))

/-- Single-session halted `SM.gameR` driven by `T : SessionHaltTracker`. -/
def gameRSessionTracked {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    [SampleableType RCoins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg Coins C) : ProbComp (Bool × τ) := do
  let b ← $ᵗ Bool
  let k ← $ᵗ Key
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT τ ProbComp)) +
    oracleImplRSessionTracked T sm Δ qep cfg
  (StateT.run · (T.init k)) do
    let (b', s) ← (simulateQ impl A).run (initState sm.sendPart k b)
    return (b == b' || s.win)

/-- Promotion step on `BHE2EDrvState S ℓ × List τ` initializing `initTrack kS` on success. -/
@[expose] def bhE2ELocalStartSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (initTrack : SampledSessionKey → τ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    (σH : BHE2EDrvState S ℓ × List τ) (sid : SignalPqxdh.SessionId S) :
    ProbComp (Option ℕ × (BHE2EDrvState S ℓ × List τ)) := do
  let σ := σH.1
  match bhE2EGuard σ sid with
  | none => return (none, σH)
  | some (_, _, (u, j)) =>
    match ← (ki (.testSession sid)).run σ.st with
    | (.drKeyResp dk, st1) =>
      let (kr2, st2) ← (ki (.revealSpkSk u j)).run st1
      let ac ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let (idx?, σ') := bhE2EFinishStartSpk C K bMode? { σ with st := st2 } sid (.drKeyResp dk) kr2 ac
      let tracks' := match idx? with
        | some _ => σH.2 ++ [initTrack (bhKeySOf dk ac)]
        | none => σH.2
      return (idx?, (σ', tracks'))
    | (_, st1) => return (none, ({ σ with st := st1 }, σH.2))

/-- Pure wire-query unwrapping shared by `bhE2EStepLocalSm` variants. -/
@[expose] def bhDecodeSmWireQuery {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (im : ModelDriverInstanceMeta S) (d : BHModelInst S ℓ)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    Option (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
  match q with
  | .inl (.inl (.inr (.A, c))) =>
    if (bhDecodePreKeyMsgE c).isSome then none else some q
  | .inl (.inr (.A, c)) =>
    if (bhDecodePreKeyMsgE c).isSome then none else some q
  | .inl (.inl (.inr (.B, c))) =>
    if !im.bobAccepted then
      match bhDecodePreKeyMsgE c with
      | some m =>
        if c == wirePrekey ::
            (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr m.inner).bytes then
          some (.inl (.inl (.inr (.B, m.inner))))
        else none
      | none => none
    else
      match bhDecodePreKeyMsgE c with
      | some m =>
        if bhHdrOfPreKeyMsg m == d.hdr then
          some (.inl (.inl (.inr (.B, m.inner))))
        else none
      | none => some (.inl (.inl (.inr (.B, c))))
  | .inl (.inr (.B, c)) =>
    if !im.bobAccepted then none
    else
      match bhDecodePreKeyMsgE c with
      | some m =>
        if bhHdrOfPreKeyMsg m == d.hdr && shortCiphertext c &&
           decide (m.inner.length + 2048 < 2 ^ 32) then
          some (.inl (.inr (.B, m.inner)))
        else none
      | none => some (.inl (.inr (.B, c)))
  | _ => some q

/-- Per-session SM step on `BHE2EDrvState S ℓ × List τ` driven by `T : SessionHaltTracker`. -/
@[expose] def bhE2EStepLocalSmSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List τ)) := do
  let σ := σH.1
  let tracks := σH.2
  if !bhE2EDrvInstClean σ i then return ((none, none, none), σH)
  else
    match σ.insts[i]?, σ.instMeta[i]? with
    | some d, some im =>
      if !im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d then
        let imCorr := { im with bobAccepted := true, ikACorrAtAccept := true }
        let σ' := { σ with instMeta := σ.instMeta.set i imCorr }
        return ((none, none, none), (σ', tracks))
      else
        match d.gs with
        | none => return ((none, none, none), σH)
        | some gs =>
          let spqr := spqrV1SessionUniformCoins C.F K
          let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
          let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
          let runTr (q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
              (σ0 : BHE2EDrvState S ℓ) : ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List τ)) := do
            let tr₀ := (tracks[i]?).getD (T.init default)
            let ((r, gs'), tr') ←
              ((oracleImplRSessionTracked T sch (2 + 1) qep cfg q').run gs).run tr₀
            let accepted := bhIsBobAcceptSMResp q' r
            let im' := if !im.bobAccepted && accepted then
                { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ0 d }
              else im
            let σ1 := { σ0 with insts := σ0.insts.set i { d with gs := some gs' },
                                instMeta := σ0.instMeta.set i im' }
            return (bhPackSmResp q' r, (σ1, tracks.set i tr'))
          match bhDecodeSmWireQuery im d q with
          | none => return ((none, none, none), σH)
          | some q' => runTr q' σ
    | _, _ => return ((none, none, none), σH)

/-- Per-session `SessionHaltTracker`-driven E2E model query implementation. -/
@[expose] def bhE2EDrvImplWithSessionTracked {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ × List τ) ProbComp) := QueryImpl.mk fun q =>
  match q with
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σH ← get
    let σ := σH.1
    if !bhDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← liftM ((ki kq).run σ.st)
      set (bhE2EMirror { σ with st := st' } kq kr, σH.2)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σH ← get
    let (idx?, σH') ← liftM (bhE2ELocalStartSessionTracked T.init ki C K (some σH.1.b) σH sid)
    set σH'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σH ← get
    let (sr, σH') ← liftM (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)
    set σH'
    return bhUnpackSmResp sq sr

/-- Per-session `SessionHaltTracker`-driven E2E model experiment. -/
@[expose] def bhE2EExpWithKiSessionTracked {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (b', σH) ← (simulateQ (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT) B).run
    ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])
  if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
  else return (b' == b || bhE2EDrvWon σH.1 b)

/-! ## Global send-coin-logged E2E experiment -/

abbrev CoinLogM : Type → Type := WriterT (List (BitVec 512)) ProbComp

@[expose] def bhE2EStepLocalSmCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    CoinLogM (BHE2ESmResp ℓ × BHE2EDrvState S ℓ) := do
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
          let spqr := spqrV1SessionUniformCoins C.F K
          let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
          let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
          let runStd (q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
              (σ0 : BHE2EDrvState S ℓ) : CoinLogM (BHE2ESmResp ℓ × BHE2EDrvState S ℓ) := do
            let (r, gs') ← (oracleImplRM (smSchemeCoinLogged sch) (2 + 1) qep cfg q').run gs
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

@[expose] def cliE2EDrvImplWithCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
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

/-- Send-coin-logged E2E model experiment. -/
@[expose] def cliE2EExpWithKiCoinLogged (secb : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let (b', σ) ← (simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) B).run
      { b := b, st := SignalPqxdh.KeyIndState.empty S secb }
    if !allTestedSessionsFresh P σ.st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || bhE2EDrvWon σ b)

/-! ## State-invariant online agreement (`AgreeInv`) and projections -/

structure PreservesInvBad {σ Coins α : Type}
    (good : List Coins → Prop) (Inv : σ → List Coins → Prop)
    (m : StateT σ (StateT (List Coins) ProbComp) α) : Prop where
  pres_bad : ∀ s gLog, ¬ good gLog → ∀ z ∈ support ((m.run s).run gLog), ¬ good z.2
  pres_inv : ∀ s gLog, Inv s gLog → ∀ z ∈ support ((m.run s).run gLog), Inv z.1.2 z.2

structure AgreeInv {σ Coins α : Type}
    (good : List Coins → Prop) (Inv : σ → List Coins → Prop)
    (m₁ m₂ : StateT σ (StateT (List Coins) ProbComp) α) : Prop where
  pres₁ : PreservesInvBad good Inv m₁
  pres₂ : PreservesInvBad good Inv m₂
  agree : ∀ s gLog, Inv s gLog → good gLog → ∀ p : (α × σ) × List Coins → Prop,
    Pr{let z ← (m₁.run s).run gLog}[p z ∧ good z.2] =
      Pr{let z ← (m₂.run s).run gLog}[p z ∧ good z.2]

/-- Measure-restriction bind coupling for two `ProbComp` computations whose supports satisfy `inv`
and whose continuations preserve `¬ good'` once `good` fails. -/
theorem prEvent_bind_eq_of_inv_good {α β : Type}
    {m₁ m₂ : ProbComp α} {k₁ k₂ : α → ProbComp β}
    {inv good : α → Prop} {good' : β → Prop} {p : β → Prop}
    (hinv₁ : ∀ x ∈ support m₁, inv x) (hinv₂ : ∀ x ∈ support m₂, inv x)
    (hbad₁ : ∀ x, inv x → ¬ good x → ∀ z ∈ support (k₁ x), ¬ good' z)
    (hbad₂ : ∀ x, inv x → ¬ good x → ∀ z ∈ support (k₂ x), ¬ good' z)
    (hm : ∀ q : α → Prop,
      Pr{let x ← m₁}[q x ∧ good x] = Pr{let x ← m₂}[q x ∧ good x])
    (hk : ∀ x, inv x → good x →
      Pr{let z ← k₁ x}[p z ∧ good' z] = Pr{let z ← k₂ x}[p z ∧ good' z]) :
    Pr{let z ← m₁ >>= k₁}[p z ∧ good' z] = Pr{let z ← m₂ >>= k₂}[p z ∧ good' z] := by
  let _ : MeasurableSpace α := ⊤
  let G : Set α := {x | inv x ∧ good x}
  let F (k : α → ProbComp β) (x : α) : ℝ≥0∞ := Pr{let z ← k x}[p z ∧ good' z]
  have hae (m : ProbComp α) (k : α → ProbComp β)
      (hinv : ∀ x ∈ support m, inv x)
      (hbad : ∀ x, inv x → ¬ good x → ∀ z ∈ support (k x), ¬ good' z) :
      ∀ᵐ x ∂𝒟[m], F k x = G.indicator (F k) x := by
    have hsupp : ∀ᵐ x ∂𝒟[m], x ∈ support m := by
      rw [ae_iff]
      change 𝒟[m] {x | x ∉ support m} = 0
      rw [← prEvent_eq_evalDist_of_discrete]
      exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ hx hnot => hnot hx
    filter_upwards [hsupp] with x hx
    have hix : inv x := hinv x hx
    by_cases hgx : good x
    · exact (Set.indicator_of_mem (show x ∈ G from ⟨hix, hgx⟩) (F k)).symm
    · rw [Set.indicator_of_notMem (show x ∉ G from fun h => hgx h.2)]
      exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨_, hg'⟩ =>
        hbad x hix hgx z hz hg'
  have hFG : ∀ x : α, G.indicator (F k₁) x = G.indicator (F k₂) x := fun x => by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact hk x hx.1 hx.2
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hrestrict : 𝒟[m₁].restrict G = 𝒟[m₂].restrict G := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    have hSet : A ∩ G = {x | (x ∈ A ∧ inv x) ∧ good x} :=
      Set.ext fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hSet, ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
    exact hm fun x => x ∈ A ∧ inv x
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  change ∫⁻ x, F k₁ x ∂𝒟[m₁] = ∫⁻ x, F k₂ x ∂𝒟[m₂]
  calc ∫⁻ x, F k₁ x ∂𝒟[m₁]
      = ∫⁻ x, G.indicator (F k₁) x ∂𝒟[m₁] := lintegral_congr_ae (hae m₁ k₁ hinv₁ hbad₁)
    _ = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₁] := lintegral_congr hFG
    _ = ∫⁻ x, F k₂ x ∂(𝒟[m₁].restrict G) := lintegral_indicator MeasurableSet.of_discrete _
    _ = ∫⁻ x, F k₂ x ∂(𝒟[m₂].restrict G) := by rw [hrestrict]
    _ = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₂] := (lintegral_indicator MeasurableSet.of_discrete _).symm
    _ = ∫⁻ x, F k₂ x ∂𝒟[m₂] := (lintegral_congr_ae (hae m₂ k₂ hinv₂ hbad₂)).symm

theorem PreservesInvBad.pure {σ Coins α : Type}
    (good : List Coins → Prop) (Inv : σ → List Coins → Prop) (a : α) :
    PreservesInvBad good Inv (pure a : StateT σ (StateT (List Coins) ProbComp) α) where
  pres_bad s gLog hbad z hz := by
    change z ∈ support (Pure.pure ((a, s), gLog)) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hbad
  pres_inv s gLog hinv z hz := by
    change z ∈ support (Pure.pure ((a, s), gLog)) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hinv

theorem PreservesInvBad.bind {σ Coins α β : Type}
    {good : List Coins → Prop} {Inv : σ → List Coins → Prop}
    {m : StateT σ (StateT (List Coins) ProbComp) α}
    {k : α → StateT σ (StateT (List Coins) ProbComp) β}
    (hm : PreservesInvBad good Inv m) (hk : ∀ a, PreservesInvBad good Inv (k a)) :
    PreservesInvBad good Inv (m >>= k) where
  pres_bad s gLog hbad z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩
    exact (hk x.1.1).pres_bad x.1.2 x.2 (hm.pres_bad s gLog hbad x hx) z hz
  pres_inv s gLog hinv z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩
    exact (hk x.1.1).pres_inv x.1.2 x.2 (hm.pres_inv s gLog hinv x hx) z hz

theorem AgreeInv.refl {σ Coins α : Type} {good : List Coins → Prop} {Inv : σ → List Coins → Prop}
    {m : StateT σ (StateT (List Coins) ProbComp) α} (hm : PreservesInvBad good Inv m) :
    AgreeInv good Inv m m := ⟨hm, hm, fun _ _ _ _ _ => rfl⟩

theorem AgreeInv.pure {σ Coins α : Type} (good : List Coins → Prop) (Inv : σ → List Coins → Prop)
    (a : α) : AgreeInv good Inv (pure a : StateT σ (StateT (List Coins) ProbComp) α) (pure a) :=
  AgreeInv.refl (PreservesInvBad.pure good Inv a)

theorem AgreeInv.get {σ Coins : Type} (good : List Coins → Prop) (Inv : σ → List Coins → Prop) :
    AgreeInv good Inv (get : StateT σ (StateT (List Coins) ProbComp) σ) get :=
  AgreeInv.refl
    { pres_bad := fun s gLog hbad z hz => by
        change z ∈ support (Pure.pure ((s, s), gLog)) at hz
        rw [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hbad
      pres_inv := fun s gLog hinv z hz => by
        change z ∈ support (Pure.pure ((s, s), gLog)) at hz
        rw [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hinv }

theorem AgreeInv.bind {σ Coins α β : Type} {good : List Coins → Prop} {Inv : σ → List Coins → Prop}
    {m₁ m₂ : StateT σ (StateT (List Coins) ProbComp) α}
    {k₁ k₂ : α → StateT σ (StateT (List Coins) ProbComp) β}
    (hm : AgreeInv good Inv m₁ m₂) (hk : ∀ a, AgreeInv good Inv (k₁ a) (k₂ a)) :
    AgreeInv good Inv (m₁ >>= k₁) (m₂ >>= k₂) where
  pres₁ := PreservesInvBad.bind hm.pres₁ fun a => (hk a).pres₁
  pres₂ := PreservesInvBad.bind hm.pres₂ fun a => (hk a).pres₂
  agree s gLog hinv hgood p := by
    simp only [StateT.run_bind]
    exact prEvent_bind_eq_of_inv_good
      (inv := fun x : (α × σ) × List Coins => Inv x.1.2 x.2)
      (good := fun x : (α × σ) × List Coins => good x.2)
      (good' := fun z : (β × σ) × List Coins => good z.2)
      (hm.pres₁.pres_inv s gLog hinv)
      (hm.pres₂.pres_inv s gLog hinv)
      (fun x _ hxg => (hk x.1.1).pres₁.pres_bad x.1.2 x.2 hxg)
      (fun x _ hxg => (hk x.1.1).pres₂.pres_bad x.1.2 x.2 hxg)
      (hm.agree s gLog hinv hgood)
      (fun x hxinv hxg => (hk x.1.1).agree x.1.2 x.2 hxinv hxg p)

theorem AgreeInv.simulateQ {σ Coins ι : Type} {ospec : OracleSpec ι}
    {good : List Coins → Prop} {Inv : σ → List Coins → Prop}
    (impl₁ impl₂ : QueryImpl ospec (StateT σ (StateT (List Coins) ProbComp)))
    (himpl : ∀ t, AgreeInv good Inv (impl₁ t) (impl₂ t)) {α : Type} (oa : OracleComp ospec α) :
    AgreeInv good Inv (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact AgreeInv.pure good Inv a
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact AgreeInv.bind (himpl t) ih

@[expose] def ProjectsToLogged {σ τ Coins α : Type}
    (m₁ : StateT (σ × List τ) (StateT (List Coins) ProbComp) α)
    (m₀ : StateT σ (WriterT (List Coins) ProbComp) α) : Prop :=
  ∀ (s : σ) (tracks : List τ) (gLog : List Coins),
    (fun z => ((z.1.1, z.1.2.1), z.2)) <$> ((m₁.run (s, tracks)).run gLog) =
      (fun zw => (zw.1, gLog ++ zw.2)) <$> (m₀.run s).run

theorem ProjectsToLogged.pure {σ τ Coins α : Type} (a : α) :
    ProjectsToLogged (σ := σ) (τ := τ) (Coins := Coins) (pure a) (pure a) := by
  intro s tracks gLog
  change (fun z => ((z.1.1, z.1.2.1), z.2)) <$>
      (Pure.pure ((a, (s, tracks)), gLog) : ProbComp _) =
    (fun zw => (zw.1, gLog ++ zw.2)) <$> (Pure.pure ((a, s), []) : ProbComp _)
  simp

theorem ProjectsToLogged.bind {σ τ Coins α β : Type}
    {m₁ : StateT (σ × List τ) (StateT (List Coins) ProbComp) α}
    {m₀ : StateT σ (WriterT (List Coins) ProbComp) α}
    {k₁ : α → StateT (σ × List τ) (StateT (List Coins) ProbComp) β}
    {k₀ : α → StateT σ (WriterT (List Coins) ProbComp) β}
    (hm : ProjectsToLogged m₁ m₀) (hk : ∀ a, ProjectsToLogged (k₁ a) (k₀ a)) :
    ProjectsToLogged (m₁ >>= k₁) (m₀ >>= k₀) := by
  intro s tracks gLog
  simp only [StateT.run_bind, WriterT.run_bind]
  rw [map_eq_bind_pure_comp, bind_assoc]
  conv_lhs => arg 2; ext z; rw [← map_eq_bind_pure_comp, hk z.1.1 z.1.2.1 z.1.2.2 z.2]
  have hm_eq := hm s tracks gLog
  rw [map_eq_bind_pure_comp] at hm_eq
  calc ((m₁.run (s, tracks)).run gLog >>= fun z =>
          (fun zw => (zw.1, z.2 ++ zw.2)) <$> ((k₀ z.1.1).run z.1.2.1).run)
      = (((m₁.run (s, tracks)).run gLog >>=
            (Pure.pure ∘ fun z => ((z.1.1, z.1.2.1), z.2))) >>= fun y =>
          (fun zw => (zw.1, y.2 ++ zw.2)) <$> ((k₀ y.1.1).run y.1.2).run) := by simp [bind_assoc]
    _ = (((fun zw => (zw.1, gLog ++ zw.2)) <$> (m₀.run s).run) >>= fun y =>
          (fun zw => (zw.1, y.2 ++ zw.2)) <$> ((k₀ y.1.1).run y.1.2).run) := by rw [hm_eq]
    _ = (fun zw => (zw.1, gLog ++ zw.2)) <$> ((m₀.run s).run >>= fun x =>
          (fun y => (y.1, x.2 ++ y.2)) <$> ((k₀ x.1.1).run x.1.2).run) := by
        simp [map_eq_bind_pure_comp, bind_assoc, List.append_assoc]

theorem ProjectsToLogged.simulateQ {σ τ Coins ι : Type} {ospec : OracleSpec ι}
    (impl₁ : QueryImpl ospec (StateT (σ × List τ) (StateT (List Coins) ProbComp)))
    (impl₀ : QueryImpl ospec (StateT σ (WriterT (List Coins) ProbComp)))
    (himpl : ∀ t, ProjectsToLogged (impl₁ t) (impl₀ t)) {α : Type} (oa : OracleComp ospec α) :
    ProjectsToLogged (simulateQ impl₁ oa) (simulateQ impl₀ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ProjectsToLogged.pure a
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact ProjectsToLogged.bind (himpl t) ih

@[expose] def ProjectsToHalted {σH Coins α : Type}
    (m₂ : StateT σH (StateT (List Coins) ProbComp) α) (mH : StateT σH ProbComp α) : Prop :=
  ∀ (s : σH) (gLog : List Coins), Prod.fst <$> ((m₂.run s).run gLog) = mH.run s

theorem ProjectsToHalted.pure {σH Coins α : Type} (a : α) :
    ProjectsToHalted (σH := σH) (Coins := Coins) (pure a) (pure a) := by
  intro s gLog
  change Prod.fst <$> (Pure.pure ((a, s), gLog) : ProbComp _) = Pure.pure (a, s)
  simp

theorem ProjectsToHalted.bind {σH Coins α β : Type}
    {m₂ : StateT σH (StateT (List Coins) ProbComp) α} {mH : StateT σH ProbComp α}
    {k₂ : α → StateT σH (StateT (List Coins) ProbComp) β} {kH : α → StateT σH ProbComp β}
    (hm : ProjectsToHalted m₂ mH) (hk : ∀ a, ProjectsToHalted (k₂ a) (kH a)) :
    ProjectsToHalted (m₂ >>= k₂) (mH >>= kH) := by
  intro s gLog
  simp only [StateT.run_bind]
  rw [map_eq_bind_pure_comp, bind_assoc]
  conv_lhs => arg 2; ext z; rw [← map_eq_bind_pure_comp, hk z.1.1 z.1.2 z.2]
  have hm_eq := hm s gLog
  rw [map_eq_bind_pure_comp] at hm_eq
  calc ((m₂.run s).run gLog >>= fun z => (kH z.1.1).run z.1.2)
      = (((m₂.run s).run gLog >>= (Pure.pure ∘ Prod.fst)) >>= fun x => (kH x.1).run x.2) := by
        simp [bind_assoc]
    _ = (mH.run s >>= fun x => (kH x.1).run x.2) := by rw [hm_eq]

theorem ProjectsToHalted.simulateQ {σH Coins ι : Type} {ospec : OracleSpec ι}
    (impl₂ : QueryImpl ospec (StateT σH (StateT (List Coins) ProbComp)))
    (implH : QueryImpl ospec (StateT σH ProbComp))
    (himpl : ∀ t, ProjectsToHalted (impl₂ t) (implH t)) {α : Type} (oa : OracleComp ospec α) :
    ProjectsToHalted (simulateQ impl₂ oa) (simulateQ implH oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ProjectsToHalted.pure a
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact ProjectsToHalted.bind (himpl t) ih

/-! ## Coupled session oracles -/

private local instance instLawfulMonadWriterTListCoin {Coins : Type} {M : Type → Type}
    [Monad M] [LawfulMonad M] : LawfulMonad (WriterT (List Coins) M) :=
  LawfulMonad.mk'
    (id_map := fun {_} _ => by
      ext
      simp)
    (pure_bind := fun {_ _} _ _ => by
      ext
      simp)
    (bind_assoc := fun {_ _ _} _ _ _ => by
      ext
      simp)
    (bind_pure_comp := fun {_ _} _ _ => by
      ext
      simp)

/-- `deliverRM` reduces to `liftStateT (deliverR sm cfg q)` whenever `smM.receive` is pure
and `liftM : ProbComp → M` preserves `pure` and `bind`. -/
theorem deliverRM_eq_liftStateT_of_pure_receive {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M]
    (hPure : ∀ {α : Type} (a : α), (liftM (pure a : ProbComp α) : M α) = pure a)
    (hBind : ∀ {α β : Type} (c : ProbComp α) (f : α → ProbComp β),
      (liftM (c >>= f) : M β) = liftM c >>= fun a => liftM (f a))
    {Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C)
    (smM : SMSchemeRM M Key St Msg Coins RCoins C)
    (hRecv : ∀ st c rc, smM.receive st c rc = pure (sm.receive st c rc))
    (cfg : ConfigR St Msg C) (q : Party × C) :
    deliverRM smM cfg q = liftStateT (deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩
  funext s
  change (deliverRM smM cfg (P, c)).run s = liftM ((deliverR sm cfg (P, c)).run s)
  unfold deliverRM deliverR
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.inTransit P.other c with
    | none => exact (hPure _).symm
    | some r =>
      dsimp only
      have hLiftG : ∀ {α : Type} (p : ProbComp α),
          (liftM p : StateT (GameState St Msg C) ProbComp α).run s =
            (p >>= fun a => pure (a, s)) := fun _ => rfl
      simp only [StateT.run_bind, StateT.run_lift, hLiftG, hBind, bind_assoc, pure_bind]
      congr 1
      funext rc
      rw [hRecv, pure_bind]
      rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
      · dsimp only
        cases (cfg.base.deliverWin && cfg.must s P r)
        · simpa only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
            pure_bind] using (hPure _).symm
        · simpa only [↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
            pure_bind] using (hPure _).symm
      · dsimp only
        cases (cfg.base.deliverWin && cfg.must s P r &&
            !(decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg))))
        · simpa only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind] using (hPure _).symm
        · simpa only [↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
            pure_bind] using (hPure _).symm
  · exact (hPure _).symm

/-- `injectRM` reduces to `liftStateT (injectR sm Δ qep cfg q)` whenever `smM.receive` is pure
and `liftM : ProbComp → M` preserves `pure` and `bind`. -/
theorem injectRM_eq_liftStateT_of_pure_receive {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M]
    (hPure : ∀ {α : Type} (a : α), (liftM (pure a : ProbComp α) : M α) = pure a)
    (hBind : ∀ {α β : Type} (c : ProbComp α) (f : α → ProbComp β),
      (liftM (c >>= f) : M β) = liftM c >>= fun a => liftM (f a))
    {Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C)
    (smM : SMSchemeRM M Key St Msg Coins RCoins C)
    (hRecv : ∀ st c rc, smM.receive st c rc = pure (sm.receive st c rc))
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : Party × C) :
    injectRM smM Δ qep cfg q = liftStateT (injectR sm Δ qep cfg q) := by
  rcases q with ⟨P, c⟩
  funext s
  change (injectRM smM Δ qep cfg (P, c)).run s = liftM ((injectR sm Δ qep cfg (P, c)).run s)
  unfold injectRM injectR
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hLiftG : ∀ {α : Type} (p : ProbComp α),
        (liftM p : StateT (GameState St Msg C) ProbComp α).run s =
          (p >>= fun a => pure (a, s)) := fun _ => rfl
    simp only [StateT.run_bind, StateT.run_lift, hLiftG, hBind, bind_assoc, pure_bind]
    congr 1
    funext rc
    rw [hRecv, pure_bind]
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · exact (hPure _).symm
    · dsimp only
      split_ifs
      · exact (hPure _).symm
      · simpa only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] using
          (hPure _).symm
      · simpa only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] using
          (hPure _).symm
      · exact (hPure _).symm
  · exact (hPure _).symm

private theorem liftM_writer_pure {Coins α : Type} (a : α) :
    (liftM (pure a : ProbComp α) : WriterT (List Coins) ProbComp α) = pure a := by
  ext
  simp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]

private theorem liftM_writer_bind {Coins α β : Type} (c : ProbComp α) (f : α → ProbComp β) :
    (liftM (c >>= f) : WriterT (List Coins) ProbComp β) = liftM c >>= fun a => liftM (f a) := by
  ext
  simp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
    WriterT.run_bind, map_eq_bind_pure_comp, bind_assoc]

@[expose] def transmitLoggedTracked {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Option Coins) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp)) :=
  QueryImpl.mk fun ⟨P, m, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      let tg ← StateT.lift get
      let out := sm.send (s₁.st P) m coins
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)
      StateT.lift (set (T.commitSend s₁ P coins out.2 tg.1, tg.2 ++ [coins]))
      return some out.2

@[expose] def challLoggedTracked {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp)) :=
  QueryImpl.mk fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)) then return none
      let tg ← StateT.lift get
      let m := (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)
      let out := sm.send (s₁.st P) m coins
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)
      StateT.lift (set (T.commitSend s₁ P coins out.2 tg.1, tg.2 ++ [coins]))
      return some out.2

@[expose] def transmitHaltedLogged {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Option Coins) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp)) :=
  QueryImpl.mk fun ⟨P, m, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      let tg ← StateT.lift get
      let (isBad, trHalt) := T.checkSend s₁ P coins tg.1
      if isBad then
        StateT.lift (set (trHalt, tg.2 ++ [coins]))
        return none
      else
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)
        StateT.lift (set (T.commitSend s₁ P coins out.2 tg.1, tg.2 ++ [coins]))
        return some out.2

@[expose] def challHaltedLogged {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp)) :=
  QueryImpl.mk fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)) then return none
      let tg ← StateT.lift get
      let (isBad, trHalt) := T.checkSend s₁ P coins tg.1
      if isBad then
        StateT.lift (set (trHalt, tg.2 ++ [coins]))
        return none
      else
        let m := (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)
        StateT.lift (set (T.commitSend s₁ P coins out.2 tg.1, tg.2 ++ [coins]))
        return some out.2

@[expose] def deliverBothLogged {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
      (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp)) :=
  QueryImpl.mk fun ⟨P, c⟩ => do
    let s₀ ← get; let tg ← StateT.lift get
    let res ← liftStateT (deliverR sm cfg (P, c))
    StateT.lift (set (T.onDeliver s₀ P c res tg.1, tg.2))
    return res

@[expose] def oracleLoggedTracked {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (CryptoGames.SM.spec St Msg Coins C)
      (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp)) :=
  transmitLoggedTracked T sm Δ qep cfg + challLoggedTracked T sm Δ qep cfg +
    deliverBothLogged T sm cfg +
    ((QueryImpl.mk fun q => liftStateT (injectR sm Δ qep cfg q)) :
      QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
        (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp))) +
    ((QueryImpl.mk fun P => liftStateT (corrR cfg P)) :
      QueryImpl (Party →ₒ Option St)
        (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp)))

@[expose] def oracleHaltedLogged {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (CryptoGames.SM.spec St Msg Coins C)
      (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp)) :=
  transmitHaltedLogged T sm Δ qep cfg + challHaltedLogged T sm Δ qep cfg +
    deliverBothLogged T sm cfg +
    ((QueryImpl.mk fun q => liftStateT (injectR sm Δ qep cfg q)) :
      QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
        (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp))) +
    ((QueryImpl.mk fun P => liftStateT (corrR cfg P)) :
      QueryImpl (Party →ₒ Option St)
        (StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp)))

private theorem liftStateT_proj_writer {σ τ Coins α : Type} (x : StateT σ ProbComp α)
    (s : σ) (tr₀ : τ) (gLog : List Coins) :
    (fun z : (α × σ) × (τ × List Coins) => (z.1, z.2.2)) <$>
        (((liftStateT x : StateT σ (StateT (τ × List Coins) ProbComp) α).run s).run (tr₀, gLog)) =
      (fun zw => (zw.1, gLog ++ zw.2)) <$>
        ((liftStateT x : StateT σ (WriterT (List Coins) ProbComp) α).run s).run := by
  dsimp [liftStateT, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift,
    StateT.run, WriterT.liftTell, WriterT.run]
  simp [map_eq_bind_pure_comp, bind_assoc, List.append_nil]

private theorem liftStateT_proj_fst {σ τ Coins α : Type} (x : StateT σ ProbComp α)
    (s : σ) (tr₀ : τ) (gLog : List Coins) :
    (fun z : (α × σ) × (τ × List Coins) => (z.1, z.2.1)) <$>
        (((liftStateT x : StateT σ (StateT (τ × List Coins) ProbComp) α).run s).run (tr₀, gLog)) =
      ((liftStateT x : StateT σ (StateT τ ProbComp) α).run s).run tr₀ := by
  dsimp [liftStateT, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift,
    StateT.run]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem sendGuard_proj {St Msg Coins C τ ω : Type} [SampleableType Coins]
    {M₂ : Type → Type} [Monad M₂] [LawfulMonad M₂] [MonadLiftT ProbComp M₂]
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party) (r : Option Coins)
    (gs : GameState St Msg C) (tr₀ : τ) (gLog : List Coins)
    (π : (Option C × GameState St Msg C) × (τ × List Coins) → ω)
    (run₂ : M₂ (Option C × GameState St Msg C) → ProbComp ω)
    (hPure : run₂ (pure (none, gs)) = pure (π ((none, gs), (tr₀, gLog))))
    (hLift : ∀ (p : ProbComp (Coins × Bool)) (f : Coins × Bool → M₂ (Option C × GameState St Msg C)),
      run₂ (liftM p >>= f) = p >>= fun x => run₂ (f x))
    (k₁ : GameState St Msg C → GameState St Msg C → Coins × Bool →
      StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp) (Option C))
    (k₂ : GameState St Msg C → GameState St Msg C → Coins × Bool →
      StateT (GameState St Msg C) M₂ (Option C))
    (hk : ∀ s₁ cb,
      π <$> (((k₁ gs s₁ cb).run gs).run (tr₀, gLog)) = run₂ ((k₂ gs s₁ cb).run gs)) :
    π <$>
        (((do
          let s ← get
          if !(cfg.sendOK s P) then return none
          if s.win then return none
          let cb ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
          match s.epMgmt Δ qep P cb.2 with
          | none => return none
          | some s₁ => k₁ s s₁ cb :
          StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp) (Option C)).run gs).run (tr₀, gLog)) =
      run₂ ((do
        let s ← get
        if !(cfg.sendOK s P) then return none
        if s.win then return none
        let cb ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
        match s.epMgmt Δ qep P cb.2 with
        | none => return none
        | some s₁ => k₂ s s₁ cb :
        StateT (GameState St Msg C) M₂ (Option C)).run gs) := by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs P
  · simpa only [Bool.not_false, ↓reduceIte, StateT.run_pure, map_pure] using hPure.symm
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases gs.win
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc,
        pure_bind, hLift]
      dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind]
      congr 1
      funext cb
      cases gs.epMgmt Δ qep P cb.2 with
      | none => simpa only [StateT.run_pure, pure_bind, Function.comp_apply] using hPure.symm
      | some s₁ =>
        simpa only [map_eq_bind_pure_comp, Function.comp_apply] using hk s₁ cb
    · simpa only [↓reduceIte, StateT.run_pure, map_pure] using hPure.symm

theorem oracleLoggedTracked_proj {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (CryptoGames.SM.spec St Msg Coins C).Domain)
    (gs : GameState St Msg C) (tr₀ : τ) (gLog : List Coins) :
    (fun z => (z.1, z.2.2)) <$>
        (((oracleLoggedTracked T sm Δ qep cfg q).run gs).run (tr₀, gLog)) =
      (fun zw => (zw.1, gLog ++ zw.2)) <$>
        ((oracleImplRM (smSchemeCoinLogged sm) Δ qep cfg q).run gs).run := by
  let runW : WriterT (List Coins) ProbComp (Option C × GameState St Msg C) →
      ProbComp ((Option C × GameState St Msg C) × List Coins) :=
    fun m => (fun zw => (zw.1, gLog ++ zw.2)) <$> m.run
  have hPureW : runW (pure (none, gs)) = pure ((none, gs), gLog) := by
    simp [runW, WriterT.run_pure, List.append_nil]
  have hLiftW :
      ∀ (p : ProbComp (Coins × Bool))
        (f : Coins × Bool → WriterT (List Coins) ProbComp (Option C × GameState St Msg C)),
      runW (liftM p >>= f) = p >>= fun x => runW (f x) := fun p f => by
    dsimp [runW, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    simp [map_eq_bind_pure_comp, bind_assoc]
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change (fun z => (z.1, z.2.2)) <$>
        (((transmitLoggedTracked T sm Δ qep cfg (P, m, r)).run gs).run (tr₀, gLog)) =
      runW ((transmitRM (smSchemeCoinLogged sm) Δ qep cfg (P, m, r)).run gs)
    unfold transmitLoggedTracked transmitRM
    dsimp only
    refine sendGuard_proj (M₂ := WriterT (List Coins) ProbComp) Δ qep cfg P r gs tr₀ gLog
      (fun z => (z.1, z.2.2)) runW hPureW hLiftW _ _ fun s₁ cb => ?_
    simp [runW, smSchemeCoinLogged, StateT.run_bind, StateT.run_lift, StateT.run_get,
      StateT.run_set]
  · change (fun z => (z.1, z.2.2)) <$>
        (((challLoggedTracked T sm Δ qep cfg (P, m₀, m₁, r)).run gs).run (tr₀, gLog)) =
      runW ((challRM (smSchemeCoinLogged sm) Δ qep cfg (P, m₀, m₁, r)).run gs)
    unfold challLoggedTracked challRM
    dsimp only
    refine sendGuard_proj (M₂ := WriterT (List Coins) ProbComp) Δ qep cfg P r gs tr₀ gLog
      (fun z => (z.1, z.2.2)) runW hPureW hLiftW _ _ fun s₁ cb => ?_
    cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
    · simp [runW, smSchemeCoinLogged, StateT.run_bind, StateT.run_lift, StateT.run_get,
        StateT.run_set]
    · simp [runW, WriterT.run_pure, List.append_nil]
  · change (fun z => (z.1, z.2.2)) <$>
        (((deliverBothLogged T sm cfg (P, c)).run gs).run (tr₀, gLog)) =
      (fun zw => (zw.1, gLog ++ zw.2)) <$>
        ((deliverRM (smSchemeCoinLogged sm) cfg (P, c)).run gs).run
    rw [deliverRM_eq_liftStateT_of_pure_receive liftM_writer_pure liftM_writer_bind sm
      (smSchemeCoinLogged sm) (fun _ _ _ => rfl) cfg (P, c)]
    unfold deliverBothLogged
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind]
    dsimp [liftStateT, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift,
      StateT.run, WriterT.liftTell, WriterT.run]
    simp [map_eq_bind_pure_comp, bind_assoc, List.append_nil]
  · change (fun z => (z.1, z.2.2)) <$>
        (((liftStateT (injectR sm Δ qep cfg (P, c)) :
          StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp) _).run gs).run
          (tr₀, gLog)) =
      (fun zw => (zw.1, gLog ++ zw.2)) <$>
        ((injectRM (smSchemeCoinLogged sm) Δ qep cfg (P, c)).run gs).run
    rw [injectRM_eq_liftStateT_of_pure_receive liftM_writer_pure liftM_writer_bind sm
      (smSchemeCoinLogged sm) (fun _ _ _ => rfl) Δ qep cfg (P, c)]
    exact liftStateT_proj_writer _ gs tr₀ gLog
  · exact liftStateT_proj_writer (corrR cfg P) gs tr₀ gLog

theorem oracleHaltedLogged_proj {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (CryptoGames.SM.spec St Msg Coins C).Domain)
    (gs : GameState St Msg C) (tr₀ : τ) (gLog : List Coins) :
    (fun z => (z.1, z.2.1)) <$>
        (((oracleHaltedLogged T sm Δ qep cfg q).run gs).run (tr₀, gLog)) =
      ((oracleImplRSessionTracked T sm Δ qep cfg q).run gs).run tr₀ := by
  let runS : StateT τ ProbComp (Option C × GameState St Msg C) →
      ProbComp ((Option C × GameState St Msg C) × τ) :=
    fun m => m.run tr₀
  have hLiftS :
      ∀ (p : ProbComp (Coins × Bool))
        (f : Coins × Bool → StateT τ ProbComp (Option C × GameState St Msg C)),
      runS (liftM p >>= f) = p >>= fun x => runS (f x) := fun _ _ => by
    simp [runS, StateT.run_bind, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change (fun z => (z.1, z.2.1)) <$>
        (((transmitHaltedLogged T sm Δ qep cfg (P, m, r)).run gs).run (tr₀, gLog)) =
      runS ((transmitRSessionTracked T sm Δ qep cfg (P, m, r)).run gs)
    unfold transmitHaltedLogged transmitRSessionTracked
    dsimp only
    refine sendGuard_proj (M₂ := StateT τ ProbComp) Δ qep cfg P r gs tr₀ gLog
      (fun z => (z.1, z.2.1)) runS rfl hLiftS _ _ fun s₁ cb => ?_
    simp only [runS, StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind]
    cases hb : (T.checkSend s₁ P cb.1 tr₀).1
    · simp [hb]
    · simp [hb]
  · change (fun z => (z.1, z.2.1)) <$>
        (((challHaltedLogged T sm Δ qep cfg (P, m₀, m₁, r)).run gs).run (tr₀, gLog)) =
      runS ((challRSessionTracked T sm Δ qep cfg (P, m₀, m₁, r)).run gs)
    unfold challHaltedLogged challRSessionTracked
    dsimp only
    refine sendGuard_proj (M₂ := StateT τ ProbComp) Δ qep cfg P r gs tr₀ gLog
      (fun z => (z.1, z.2.1)) runS rfl hLiftS _ _ fun s₁ cb => ?_
    cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
    · simp only [runS, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        StateT.run_get, pure_bind]
      cases hb : (T.checkSend s₁ P cb.1 tr₀).1
      · simp [hb]
      · simp [hb]
    · simp [runS]
  · change (fun z => (z.1, z.2.1)) <$>
        (((deliverBothLogged T sm cfg (P, c)).run gs).run (tr₀, gLog)) =
      ((deliverRSessionTracked T sm cfg (P, c)).run gs).run tr₀
    unfold deliverBothLogged deliverRSessionTracked
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind]
    dsimp [liftStateT, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift,
      StateT.run]
    simp [map_eq_bind_pure_comp, bind_assoc]
  · exact liftStateT_proj_fst (injectR sm Δ qep cfg (P, c)) gs tr₀ gLog
  · exact liftStateT_proj_fst (corrR cfg P) gs tr₀ gLog

end Computational.Proofs.LibsignalCli.MainHaltedCoupling
