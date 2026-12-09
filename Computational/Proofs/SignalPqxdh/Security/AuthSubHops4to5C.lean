/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthSubHops4to5 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import VCVio.CryptoFoundations.SecExp.Measure
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# `Auth` `IND-CPA` Cutoff Hybrid and Telescoping Bound

Defines the `IND-CPA` state projection (`eraseAuthCpaFixed`) and session-cutoff / creation-order
slot-cutoff hybrid experiments (`authCpaCutoffExp`, `authCpaSlotCutoffExp`), and proves the
telescoping bound `abs_sub_authCpaCutoffExp_le_mul_aeadIndCpa`.
-/

public section

set_option autoImplicit false
set_option maxHeartbeats 400000

open Classical
open OracleSpec OracleComp MeasureTheory ENNReal BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh
open _root_.Proofs.SignalPqxdh.Security
open _root_.Proofs.SignalPqxdh.Security.FgGapDh
  (initSessionSlotIdx initSessionSlotIdx_sendOPK_lt initSessionSlotIdx_sendNoOPK_lt
   initSessionSlotIdx_inj_of_lt RelProbUpToBad simulateQ_relProbUpToBad
   evalDist_simulateQ_eq_of_step_or_bad)

@[expose] def eraseIdealSessionAead {S : Setup} (s : IdealAuthSession S) : IdealAuthSession S :=
  { s with msgPlain := [], deriveMessageKeys := (default : MessageKeys) }

/-- State projection of the `Auth` `IND-CPA` hop (`G4 → G5`): sets `secb := true`, canonicalizes
    `advKeys` with `P.pow8`, and erases the `sent`/`recvd` logs and `msgPlain`/`deriveMessageKeys` in
    `idealSessions`. -/
@[expose] def eraseAuthCpa (P : Primitives) {S : Setup} (hst : AuthHybridState S) : AuthHybridState S :=
  let hst1 :=
    eraseAuthEvents (cacheAuthAdvKeys P { hst with base := { hst.base with secb := true } })
  { hst1 with idealSessions := hst1.idealSessions.map eraseIdealSessionAead }

@[expose] def eraseAuthCpaFixed (P : Primitives) {S : Setup} (hst : AuthHybridStateFixed S) :
    AuthHybridStateFixed S :=
  { toAuthHybridState := eraseAuthCpa P hst.toAuthHybridState, recvCount := hst.recvCount,
    mkSaltCache := hst.mkSaltCache }
@[simp]
theorem eraseAuthCpa_empty (P : Primitives) (S : Setup) (secb : Bool) :
    eraseAuthCpa P (AuthHybridState.empty S secb) = AuthHybridState.empty S true := rfl

@[simp]
theorem eraseAuthCpaFixed_empty (P : Primitives) (S : Setup) (secb : Bool) :
    eraseAuthCpaFixed P (AuthHybridStateFixed.empty S secb) =
      AuthHybridStateFixed.empty S true := rfl

@[simp]
theorem eraseIdealSessionAead_idem {S : Setup} (s : IdealAuthSession S) :
    eraseIdealSessionAead (eraseIdealSessionAead s) = eraseIdealSessionAead s := rfl

theorem validAdvKeysPow8_eraseAuthCpa (P : Primitives)
    {S : Setup} (hst : AuthHybridState S) :
    ValidAdvKeysPow8 P (eraseAuthCpa P hst).base.advKeys := by
  intro e he
  rcases List.mem_map.mp he with ⟨⟨_, pk⟩, _, rfl⟩
  rfl

theorem simulateQ_checkBundleSpkHonIdealFromPeerPrim (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput)
    (hSpk : spkBundles.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P)
      (checkBundleSpkHonIdealFromPeerPrim S
        (findHonestPrincipal P principals bundle.ikB) spkBundles bundle) =
      pure (checkBundleSpkHonIdeal P principals spkBundles bundle) := by
  unfold checkBundleSpkHonIdealFromPeerPrim checkBundleSpkHonIdeal
  cases findHonestPrincipal P principals bundle.ikB with
  | none => rfl
  | some kp =>
    rcases kp with ⟨k, pEntry⟩
    dsimp only
    rw [List.take_of_length_le hSpk,
        simulateQ_anyMPrim P _
          (fun ((u, _), b) =>
            u == k && ((pEntry.corrupted && P.pow8 b.spkPk == P.pow8 bundle.spkB) ||
              b.spkPk == bundle.spkB))
          (fun _ => rfl) spkBundles]

@[simp]
theorem stepUntilAuthCpaChallengeFixedPrim_query_inl (idx : Nat) (S : Setup) {α : Type}
    (defaultVal : α) (n : Nat)
    (cont : (unifSpec + authSpec S).Range (Sum.inl n) → OracleComp (unifSpec + authSpec S) α)
    (fuel : Nat) (hst : AuthHybridStateFixed S) :
    stepUntilAuthCpaChallengeFixedPrim idx S defaultVal
        (liftM (OracleSpec.query (Sum.inl n)) >>= cont) fuel hst =
      (liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl n)) >>=
        fun u => stepUntilAuthCpaChallengeFixedPrim idx S defaultVal (cont u) fuel hst) := rfl

@[simp]
theorem stepUntilAuthCpaChallengeFixedPrim_query_inr_zero (idx : Nat) (S : Setup) {α : Type}
    (defaultVal : α) (gq : AuthQuery S)
    (cont : (unifSpec + authSpec S).Range (Sum.inr gq) → OracleComp (unifSpec + authSpec S) α)
    (hst : AuthHybridStateFixed S) :
    stepUntilAuthCpaChallengeFixedPrim idx S defaultVal
        (liftM (OracleSpec.query (Sum.inr gq)) >>= cont) 0 hst =
      pure (.done defaultVal hst) := rfl

theorem aeadCpaReductionAuthFixed_prim_queries (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (aeadCpaReductionAuthFixed S b A).q_prim ≤ primQueryBudget S b := by
  unfold aeadCpaReductionAuthFixed perQueryAuthPrimBudget primQueryBudget
  dsimp only
  nlinarith

private theorem bind_congr_of_mem_support_spec {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (oa : OracleComp spec α) (f g : α → OracleComp spec β) (h : ∀ x ∈ support oa, f x = g x) :
    oa >>= f = oa >>= g := by
  induction oa using OracleComp.inductionOn with
  | pure x => simpa using h x (by simp)
  | query_bind i t ih =>
    rw [bind_assoc, bind_assoc]; apply bind_congr; intro u
    exact ih u (fun x hx => h x (MonadAttach.mem_support_bind.mpr ⟨u, by simp, hx⟩))

@[simp]
private theorem simulateQ_primQ_aeadEnc_bytes (P : Primitives) (mk : MessageKeys) (ad pt : Bytes) :
    (simulateQ (primBaseImpl P) (primQ (.aeadEnc mk ad pt)) : ProbComp Bytes) =
      pure (P.aeadEnc mk ad pt) := rfl

@[irreducible]
private def withSid {S : Setup} (sid : SessionId S) (p : AuthCpaPausePayload S) :
    AuthCpaPausePayload S := { p with sid := sid }

@[simp]
private theorem finishAuthCpaSendFixedPure_msgPlain_irrel {S : Setup} (fresh isIdealSend : Bool)
    (p : AuthCpaPausePayload S) (msgPlain' : Bytes) (aeadCt : Bytes)
    (hst : AuthHybridStateFixed S) :
    finishAuthCpaSendFixedPure fresh isIdealSend { p with msgPlain := msgPlain' } aeadCt hst =
      finishAuthCpaSendFixedPure fresh isIdealSend p aeadCt hst := rfl

private theorem prepAuthCpaSendFixedPrim_map_sid (S : Setup)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridStateFixed S) :
    (Option.map
      (fun (p : Bool × Bool × AuthCpaPausePayload S) => (p.1, p.2.1, withSid sid p.2.2))) <$>
      prepAuthCpaSendFixedPrim S sid u bundle m0 m1 hst =
    prepAuthCpaSendFixedPrim S sid u bundle m0 m1 hst := by
  unfold prepAuthCpaSendFixedPrim withSid; dsimp only
  cases hst.toAuthHybridState.base.principals.find? (fun (i, _) => i == u.val) with
  | none => rfl
  | some up =>
    rcases up with ⟨_, uEntry⟩; dsimp only; rw [map_bind]; apply bind_congr; intro peerPrincipal?
    rcases peerPrincipal? with _ | ⟨_, pEntry⟩ <;> {
      dsimp only; split
      · rfl
      · rw [map_bind]; apply bind_congr; intro koskOk; split
        · rfl
        · repeat (rw [map_bind]; apply bind_congr; intro _)
          split
          · rfl
          · rw [map_bind]; apply bind_congr; intro kemRes
            cases kemRes with
            | none => rfl
            | some kemPair =>
              rcases kemPair with ⟨ss, kemCt⟩; dsimp only
              repeat (rw [map_bind]; apply bind_congr; intro _)
              split <;> rfl }

/-- Generic `Auth` IND-CPA non-send step signature shared by two-key and one-key cutoffs. -/
abbrev AuthCpaNonSendStep (S : Setup) :=
  (q : AuthQuery S) → AuthHybridStateFixed S →
    OracleComp PrimBaseSpec ((authSpec S).Range q × AuthHybridStateFixed S)

@[expose] def stepAuthCpaCutoffGen {S : Setup} (nonSend : AuthCpaNonSendStep S) (cut : Nat)
    (q : AuthQuery S) (hst : AuthHybridStateFixed S) :
    OracleComp PrimBaseSpec ((authSpec S).Range q × AuthHybridStateFixed S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, hst)
    else runAuthSendCpaCutoffPrim cut S (.sendOPK u i) u bundle m0 m1 hst
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, hst)
    else runAuthSendCpaCutoffPrim cut S (.sendNoOPK u i) u bundle m0 m1 hst
  | q_other => nonSend q_other hst

@[expose] def stepAuthCpaCutoffSlotGen {S : Setup} (nonSend : AuthCpaNonSendStep S) (cut : Nat)
    (q : AuthQuery S) (shst : AuthCpaSlotState S) :
    OracleComp PrimBaseSpec ((authSpec S).Range q × AuthCpaSlotState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, shst)
    else runAuthSendCpaCutoffSlotPrim cut S (.sendOPK u i) u bundle m0 m1 shst
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, shst)
    else runAuthSendCpaCutoffSlotPrim cut S (.sendNoOPK u i) u bundle m0 m1 shst
  | q_other => do
    let (resp, hst') ← nonSend q_other shst.2
    return (resp, (shst.1, hst'))

@[expose] def stepUntilAuthCpaChallengeSlotGen {S : Setup} (nonSend : AuthCpaNonSendStep S)
    (idx : Nat) {α : Type} (defaultVal : α)
    (mx : OracleComp (unifSpec + authSpec S) α) (fuel : Nat) (shst : AuthCpaSlotState S) :
    OracleComp PrimBaseSpec (AuthCpaSlotPauseResult S α) :=
  OracleComp.construct
    (C := fun _ => Nat → AuthCpaSlotState S → OracleComp PrimBaseSpec (AuthCpaSlotPauseResult S α))
    (fun a _ s => pure (.done a s))
    (fun q cont r f s =>
      match q with
      | Sum.inl n => do
        let u ← liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl n))
        r u f s
      | Sum.inr gq =>
        match f with
        | 0 => pure (.done defaultVal s)
        | f' + 1 =>
          match gq with
          | .sendOPK u i bundle m0 m1 =>
            if bundle.opkB?.isNone then r .noneResp f' s
            else do
              let stepRes ← tryPauseAuthCpaSendSlotPrim true idx S (.sendOPK u i) u bundle m0 m1 s
              match stepRes with
              | .inl (resp, s') => r resp f' s'
              | .inr (ad, m0', m1', payload, s') => pure (.paused ad m0' m1' payload s' cont)
          | .sendNoOPK u i bundle m0 m1 =>
            if bundle.opkB?.isSome then r .noneResp f' s
            else do
              let stepRes ← tryPauseAuthCpaSendSlotPrim true idx S (.sendNoOPK u i) u bundle m0 m1 s
              match stepRes with
              | .inl (resp, s') => r resp f' s'
              | .inr (ad, m0', m1', payload, s') => pure (.paused ad m0' m1' payload s' cont)
          | qOther => do
            let (resp, hst') ← nonSend qOther s.2
            r resp f' (s.1, hst'))
    mx fuel shst

@[expose] def authCpaCutoffExpGen {S : Setup} (nonSend : AuthCpaNonSendStep S)
    (cut : Nat) (P : Primitives) (A : AuthAdversary S) : ProbComp Bool :=
  simulateQ (primBaseImpl P) do
    let (b', finalSt) ←
      runWithPrimStep (stepAuthCpaCutoffGen nonSend cut) A.run (AuthHybridStateFixed.empty S true)
    finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState

@[expose] def authCpaSlotCutoffExpGen {S : Setup} (nonSend : AuthCpaNonSendStep S)
    (cut : Nat) (P : Primitives) (A : AuthAdversary S) : ProbComp Bool :=
  simulateQ (primBaseImpl P) do
    let (b', (_, finalSt)) ←
      runWithPrimStep (stepAuthCpaCutoffSlotGen nonSend cut) A.run
        (0, AuthHybridStateFixed.empty S true)
    finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState

@[expose] def cpaSlotAfterStepUntilGen {S : Setup} (nonSend : AuthCpaNonSendStep S)
    (idx : Nat) (P : Primitives) (secb : Bool) (fuel : Nat) :
    AuthCpaSlotPauseResult S Bool → ProbComp Bool
  | .done b' (_, hst) =>
    simulateQ (primBaseImpl P) (finalizeAeadCpaGameNoAuthPrim S b' hst.toAuthHybridState)
  | .paused ad m0 m1 p (_, hst) cont => do
    let mk ← sampleMessageKeys80
    let (adOut, m0Out, m1Out) :=
      if m0.length == m1.length then (ad, m0, m1) else ([], [0], [0])
    let ct := P.aeadEnc mk adOut (if secb then m1Out else m0Out)
    let (resp, hst') := finishAuthCpaSendFixedPure true true p ct hst
    let (b', (_, finalSt)) ← simulateQ (primBaseImpl P)
      (runWithPrimStepFuel false (stepAuthCpaCutoffSlotGen nonSend idx) (cont resp) fuel
        (idx + 1, hst'))
    simulateQ (primBaseImpl P) (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState)

@[expose] def cpaSlotStepWorldGen {S : Setup} (nonSend : AuthCpaNonSendStep S)
    (idx : Nat) (P : Primitives) (secb : Bool) (fuel : Nat) (A : AuthAdversary S) :
    ProbComp Bool :=
  simulateQ (primBaseImpl P)
    (stepUntilAuthCpaChallengeSlotGen nonSend idx false A.run fuel
      (0, AuthHybridStateFixed.empty S true)) >>=
    cpaSlotAfterStepUntilGen nonSend idx P secb fuel

@[expose] def aeadCpaReductionAuthFixedGen {S : Setup} (nonSend : AuthCpaNonSendStep S)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) : AeadIndCpaAdv where
  State := Nat × AuthCpaSlotPauseResult S Bool
  choose := do
    let idx ← embedUnif (RoKem.sampleIndexRange (min b.q_total S.N_send_tot))
    let res ← stepUntilAuthCpaChallengeSlotGen nonSend idx false A.1.run b.q_total
      (0, AuthHybridStateFixed.empty S true)
    let (ad, m0, m1) := match res with
      | .paused ad m0 m1 _ _ _ =>
        if m0.length == m1.length then (ad, m0, m1) else ([], [0], [0])
      | .done _ _ => ([], [0], [0])
    return (ad, m0, m1, (idx, res))
  dist st chalCt? := match st.2 with
    | .done b' (_, hst) => finalizeAeadCpaGameNoAuthPrim S b' hst.toAuthHybridState
    | .paused _ _ _ p (_, hst) cont => do
      let (resp, hst') := finishAuthCpaSendFixedPure true true p (chalCt?.getD []) hst
      let (b', (_, finalSt)) ←
        runWithPrimStepFuel false (stepAuthCpaCutoffSlotGen nonSend st.1) (cont resp) b.q_total
          (st.1 + 1, hst')
      finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState
  q_prim := b.q_total * perQueryAuthPrimBudget S + S.N_dh * 5

private theorem tryPauseAuthCpaSendSlotPrim_ns_le (cut : Nat) (S : Setup)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (shst : AuthCpaSlotState S)
    {r : Sum (AuthResponse × AuthCpaSlotState S)
         (Bytes × Bytes × Bytes × AuthCpaPausePayload S × AuthCpaSlotState S)}
    (hr : r ∈ support (tryPauseAuthCpaSendSlotPrim false cut S sid u bundle m0 m1 shst)) :
    match r with
    | .inl (_, s') => shst.1 ≤ s'.1 ∧ s'.1 ≤ shst.1 + 1
    | .inr (_, _, _, _, s') => shst.1 ≤ s'.1 ∧ s'.1 ≤ shst.1 + 1 := by
  rcases shst with ⟨ns, hst⟩; unfold tryPauseAuthCpaSendSlotPrim at hr; dsimp only at hr; split at hr
  · simp at hr; subst hr; exact ⟨le_rfl, Nat.le_succ ns⟩
  · split at hr
    · simp at hr; subst hr; exact ⟨le_rfl, Nat.le_succ ns⟩
    · rw [mem_support_bind_iff] at hr; rcases hr with ⟨prep?, _, hr⟩; cases prep? with
      | none => simp at hr; subst hr; exact ⟨le_rfl, Nat.le_succ ns⟩
      | some pair =>
        rcases pair with ⟨isFreshPeer, isIdealSend, rawP⟩; cases isFreshPeer
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hr
          rcases hr with ⟨_, _, _, _, hr⟩; simp at hr; subst hr; exact ⟨le_rfl, Nat.le_succ ns⟩
        · simp only [↓reduceIte, Bool.false_and, Bool.false_eq_true, mem_support_bind_iff] at hr
          rcases hr with ⟨_, _, _, _, hr⟩; simp at hr; subst hr; exact ⟨Nat.le_succ ns, le_rfl⟩

private theorem stepAuthCpaCutoffSlotGen_ns_le {S : Setup} (nonSend : AuthCpaNonSendStep S)
    (cut : Nat) (gq : AuthQuery S) (shst : AuthCpaSlotState S)
    {p : (authSpec S).Range gq × AuthCpaSlotState S}
    (hp : p ∈ support (stepAuthCpaCutoffSlotGen nonSend cut gq shst)) :
    shst.1 ≤ p.2.1 ∧ p.2.1 ≤ shst.1 + (if isAuthSendQuery (Sum.inr gq) then 1 else 0) := by
  unfold stepAuthCpaCutoffSlotGen runAuthSendCpaCutoffSlotPrim at hp
  have hSend : ∀ (sid : SessionId S) (u : Fin S.N_id) (b : PreKeyBundleInput) (m0 m1 : Bytes)
      (cond : Bool),
      p ∈ support (if cond then pure (.noneResp, shst) else
        tryPauseAuthCpaSendSlotPrim false cut S sid u b m0 m1 shst >>= fun res =>
          match res with | .inl q => pure q | .inr _ => pure (.noneResp, shst)) →
      shst.1 ≤ p.2.1 ∧ p.2.1 ≤ shst.1 + 1 := by
    intro sid u b m0 m1 cond h; split at h
    · simp at h; subst h; exact ⟨le_rfl, Nat.le_succ _⟩
    · rw [mem_support_bind_iff] at h; rcases h with ⟨res, hRes, h⟩
      have hLe := tryPauseAuthCpaSendSlotPrim_ns_le cut S sid u b m0 m1 shst hRes
      cases res with
      | inl _ => simp at h; subst h; exact hLe
      | inr _ => simp at h; subst h; exact ⟨le_rfl, Nat.le_succ _⟩
  cases gq with
  | sendOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, ↓reduceIte]; exact hSend (.sendOPK u i) u bundle m0 m1 _ hp
  | sendNoOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, ↓reduceIte]; exact hSend (.sendNoOPK u i) u bundle m0 m1 _ hp
  | _ =>
    simp only [isAuthSendQuery, ↓reduceIte, Nat.add_zero]; dsimp only at hp
    rw [mem_support_bind_iff] at hp; rcases hp with ⟨_, _, hp⟩; simp at hp; subst hp
    exact ⟨le_rfl, le_rfl⟩

private theorem tryPauseAuthCpaSendSlotPrim_false_eq_of_le (cut1 cut2 : Nat) (S : Setup)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (shst : AuthCpaSlotState S) (h1 : cut1 ≤ shst.1) (h2 : cut2 ≤ shst.1) :
    tryPauseAuthCpaSendSlotPrim false cut1 S sid u bundle m0 m1 shst =
      tryPauseAuthCpaSendSlotPrim false cut2 S sid u bundle m0 m1 shst := by
  rcases shst with ⟨ns, hst⟩
  have hc1 : decide (ns < cut1) = false := decide_eq_false (by omega)
  have hc2 : decide (ns < cut2) = false := decide_eq_false (by omega)
  unfold tryPauseAuthCpaSendSlotPrim; dsimp only; rw [hc1, hc2]; simp only [Bool.false_and]

private theorem runWithPrimStep_stepAuthCpaCutoffSlotGen_eq_of_le {S : Setup}
    (nonSend : AuthCpaNonSendStep S) (cut1 cut2 : Nat) {α : Type}
    (mx : OracleComp (unifSpec + authSpec S) α) (shst : AuthCpaSlotState S)
    (h1 : cut1 ≤ shst.1) (h2 : cut2 ≤ shst.1) :
    runWithPrimStep (stepAuthCpaCutoffSlotGen nonSend cut1) mx shst =
      runWithPrimStep (stepAuthCpaCutoffSlotGen nonSend cut2) mx shst := by
  induction mx using OracleComp.inductionOn generalizing shst with
  | pure x => rfl
  | query_bind q cont ih =>
    cases q with
    | inl n =>
      rw [runWithPrimStep_query_inl, runWithPrimStep_query_inl]; congr 1; funext u
      exact ih u shst h1 h2
    | inr gq =>
      have hStep : stepAuthCpaCutoffSlotGen nonSend cut1 gq shst =
          stepAuthCpaCutoffSlotGen nonSend cut2 gq shst := by
        unfold stepAuthCpaCutoffSlotGen runAuthSendCpaCutoffSlotPrim; cases gq with
        | sendOPK u i bundle m0 m1 =>
          dsimp only; split
          · rfl
          · rw [tryPauseAuthCpaSendSlotPrim_false_eq_of_le cut1 cut2 S _ u bundle m0 m1 shst h1 h2]
        | sendNoOPK u i bundle m0 m1 =>
          dsimp only; split
          · rfl
          · rw [tryPauseAuthCpaSendSlotPrim_false_eq_of_le cut1 cut2 S _ u bundle m0 m1 shst h1 h2]
        | _ => rfl
      rw [runWithPrimStep_query_inr, runWithPrimStep_query_inr, hStep]
      exact bind_congr_of_mem_support_spec _ _ _ (fun p hp =>
        let hLe := (stepAuthCpaCutoffSlotGen_ns_le nonSend cut2 gq shst hp).1
        ih p.1 p.2 (le_trans h1 hLe) (le_trans h2 hLe))

private theorem simulateQ_tryPauseSlotGen_and_cpaAfter_eq {S : Setup}
    (nonSend : AuthCpaNonSendStep S) (idx : Nat) (P : Primitives) (secb : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (shst : AuthCpaSlotState S) (cont : AuthResponse → OracleComp (unifSpec + authSpec S) Bool)
    (Q' fuel1' fuel2 : Nat)
    (h_cont : ∀ r, IsQueryBoundP (cont r) (fun q => isGameQuery q = true) Q') (h2 : Q' ≤ fuel2)
    (ih : ∀ r s',
      (simulateQ (primBaseImpl P)
        (stepUntilAuthCpaChallengeSlotGen nonSend idx false (cont r) fuel1' s') >>=
        cpaSlotAfterStepUntilGen nonSend idx P secb fuel2) =
      (simulateQ (primBaseImpl P)
        (runWithPrimStep (stepAuthCpaCutoffSlotGen nonSend (if secb then idx else idx + 1))
          (cont r) s') >>=
        fun (b', (_, finalSt)) =>
          simulateQ (primBaseImpl P)
            (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState))) :
    (simulateQ (primBaseImpl P)
      (do
        let stepRes ← tryPauseAuthCpaSendSlotPrim true idx S sid u bundle m0 m1 shst
        match stepRes with
        | .inl (resp, s') => stepUntilAuthCpaChallengeSlotGen nonSend idx false (cont resp) fuel1' s'
        | .inr (ad, m0', m1', payload, s') => pure (.paused ad m0' m1' payload s' cont)) >>=
      cpaSlotAfterStepUntilGen nonSend idx P secb fuel2) =
    (simulateQ (primBaseImpl P)
      (runAuthSendCpaCutoffSlotPrim (if secb then idx else idx + 1) S sid u bundle m0 m1 shst >>=
        fun p => runWithPrimStep
          (stepAuthCpaCutoffSlotGen nonSend (if secb then idx else idx + 1)) (cont p.1) p.2) >>=
      fun (b', (_, finalSt)) =>
        simulateQ (primBaseImpl P)
          (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState)) := by
  rcases shst with ⟨ns, hst⟩
  have hCut : ∀ sIdx, sIdx ≠ idx →
      decide (sIdx < idx) = decide (sIdx < if secb then idx else idx + 1) := fun sIdx hNe => by
    cases secb
    · simp; omega
    · rfl
  unfold runAuthSendCpaCutoffSlotPrim tryPauseAuthCpaSendSlotPrim; dsimp only
  by_cases hLen : (m0.length != m1.length) = true
  · simp only [hLen, ↓reduceIte, pure_bind]; exact ih .noneResp (ns, hst)
  · have hLenEq : (m0.length == m1.length) = true := by revert hLen; simp
    simp only [hLen, Bool.false_eq_true, ↓reduceIte]
    by_cases hUsed : hst.toAuthHybridState.base.usedSendSessions.contains sid = true
    · simp only [hUsed, ↓reduceIte, pure_bind]; exact ih .noneResp (ns, hst)
    · simp only [hUsed, Bool.false_eq_true, ↓reduceIte]
      rw [← prepAuthCpaSendFixedPrim_map_sid S sid u bundle m0 m1 hst]
      simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, bind_assoc, pure_bind]
      apply bind_congr; intro prep?; cases prep? with
      | none => simp only [Option.map_none, simulateQ_pure, pure_bind]; exact ih .noneResp (ns, hst)
      | some pair =>
        rcases pair with ⟨isFreshPeer, isIdealSend, rawP⟩; simp only [Option.map_some]
        by_cases hFresh : isFreshPeer = true
        · simp only [hFresh, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_eq_true]
          by_cases hIdx : (ns == idx) = true
          · obtain rfl := beq_iff_eq.mp hIdx
            have hPlain : (if decide (ns < if secb = true then ns else ns + 1) = true
                then m0 else m1) = (if secb = true then m1 else m0) := by cases secb <;> simp
            simp only [hIdx, ↓reduceIte, simulateQ_pure, pure_bind, cpaSlotAfterStepUntilGen,
              hLenEq, simulateQ_bind, simulateQ_embedUnif, bind_assoc,
              finishAuthCpaSendFixedPure_msgPlain_irrel]
            apply bind_congr; intro mk; simp only [hPlain, simulateQ_primQ_aeadEnc_bytes, pure_bind]
            let fin := finishAuthCpaSendFixedPure true true (withSid sid rawP)
              (P.aeadEnc mk (withSid sid rawP).ad (if secb = true then m1 else m0)) hst
            rw [runWithPrimStepFuel_eq_runWithPrimStep false (stepAuthCpaCutoffSlotGen nonSend ns)
                  (cont fin.1) Q' fuel2 (h_cont _) h2 (ns + 1, fin.2),
                runWithPrimStep_stepAuthCpaCutoffSlotGen_eq_of_le nonSend ns
                  (if secb = true then ns else ns + 1) (cont fin.1) (ns + 1, fin.2)
                  (Nat.le_succ ns) (by cases secb <;> simp)]
          · have hCutSid := hCut ns (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hIdx))
            simp only [hIdx, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif,
              bind_assoc]
            apply bind_congr; intro mk; rw [hCutSid]; apply bind_congr; intro aeadCt
            simp only [simulateQ_pure, pure_bind]; exact ih _ _
        · simp only [hFresh, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc]
          apply bind_congr; intro mk; apply bind_congr; intro aeadCt
          simp only [simulateQ_pure, pure_bind]; exact ih _ _

theorem simulateQ_stepUntilSlotGen_and_cpaAfter_eq_cutoff {S : Setup}
    (nonSend : AuthCpaNonSendStep S) (idx : Nat) (P : Primitives) (secb : Bool)
    (mx : OracleComp (unifSpec + authSpec S) Bool) (Q fuel1 fuel2 : Nat)
    (h_mx : IsQueryBoundP mx (fun q => isGameQuery q = true) Q) (h1 : Q ≤ fuel1) (h2 : Q ≤ fuel2)
    (shst : AuthCpaSlotState S) :
    (simulateQ (primBaseImpl P)
      (stepUntilAuthCpaChallengeSlotGen nonSend idx false mx fuel1 shst) >>=
      cpaSlotAfterStepUntilGen nonSend idx P secb fuel2) =
    (simulateQ (primBaseImpl P)
      (runWithPrimStep (stepAuthCpaCutoffSlotGen nonSend (if secb then idx else idx + 1)) mx shst) >>=
      fun (b', (_, finalSt)) =>
        simulateQ (primBaseImpl P)
          (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState)) := by
  induction mx using OracleComp.inductionOn generalizing Q fuel1 shst with
  | pure x =>
    rcases shst with ⟨ns, hst⟩; rw [runWithPrimStep_pure]
    simp [stepUntilAuthCpaChallengeSlotGen, cpaSlotAfterStepUntilGen]
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at h_mx; cases q with
    | inl n =>
      rcases h_mx with ⟨_, h_cont⟩
      have hnl : ¬ (isGameQuery (Sum.inl n : ℕ ⊕ AuthQuery S) = true) := by simp [isGameQuery]
      simp only [hnl] at h_cont
      change (simulateQ (primBaseImpl P) (liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl n)) >>=
        fun u => stepUntilAuthCpaChallengeSlotGen nonSend idx false (cont u) fuel1 shst) >>= _) = _
      rw [runWithPrimStep_query_inl]; simp only [simulateQ_bind, bind_assoc]
      congr 1; funext u; exact ih u Q fuel1 (h_cont u) h1 h2 shst
    | inr gq =>
      rcases h_mx with ⟨h_first, h_cont⟩
      have hgr : isGameQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) = true := rfl
      rcases h_first with h_abs | hQpos
      · exact False.elim (h_abs hgr)
      · obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
        obtain ⟨fuel1', rfl⟩ : ∃ fuel1', fuel1 = fuel1' + 1 := ⟨fuel1 - 1, by omega⟩
        simp only [hgr, ↓reduceIte, Nat.add_sub_cancel] at h_cont; rw [runWithPrimStep_query_inr]
        have hSendCase : ∀ (cond : Bool) (sid : SessionId S) (u : Fin S.N_id)
            (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
            (simulateQ (primBaseImpl P) (if cond then
                stepUntilAuthCpaChallengeSlotGen nonSend idx false (cont .noneResp) fuel1' shst
              else do
                let stepRes ← tryPauseAuthCpaSendSlotPrim true idx S sid u bundle m0 m1 shst
                match stepRes with
                | .inl (resp, s') =>
                  stepUntilAuthCpaChallengeSlotGen nonSend idx false (cont resp) fuel1' s'
                | .inr (ad, m0', m1', payload, s') => pure (.paused ad m0' m1' payload s' cont)) >>=
              cpaSlotAfterStepUntilGen nonSend idx P secb fuel2) =
            (simulateQ (primBaseImpl P) ((if cond then pure (.noneResp, shst) else
                runAuthSendCpaCutoffSlotPrim (if secb then idx else idx + 1) S sid u bundle m0 m1 shst) >>=
              fun p => runWithPrimStep
                (stepAuthCpaCutoffSlotGen nonSend (if secb then idx else idx + 1)) (cont p.1) p.2) >>=
              fun (b', (_, finalSt)) =>
                simulateQ (primBaseImpl P)
                  (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState)) := by
          intro cond sid u bundle m0 m1; split
          · simpa only [pure_bind] using
              ih .noneResp Q' fuel1' (h_cont .noneResp) (by omega) (by omega) shst
          · exact simulateQ_tryPauseSlotGen_and_cpaAfter_eq nonSend idx P secb sid u bundle m0 m1
              shst cont Q' fuel1' fuel2 h_cont (by omega)
              (fun r s' => ih r Q' fuel1' (h_cont r) (by omega) (by omega) s')
        cases gq with
        | sendOPK u i bundle m0 m1 => exact hSendCase bundle.opkB?.isNone (.sendOPK u i) u bundle m0 m1
        | sendNoOPK u i bundle m0 m1 => exact hSendCase bundle.opkB?.isSome (.sendNoOPK u i) u bundle m0 m1
        | _ =>
          change (simulateQ (primBaseImpl P) (nonSend _ shst.2 >>= fun p =>
              stepUntilAuthCpaChallengeSlotGen nonSend idx false (cont p.1) fuel1' (shst.1, p.2)) >>=
            cpaSlotAfterStepUntilGen nonSend idx P secb fuel2) = _
          dsimp only [stepAuthCpaCutoffSlotGen]; simp only [simulateQ_bind, bind_assoc, pure_bind]
          congr 1; funext p; exact ih p.1 Q' fuel1' (h_cont p.1) (by omega) (by omega) (shst.1, p.2)

theorem cpaSlotStepWorldGen_eq_authCpaSlotCutoffExpGen {S : Setup}
    (nonSend : AuthCpaNonSendStep S) (idx : Nat) (P : Primitives) (secb : Bool)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    cpaSlotStepWorldGen nonSend idx P secb b.q_total A.1 =
      authCpaSlotCutoffExpGen nonSend (if secb then idx else idx + 1) P A.1 := by
  unfold cpaSlotStepWorldGen authCpaSlotCutoffExpGen
  rw [simulateQ_stepUntilSlotGen_and_cpaAfter_eq_cutoff nonSend idx P secb
    A.1.run b.q_total b.q_total b.q_total (SignalPqxdh.QueryBounded.auth_total A.property)
    (le_refl _) (le_refl _) (0, AuthHybridStateFixed.empty S true), simulateQ_bind]

theorem evalDist_aeadIndCpaExp_aeadCpaReductionAuthFixedGen_eq {S : Setup}
    (nonSend : AuthCpaNonSendStep S) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[aeadIndCpaExp P (aeadCpaReductionAuthFixedGen nonSend b A)] =
      𝒟[(do
        let secb ← $ᵗ Bool
        let z ← if secb then
          (sampleIndexRange (min b.q_total S.N_send_tot) >>=
            fun idx => cpaSlotStepWorldGen nonSend idx P true b.q_total A.1)
        else
          (sampleIndexRange (min b.q_total S.N_send_tot) >>=
            fun idx => cpaSlotStepWorldGen nonSend idx P false b.q_total A.1)
        return (secb == z))] := by
  unfold aeadIndCpaExp aeadCpaReductionAuthFixedGen cpaSlotStepWorldGen BoundedAdv at *
  dsimp only
  simp only [simulateQ_bind, simulateQ_embedUnif, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80
    (sampleIndexRange (min b.q_total S.N_send_tot))]
  trans 𝒟[(sampleIndexRange (min b.q_total S.N_send_tot) >>= fun idx =>
      simulateQ (primBaseImpl P)
        (stepUntilAuthCpaChallengeSlotGen nonSend idx false A.1.run b.q_total
          (0, AuthHybridStateFixed.empty S true)) >>= fun res =>
        cpaSlotAfterStepUntilGen nonSend idx P secb b.q_total res >>= fun z => pure (z == secb))]
  · refine OracleComp.evalDist_bind_congr_of_support (sampleIndexRange (min b.q_total S.N_send_tot))
      _ _ (fun idx _ => ?_)
    rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80
      (simulateQ (primBaseImpl P)
        (stepUntilAuthCpaChallengeSlotGen nonSend idx false A.1.run b.q_total
          (0, AuthHybridStateFixed.empty S true)))]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ (fun res _ => ?_)
    cases res with
    | done b' shst =>
      rcases shst with ⟨ns, hst⟩
      simp only [simulateQ_pure, pure_bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        cpaSlotAfterStepUntilGen]
      rw [OracleComp.evalDist_bind_const]
    | paused ad m0 m1 p shst cont =>
      rcases shst with ⟨ns, hst⟩
      by_cases hLen : (m0.length == m1.length) = true
      · have hBne : (m0.length != m1.length) = false := by revert hLen; simp
        simp only [hLen, hBne, ↓reduceIte, Bool.false_eq_true, simulateQ_pure, pure_bind,
          cpaSlotAfterStepUntilGen, Option.getD_some, simulateQ_bind, bind_assoc]
      · have hLenF : (m0.length == m1.length) = false := Bool.eq_false_iff.mpr hLen
        simp only [hLenF, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, pure_bind,
          bne_self_eq_false, cpaSlotAfterStepUntilGen, Option.getD_some, simulateQ_bind, bind_assoc]
  · cases secb <;> simp [Bool.beq_comm]

theorem abs_sub_authCpaSlotCutoffExpGen_eq_mul_aeadIndCpa {S : Setup}
    (nonSend : AuthCpaNonSendStep S) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    |(𝒟[authCpaSlotCutoffExpGen nonSend 0 P A.1] {true}).toReal -
     (𝒟[authCpaSlotCutoffExpGen nonSend (min b.q_total S.N_send_tot) P A.1] {true}).toReal| =
      ((min b.q_total S.N_send_tot : Nat) : ℝ) *
        AeadIndCpaReal P (aeadCpaReductionAuthFixedGen nonSend b A) := by
  let M := min b.q_total S.N_send_tot
  have hSum : ∀ secb : Bool,
      (M : ℝ) * (𝒟[sampleIndexRange M >>=
        fun idx => cpaSlotStepWorldGen nonSend idx P secb b.q_total A.1] {true}).toReal =
      ∑ idx ∈ Finset.range M,
        (𝒟[authCpaSlotCutoffExpGen nonSend (if secb then idx else idx + 1) P A.1] {true}).toReal := by
    intro secb; rw [mul_toReal_sampleIndexRange_bind_eq_sum]
    refine Finset.sum_congr rfl (fun idx _ => ?_)
    rw [cpaSlotStepWorldGen_eq_authCpaSlotCutoffExpGen nonSend idx P secb b A]
  have hSumT := hSum true; simp only [↓reduceIte] at hSumT
  have hSumF := hSum false; simp only [Bool.false_eq_true, ↓reduceIte] at hSumF
  have hTel : ∑ idx ∈ Finset.range M, (𝒟[authCpaSlotCutoffExpGen nonSend idx P A.1] {true}).toReal -
      ∑ idx ∈ Finset.range M, (𝒟[authCpaSlotCutoffExpGen nonSend (idx + 1) P A.1] {true}).toReal =
      (𝒟[authCpaSlotCutoffExpGen nonSend 0 P A.1] {true}).toReal -
        (𝒟[authCpaSlotCutoffExpGen nonSend M P A.1] {true}).toReal := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub'
      (fun idx => (𝒟[authCpaSlotCutoffExpGen nonSend idx P A.1] {true}).toReal) M
  have hDiff : (𝒟[authCpaSlotCutoffExpGen nonSend 0 P A.1] {true}).toReal -
      (𝒟[authCpaSlotCutoffExpGen nonSend M P A.1] {true}).toReal =
      (M : ℝ) * ((𝒟[sampleIndexRange M >>=
          fun idx => cpaSlotStepWorldGen nonSend idx P true b.q_total A.1] {true}).toReal -
        (𝒟[sampleIndexRange M >>=
          fun idx => cpaSlotStepWorldGen nonSend idx P false b.q_total A.1] {true}).toReal) := by
    linarith
  have hAdv : AeadIndCpaReal P (aeadCpaReductionAuthFixedGen nonSend b A) =
      |(𝒟[sampleIndexRange M >>=
          fun idx => cpaSlotStepWorldGen nonSend idx P true b.q_total A.1] {true}).toReal -
       (𝒟[sampleIndexRange M >>=
          fun idx => cpaSlotStepWorldGen nonSend idx P false b.q_total A.1] {true}).toReal| := by
    unfold AeadIndCpaReal AeadIndCpa
    rw [evalDist_aeadIndCpaExp_aeadCpaReductionAuthFixedGen_eq nonSend P b A,
        evalDist_boolBias_bind_uniformBool, MeasureTheory.Measure.toReal_boolDist]
  rw [hDiff, abs_mul, abs_of_nonneg (Nat.cast_nonneg M), hAdv]

private theorem isQueryBoundP_mono_authSend {S : Setup} {α : Type}
    {P2 : (Nat ⊕ AuthQuery S) → Prop} [DecidablePred P2]
    (hImp : ∀ q, isAuthSendQuery q → P2 q) {mx : OracleComp (unifSpec + authSpec S) α} {m n : Nat}
    (hmn : m ≤ n) (h : IsQueryBoundP mx P2 m) : IsQueryBoundP mx isAuthSendQuery n := by
  induction mx using OracleComp.inductionOn generalizing m n with
  | pure _ => trivial
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢; rcases h with ⟨hFirst, hCont⟩
    refine ⟨hFirst.imp (fun hn h1 => hn (hImp q h1)) (by omega), fun r => ?_⟩
    by_cases h1 : isAuthSendQuery q
    · have h2 := hImp q h1; simp only [h1, h2, ↓reduceIte] at hCont ⊢
      exact hFirst.elim (fun hn => (hn h2).elim) (fun _ => ih r (by omega) (hCont r))
    · simp only [h1, ↓reduceIte]; by_cases h2 : P2 q <;>
        (simp only [h2, ↓reduceIte] at hCont; exact ih r (by omega) (hCont r))

private theorem runAuthSendCpaCutoffSlotPrim_map_snd_eq (cut1 cut2 : Nat) (S : Setup)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (shst : AuthCpaSlotState S)
    (hDec : decide (shst.1 < cut1) = decide (initSessionSlotIdx sid < cut2)) :
    Prod.map id Prod.snd <$> runAuthSendCpaCutoffSlotPrim cut1 S sid u bundle m0 m1 shst =
      runAuthSendCpaCutoffPrim cut2 S sid u bundle m0 m1 shst.2 := by
  rcases shst with ⟨ns, hst⟩; dsimp only at hDec ⊢
  unfold runAuthSendCpaCutoffSlotPrim tryPauseAuthCpaSendSlotPrim
    runAuthSendCpaCutoffPrim tryPauseAuthCpaSendFixedPrim
  dsimp only; split
  · simp [Prod.map]
  · split
    · simp [Prod.map]
    · simp only [bind_assoc, map_bind]; apply bind_congr; intro prep?; cases prep? with
      | none => simp [Prod.map]
      | some t =>
        rcases t with ⟨isFreshPeer, isIdealSend, rawP⟩; dsimp only; split
        · rw [hDec]; simp only [Bool.false_and, ↓reduceIte, Bool.false_eq_true, bind_assoc]
          apply bind_congr; intro mk; apply bind_congr; intro aeadCt
          simp only [pure_bind, map_pure, Prod.map, id_eq, Prod.mk.eta]
        · simp only [bind_assoc]; apply bind_congr; intro mk; apply bind_congr; intro aeadCt
          simp only [pure_bind, map_pure, Prod.map, id_eq, Prod.mk.eta]

private theorem stepAuthCpaCutoffSlotGen_nonSend_map_snd_eq {S : Setup}
    (nonSend : AuthCpaNonSendStep S) (cut1 cut2 : Nat) (gq : AuthQuery S)
    (h : ¬ isAuthSendQuery (Sum.inr gq)) (shst : AuthCpaSlotState S) :
    Prod.map id Prod.snd <$> stepAuthCpaCutoffSlotGen nonSend cut1 gq shst =
      stepAuthCpaCutoffGen nonSend cut2 gq shst.2 := by
  cases gq <;> first | exact False.elim (h trivial) | (
    unfold stepAuthCpaCutoffSlotGen stepAuthCpaCutoffGen; dsimp only; rw [map_bind]
    conv_rhs => rw [← bind_pure (nonSend _ shst.2)]
    apply bind_congr; rintro ⟨_, _⟩; simp only [map_pure, Prod.map, id_eq])

theorem authCpaSlotCutoffExpGen_zero_eq {S : Setup} (nonSend : AuthCpaNonSendStep S)
    (P : Primitives) (A : AuthAdversary S) :
    authCpaSlotCutoffExpGen nonSend 0 P A = authCpaCutoffExpGen nonSend 0 P A := by
  have hStep : ∀ gq (shst : AuthCpaSlotState S),
      Prod.map id Prod.snd <$> stepAuthCpaCutoffSlotGen nonSend 0 gq shst =
        stepAuthCpaCutoffGen nonSend 0 gq shst.2 := fun gq shst => by
    by_cases hSend : isAuthSendQuery (Sum.inr gq)
    · cases gq <;> try exact False.elim hSend
      · unfold stepAuthCpaCutoffSlotGen stepAuthCpaCutoffGen; dsimp only; split
        · simp [Prod.map]
        · exact runAuthSendCpaCutoffSlotPrim_map_snd_eq 0 0 S _ _ _ _ _ shst (by simp)
      · unfold stepAuthCpaCutoffSlotGen stepAuthCpaCutoffGen; dsimp only; split
        · simp [Prod.map]
        · exact runAuthSendCpaCutoffSlotPrim_map_snd_eq 0 0 S _ _ _ _ _ shst (by simp)
    · exact stepAuthCpaCutoffSlotGen_nonSend_map_snd_eq nonSend 0 0 gq hSend shst
  have hRun : ∀ {α : Type} (mx : OracleComp (unifSpec + authSpec S) α) (shst : AuthCpaSlotState S),
      Prod.map id Prod.snd <$> runWithPrimStep (stepAuthCpaCutoffSlotGen nonSend 0) mx shst =
        runWithPrimStep (stepAuthCpaCutoffGen nonSend 0) mx shst.2 := by
    intro α mx; induction mx using OracleComp.inductionOn with
    | pure _ => intro shst; rw [runWithPrimStep_pure, runWithPrimStep_pure]; simp [Prod.map]
    | query_bind q cont ih =>
      intro shst; cases q with
      | inl n =>
        rw [runWithPrimStep_query_inl, runWithPrimStep_query_inl, map_bind]
        congr 1; funext u; exact ih u shst
      | inr gq =>
        rw [runWithPrimStep_query_inr, runWithPrimStep_query_inr, map_bind,
            ← hStep gq shst, bind_map_left]
        congr 1; funext p; exact ih p.1 p.2
  unfold authCpaSlotCutoffExpGen authCpaCutoffExpGen
  rw [← hRun A.run (0, AuthHybridStateFixed.empty S true), bind_map_left]; rfl

theorem authCpaSlotCutoffExpGen_min_eq {S : Setup} (nonSend : AuthCpaNonSendStep S)
    (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    authCpaSlotCutoffExpGen nonSend (min b.q_total S.N_send_tot) P A.1 =
      authCpaCutoffExpGen nonSend S.N_send_tot P A.1 := by
  let M := min b.q_total S.N_send_tot
  have hRun : ∀ {α : Type} (mx : OracleComp (unifSpec + authSpec S) α)
      (Qs : Nat) (h_mx : IsQueryBoundP mx isAuthSendQuery Qs)
      (shst : AuthCpaSlotState S) (hInv : shst.1 + Qs ≤ M),
      Prod.map id Prod.snd <$> runWithPrimStep (stepAuthCpaCutoffSlotGen nonSend M) mx shst =
        runWithPrimStep (stepAuthCpaCutoffGen nonSend S.N_send_tot) mx shst.2 := by
    intro α mx; induction mx using OracleComp.inductionOn with
    | pure _ => intros; rw [runWithPrimStep_pure, runWithPrimStep_pure]; simp [Prod.map]
    | query_bind q cont ih =>
      intro Qs h_mx shst hInv; rw [isQueryBoundP_query_bind_iff] at h_mx
      rcases h_mx with ⟨hFirst, hCont⟩; cases q with
      | inl n =>
        have hFalse : ¬ isAuthSendQuery (Sum.inl n : Nat ⊕ AuthQuery S) := id
        simp only [hFalse, ↓reduceIte] at hCont
        rw [runWithPrimStep_query_inl, runWithPrimStep_query_inl, map_bind]
        congr 1; funext u; exact ih u Qs (hCont u) shst hInv
      | inr gq =>
        rw [runWithPrimStep_query_inr, runWithPrimStep_query_inr, map_bind]
        by_cases hSend : isAuthSendQuery (Sum.inr gq)
        · rcases hFirst with hAbs | hPos
          · exact False.elim (hAbs hSend)
          · simp only [hSend, ↓reduceIte] at hCont
            have hStep : Prod.map id Prod.snd <$> stepAuthCpaCutoffSlotGen nonSend M gq shst =
                stepAuthCpaCutoffGen nonSend S.N_send_tot gq shst.2 := by
              cases gq <;> try exact False.elim hSend
              · rename_i u i bundle m0 m1
                have hSidLt : initSessionSlotIdx (.sendOPK u i) < S.N_send_tot :=
                  Nat.lt_of_lt_of_le (initSessionSlotIdx_sendOPK_lt u i) (Nat.le_add_right _ _)
                unfold stepAuthCpaCutoffSlotGen stepAuthCpaCutoffGen; dsimp only; split
                · simp [Prod.map]
                · exact runAuthSendCpaCutoffSlotPrim_map_snd_eq M S.N_send_tot S
                    (.sendOPK u i) u bundle m0 m1 shst
                    (by rw [decide_eq_true (by omega), decide_eq_true hSidLt])
              · rename_i u i bundle m0 m1
                have hSidLt := initSessionSlotIdx_sendNoOPK_lt u i
                unfold stepAuthCpaCutoffSlotGen stepAuthCpaCutoffGen; dsimp only; split
                · simp [Prod.map]
                · exact runAuthSendCpaCutoffSlotPrim_map_snd_eq M S.N_send_tot S
                    (.sendNoOPK u i) u bundle m0 m1 shst
                    (by rw [decide_eq_true (by omega), decide_eq_true hSidLt])
            rw [← hStep, bind_map_left]
            refine bind_congr_of_mem_support_spec _ _ _ (fun p hp => ?_)
            have hB := (stepAuthCpaCutoffSlotGen_ns_le nonSend M gq shst hp).2
            simp only [hSend, ↓reduceIte] at hB
            exact ih p.1 (Qs - 1) (hCont p.1) p.2 (by omega)
        · simp only [hSend, ↓reduceIte] at hCont
          rw [← stepAuthCpaCutoffSlotGen_nonSend_map_snd_eq nonSend M S.N_send_tot gq hSend shst,
              bind_map_left]
          refine bind_congr_of_mem_support_spec _ _ _ (fun p hp => ?_)
          have hB := (stepAuthCpaCutoffSlotGen_ns_le nonSend M gq shst hp).2
          simp only [hSend, ↓reduceIte, Nat.add_zero] at hB
          exact ih p.1 Qs (hCont p.1) p.2 (by omega)
  have hSendTot : IsQueryBoundP A.1.run isAuthSendQuery b.q_total :=
    isQueryBoundP_mono_authSend (P2 := fun q => isGameQuery q = true)
      (fun q h => by cases q with | inl _ => exact h.elim | inr _ => rfl) (le_refl _)
      (SignalPqxdh.QueryBounded.auth_total A.property)
  have hSendMin : IsQueryBoundP A.1.run isAuthSendQuery M := by
    by_cases h : b.q_total ≤ S.N_send_tot
    · dsimp [M]; rw [Nat.min_eq_left h]; exact hSendTot
    · dsimp [M]; rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact A.property.2.1
  unfold authCpaSlotCutoffExpGen authCpaCutoffExpGen
  rw [← hRun A.1.run M hSendMin (0, AuthHybridStateFixed.empty S true) (by dsimp [M]; omega),
      bind_map_left]; rfl

theorem abs_sub_authCpaCutoffExpGen_eq_mul_aeadIndCpa {S : Setup}
    (nonSend : AuthCpaNonSendStep S) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    |(𝒟[authCpaCutoffExpGen nonSend 0 P A.1] {true}).toReal -
     (𝒟[authCpaCutoffExpGen nonSend S.N_send_tot P A.1] {true}).toReal| =
      ((min b.q_total S.N_send_tot : Nat) : ℝ) *
        AeadIndCpaReal P (aeadCpaReductionAuthFixedGen nonSend b A) := by
  rw [← authCpaSlotCutoffExpGen_zero_eq nonSend P A.1,
      ← authCpaSlotCutoffExpGen_min_eq nonSend P b A]
  exact abs_sub_authCpaSlotCutoffExpGen_eq_mul_aeadIndCpa nonSend P b A

/-- Session-cutoff `Auth` experiment over `PrimBaseSpec` (`cut = 0` encrypts `m1` on all fresh
    challenge sessions; `cut = S.N_send_tot` encrypts `m0` on all fresh challenge sessions). -/
@[expose] def authCpaCutoffExp (cut : Nat) (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp Bool :=
  simulateQ (primBaseImpl P) do
    let (b', finalSt) ←
      runWithPrimStep (stepAuthCpaCutoffPrim cut S) A.run (AuthHybridStateFixed.empty S true)
    finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState

@[expose] def cpaAfterStepUntil (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) : AuthCpaPauseResult S Bool → ProbComp Bool
  | .done b' hst =>
    simulateQ (primBaseImpl P) (finalizeAeadCpaGameNoAuthPrim S b' hst.toAuthHybridState)
  | .paused ad m0 m1 p hst cont => do
    let mk ← sampleMessageKeys80
    let (adOut, m0Out, m1Out) :=
      if m0.length == m1.length then (ad, m0, m1) else ([], [0], [0])
    let ct := P.aeadEnc mk adOut (if secb then m1Out else m0Out)
    let (resp, hst') := finishAuthCpaSendFixedPure true true p ct hst
    let (b', finalSt) ← simulateQ (primBaseImpl P)
      (runWithPrimStepFuel false (stepAuthCpaCutoffPrim idx S) (cont resp) fuel hst')
    simulateQ (primBaseImpl P)
      (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState)

/-- 1-step `IND-CPA` simulation world at fixed `(idx, secb)` before comparing `== secb`. -/
def cpaStepWorld (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) (A : AuthAdversary S) : ProbComp Bool :=
  simulateQ (primBaseImpl P)
    (stepUntilAuthCpaChallengeFixedPrim idx S false A.run fuel
      (AuthHybridStateFixed.empty S true)) >>=
    cpaAfterStepUntil idx S P secb fuel

theorem stepUntilAuthCpaChallengeSlotPrim_pure (idx : Nat) (S : Setup) {α : Type}
    (defaultVal a : α) (fuel : Nat) (shst : AuthCpaSlotState S) :
    stepUntilAuthCpaChallengeSlotPrim idx S defaultVal (pure a) fuel shst =
      pure (.done a shst) := rfl

@[simp]
theorem stepUntilAuthCpaChallengeSlotPrim_query_inl (idx : Nat) (S : Setup) {α : Type}
    (defaultVal : α) (n : Nat)
    (cont : (unifSpec + authSpec S).Range (Sum.inl n) → OracleComp (unifSpec + authSpec S) α)
    (fuel : Nat) (shst : AuthCpaSlotState S) :
    stepUntilAuthCpaChallengeSlotPrim idx S defaultVal
        (liftM (OracleSpec.query (Sum.inl n)) >>= cont) fuel shst =
      (liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl n)) >>=
        fun u => stepUntilAuthCpaChallengeSlotPrim idx S defaultVal (cont u) fuel shst) := rfl

/-- Creation-order session-cutoff `Auth` experiment over `PrimBaseSpec`. -/
@[expose] def authCpaSlotCutoffExp (cut : Nat) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp Bool :=
  simulateQ (primBaseImpl P) do
    let (b', (_, finalSt)) ←
      runWithPrimStep (stepAuthCpaCutoffSlotPrim cut S) A.run
        (0, AuthHybridStateFixed.empty S true)
    finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState

@[expose] def cpaSlotAfterStepUntil (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) : AuthCpaSlotPauseResult S Bool → ProbComp Bool
  | .done b' (_, hst) =>
    simulateQ (primBaseImpl P) (finalizeAeadCpaGameNoAuthPrim S b' hst.toAuthHybridState)
  | .paused ad m0 m1 p (_, hst) cont => do
    let mk ← sampleMessageKeys80
    let (adOut, m0Out, m1Out) :=
      if m0.length == m1.length then (ad, m0, m1) else ([], [0], [0])
    let ct := P.aeadEnc mk adOut (if secb then m1Out else m0Out)
    let (resp, hst') := finishAuthCpaSendFixedPure true true p ct hst
    let (b', (_, finalSt)) ← simulateQ (primBaseImpl P)
      (runWithPrimStepFuel false (stepAuthCpaCutoffSlotPrim idx S) (cont resp) fuel (idx + 1, hst'))
    simulateQ (primBaseImpl P)
      (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState)

/-- 1-step creation-order `IND-CPA` simulation world at fixed `(idx, secb)` before `== secb`. -/
@[expose] def cpaSlotStepWorld (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) (A : AuthAdversary S) : ProbComp Bool :=
  simulateQ (primBaseImpl P)
    (stepUntilAuthCpaChallengeSlotPrim idx S false A.run fuel
      (0, AuthHybridStateFixed.empty S true)) >>=
    cpaSlotAfterStepUntil idx S P secb fuel

private theorem stepAuthCpaCutoffPrim_eq_gen (cut : Nat) (S : Setup) :
    stepAuthCpaCutoffPrim cut S = stepAuthCpaCutoffGen (stepAuthCpaNonSendPrim S) cut := by
  funext q hst; cases q <;> rfl

private theorem stepAuthCpaCutoffSlotPrim_eq_gen (cut : Nat) (S : Setup) :
    stepAuthCpaCutoffSlotPrim cut S = stepAuthCpaCutoffSlotGen (stepAuthCpaNonSendPrim S) cut := by
  funext q shst; cases q <;> rfl

private theorem stepUntilAuthCpaChallengeSlotPrim_eq_gen (idx : Nat) (S : Setup) {α : Type}
    (d : α) :
    stepUntilAuthCpaChallengeSlotPrim idx S d =
      stepUntilAuthCpaChallengeSlotGen (stepAuthCpaNonSendPrim S) idx d := by
  funext mx fuel shst
  unfold stepUntilAuthCpaChallengeSlotPrim stepUntilAuthCpaChallengeSlotGen
  refine congrFun (congrFun (congrFun (congrArg
    (OracleComp.construct
      (C := fun _ => Nat → AuthCpaSlotState S → OracleComp PrimBaseSpec (AuthCpaSlotPauseResult S α))
      (fun a _ s => pure (.done a s))) ?_) mx) fuel) shst
  funext q cont r f s
  cases q with
  | inl _ => rfl
  | inr gq => cases f with | zero => rfl | succ f' => cases gq <;> rfl

private theorem cpaSlotAfterStepUntil_eq_gen (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) :
    cpaSlotAfterStepUntil idx S P secb fuel =
      cpaSlotAfterStepUntilGen (stepAuthCpaNonSendPrim S) idx P secb fuel := by
  funext res; cases res <;> simp [cpaSlotAfterStepUntil, cpaSlotAfterStepUntilGen,
    stepAuthCpaCutoffSlotPrim_eq_gen]

private theorem authCpaCutoffExp_eq_gen (cut : Nat) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) :
    authCpaCutoffExp cut S P A = authCpaCutoffExpGen (stepAuthCpaNonSendPrim S) cut P A := by
  simp only [authCpaCutoffExp, authCpaCutoffExpGen, stepAuthCpaCutoffPrim_eq_gen]

private theorem authCpaSlotCutoffExp_eq_gen (cut : Nat) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) :
    authCpaSlotCutoffExp cut S P A = authCpaSlotCutoffExpGen (stepAuthCpaNonSendPrim S) cut P A := by
  simp only [authCpaSlotCutoffExp, authCpaSlotCutoffExpGen, stepAuthCpaCutoffSlotPrim_eq_gen]

private theorem cpaSlotStepWorld_eq_gen (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) (A : AuthAdversary S) :
    cpaSlotStepWorld idx S P secb fuel A =
      cpaSlotStepWorldGen (stepAuthCpaNonSendPrim S) idx P secb fuel A := by
  simp only [cpaSlotStepWorld, cpaSlotStepWorldGen, stepUntilAuthCpaChallengeSlotPrim_eq_gen,
    cpaSlotAfterStepUntil_eq_gen]

private theorem aeadCpaReductionAuthFixed_eq_gen (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    aeadCpaReductionAuthFixed S b A =
      aeadCpaReductionAuthFixedGen (stepAuthCpaNonSendPrim S) b A := by
  have hC : aeadCpaReductionAuthSlotChoose S b.q_total A.1 =
      (aeadCpaReductionAuthFixedGen (stepAuthCpaNonSendPrim S) b A).choose := by
    unfold aeadCpaReductionAuthSlotChoose aeadCpaReductionAuthSlotAtChoose aeadCpaReductionAuthFixedGen
    simp only [stepUntilAuthCpaChallengeSlotPrim_eq_gen, bind_assoc]
    refine bind_congr fun idx => bind_congr fun res => ?_
    cases res with
    | done _ _ => simp only [pure_bind]
    | paused _ _ _ _ _ _ => dsimp only; split <;> simp only [pure_bind]
  have hD : aeadCpaReductionAuthSlotDist S b.q_total =
      (aeadCpaReductionAuthFixedGen (stepAuthCpaNonSendPrim S) b A).dist := by
    funext ⟨idx, res⟩ ct; unfold aeadCpaReductionAuthSlotDist resumeAuthCpaAfterChallengeSlotPrim
      aeadCpaReductionAuthFixedGen
    cases res <;> simp only [stepAuthCpaCutoffSlotPrim_eq_gen]
  unfold aeadCpaReductionAuthFixed; rw [hC, hD]; rfl

theorem simulateQ_stepUntilSlot_and_cpaAfter_eq_cutoff (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (mx : OracleComp (unifSpec + authSpec S) Bool) (Q fuel1 fuel2 : Nat)
    (h_mx : IsQueryBoundP mx (fun q => isGameQuery q = true) Q) (h1 : Q ≤ fuel1) (h2 : Q ≤ fuel2)
    (shst : AuthCpaSlotState S) :
    (simulateQ (primBaseImpl P) (stepUntilAuthCpaChallengeSlotPrim idx S false mx fuel1 shst) >>=
      cpaSlotAfterStepUntil idx S P secb fuel2) =
    (simulateQ (primBaseImpl P)
      (runWithPrimStep (stepAuthCpaCutoffSlotPrim (if secb then idx else idx + 1) S) mx shst) >>=
      fun (b', (_, finalSt)) =>
        simulateQ (primBaseImpl P)
          (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState)) := by
  rw [stepUntilAuthCpaChallengeSlotPrim_eq_gen, cpaSlotAfterStepUntil_eq_gen,
      stepAuthCpaCutoffSlotPrim_eq_gen]
  exact simulateQ_stepUntilSlotGen_and_cpaAfter_eq_cutoff (stepAuthCpaNonSendPrim S) idx P secb
    mx Q fuel1 fuel2 h_mx h1 h2 shst

theorem cpaSlotStepWorld_eq_authCpaSlotCutoffExp (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    cpaSlotStepWorld idx S P secb b.q_total A.1 =
      authCpaSlotCutoffExp (if secb then idx else idx + 1) S P A.1 := by
  rw [cpaSlotStepWorld_eq_gen, authCpaSlotCutoffExp_eq_gen]
  exact cpaSlotStepWorldGen_eq_authCpaSlotCutoffExpGen (stepAuthCpaNonSendPrim S) idx P secb b A

theorem evalDist_aeadIndCpaExp_aeadCpaReductionAuthFixed_eq
    (S : Setup) (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[aeadIndCpaExp P (aeadCpaReductionAuthFixed S b A)] =
      𝒟[(do
        let secb ← $ᵗ Bool
        let z ← if secb then
          (sampleIndexRange (min b.q_total S.N_send_tot) >>=
            fun idx => cpaSlotStepWorld idx S P true b.q_total A.1)
        else
          (sampleIndexRange (min b.q_total S.N_send_tot) >>=
            fun idx => cpaSlotStepWorld idx S P false b.q_total A.1)
        return (secb == z))] := by
  rw [aeadCpaReductionAuthFixed_eq_gen]
  simpa only [cpaSlotStepWorld_eq_gen] using
    evalDist_aeadIndCpaExp_aeadCpaReductionAuthFixedGen_eq (stepAuthCpaNonSendPrim S) P b A

/-- Sum/average telescoping identity for creation-order `authCpaSlotCutoffExp`
    (`0 .. min b.q_total S.N_send_tot`). -/
theorem abs_sub_authCpaSlotCutoffExp_eq_mul_aeadIndCpa
    (S : Setup) (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    |(𝒟[authCpaSlotCutoffExp 0 S P A.1] {true}).toReal -
     (𝒟[authCpaSlotCutoffExp (min b.q_total S.N_send_tot) S P A.1] {true}).toReal| =
      ((min b.q_total S.N_send_tot : Nat) : ℝ) *
        AeadIndCpaReal P (aeadCpaReductionAuthFixed S b A) := by
  rw [authCpaSlotCutoffExp_eq_gen, authCpaSlotCutoffExp_eq_gen, aeadCpaReductionAuthFixed_eq_gen]
  exact abs_sub_authCpaSlotCutoffExpGen_eq_mul_aeadIndCpa (stepAuthCpaNonSendPrim S) P b A

theorem authCpaSlotCutoffExp_zero_eq (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    authCpaSlotCutoffExp 0 S P A = authCpaCutoffExp 0 S P A := by
  rw [authCpaSlotCutoffExp_eq_gen, authCpaCutoffExp_eq_gen]
  exact authCpaSlotCutoffExpGen_zero_eq (stepAuthCpaNonSendPrim S) P A

theorem authCpaSlotCutoffExp_min_eq (S : Setup) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    authCpaSlotCutoffExp (min b.q_total S.N_send_tot) S P A.1 =
      authCpaCutoffExp S.N_send_tot S P A.1 := by
  rw [authCpaSlotCutoffExp_eq_gen, authCpaCutoffExp_eq_gen]
  exact authCpaSlotCutoffExpGen_min_eq (stepAuthCpaNonSendPrim S) P b A

/-- Sum/average telescoping identity for `authCpaCutoffExp` (`0 .. S.N_send_tot`) via
    creation-order fresh-send slot clamp `min b.q_total S.N_send_tot`. -/
theorem abs_sub_authCpaCutoffExp_eq_mul_aeadIndCpa (S : Setup) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    |(𝒟[authCpaCutoffExp 0 S P A.1] {true}).toReal -
     (𝒟[authCpaCutoffExp S.N_send_tot S P A.1] {true}).toReal| =
      ((min b.q_total S.N_send_tot : Nat) : ℝ) *
        AeadIndCpaReal P (aeadCpaReductionAuthFixed S b A) := by
  rw [← authCpaSlotCutoffExp_zero_eq S P A.1, ← authCpaSlotCutoffExp_min_eq S P b A]
  exact abs_sub_authCpaSlotCutoffExp_eq_mul_aeadIndCpa S P b A

end SignalPqxdh.Security
