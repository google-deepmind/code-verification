/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Statement
public import Symbolic.Specifications.Security.AsmSecure
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Actions.Random
import DY.Actions.ProtocolEvent
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil

/-!
# Multi-Key `setupActN` Reachability and Security Transfer (`S04`)

Proves that `setupTraceN ks` (`1` last-resort Kyber + `nB` OPKs + `nB` one-time Kyber keys for
Bob, plus Alice's signed pre-key, last-resort Kyber, and `nA` one-time pairs) is reachable in
`Composed.reachability` with exact random draw count `10 + 3 * nA + 3 * nB` and exact timestamp
layout matching `ks.fresh`, so `AllModelSecurityQueriesHold` applies directly with zero edits to
`Model/PQXDH.lean` or `Symbolic/Proofs/Swarm/COMPOSED/`.

- **Proof idea:** Reuses `ReachStep` and `Runs` combinators from `PQModelRunNil` to show
  `genPrekeyPairs` preserves reachability (by induction on `n`) and deterministically appends
  `10 * n` trace entries containing `3 * n` random draws while preserving earlier identity-key
  handles; lifts `AllModelSecurityQueriesHold` over `StepsWF` via trace reachability and
  monotonicity of `TRKeyKnown` / the ten security queries.
- **Status:** done (`0 sorry`).
- **Falsification:** Checked `setupActN` entry-by-entry (`5 + 5 + 6 + 6 + 10*nB + 6 + 6 + 10*nA`
  entries, `1 + 1 + 2 + 2 + 3*nB + 2 + 2 + 3*nA = 10 + 3*nA + 3*nB` random draws) and verified
  `PQXDH.genPQPrekey` / `genOneTimePrekey` allow arbitrary call counts in `Composed.reachability`;
  no counterexample.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.MultiKeySetup

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Trace Traceful)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (Step StepsWF newRandoms randTerm runSteps)
open DY.Libsignal.Composed.Refinement.Keygen (
  HwAttackerKnowsKeygen KeygenSetup KeygenSetupWF ModelRunWFN
  genPrekeyPairs runTraceN setupActN setupRandomsN setupTraceN
)
open DY.Libsignal.Composed.Security (AllModelSecurityQueriesHold AllSecurityQueriesHold)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet.Cheval (TRKeyKnown)
open Symbolic.Swarm.CREF.TR (
  EvE NetE RndE Runs StE at?_append_eq at?_append_of_lt
  newRandoms_append_nonRnd newRandoms_append_rnd newRandoms_setupTr2
  runs_registerIdentity_a runs_registerIdentity_b setupTr1 setupTr2 setupTr2_at?_9
)

private def ReachStepN {α : Type} (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → ((x.run tr).2.val).Reachable reachability

private theorem reachStepN_pure {α : Type} (a : α) : ReachStepN (Pure.pure a : Traceful α) := by
  intro tr h
  simp only [DY.Traceful.run_pure]
  exact h

private theorem reachStepN_bind {α β : Type} {x : Traceful α} {f : α → Traceful β}
    (hx : ReachStepN x) (hf : ∀ a, ReachStepN (f a)) : ReachStepN (x >>= f) := by
  intro tr htr
  rw [DY.Traceful.run_bind]
  rcases h : x.run tr with ⟨_ | a, trMid, _⟩
  · have := hx tr htr; rwa [h] at this
  · have := hx tr htr; rw [h] at this; exact hf a trMid this

private theorem reachStepN_registerIdentity (p : DY.Participant) :
    ReachStepN (DY.Libsignal.PQXDH.registerIdentity p) :=
  fun tr h =>
    (DY.Traceful.PreservesReachability_base DY.Libsignal.PQXDH.registerIdentity.reachability
      reachability p tr h trivial).1

private theorem reachStepN_genSignedPrekey (p : DY.Participant) (i : Nat) :
    ReachStepN (DY.Libsignal.PQXDH.genSignedPrekey p i) :=
  fun tr h =>
    (DY.Traceful.PreservesReachability_base DY.Libsignal.PQXDH.genSignedPrekey.reachability
      reachability (p, i) tr h trivial).1

private theorem reachStepN_genPQPrekey (p : DY.Participant) (i : Nat) :
    ReachStepN (DY.Libsignal.PQXDH.genPQPrekey p i) :=
  fun tr h =>
    (DY.Traceful.PreservesReachability_base DY.Libsignal.PQXDH.genPQPrekey.reachability
      reachability (p, i) tr h trivial).1

private theorem reachStepN_genOneTimePrekey (p : DY.Participant) :
    ReachStepN (DY.Libsignal.PQXDH.genOneTimePrekey p) :=
  fun tr h =>
    (DY.Traceful.PreservesReachability_base DY.Libsignal.PQXDH.genOneTimePrekey.reachability
      reachability p tr h trivial).1

private theorem reachStep_genPrekeyPairs (p : DY.Participant) (hId : Nat) :
    ∀ n : Nat, ReachStepN (genPrekeyPairs p hId n)
  | 0 => reachStepN_pure ()
  | n + 1 =>
    reachStepN_bind (reachStep_genPrekeyPairs p hId n) fun _ =>
      reachStepN_bind (reachStepN_genOneTimePrekey p) fun _ =>
        reachStepN_bind (reachStepN_genPQPrekey p hId) fun _ =>
          reachStepN_pure ()

private theorem reachStep_setupActN (a b : DY.Participant) (nA nB : Nat) :
    ReachStepN (setupActN a b nA nB) := by
  unfold setupActN
  exact
    reachStepN_bind (reachStepN_registerIdentity a) fun hA =>
    reachStepN_bind (reachStepN_registerIdentity b) fun hB =>
    reachStepN_bind (reachStepN_genSignedPrekey b hB) fun _ =>
    reachStepN_bind (reachStepN_genPQPrekey b hB) fun _ =>
    reachStepN_bind (reachStep_genPrekeyPairs b hB nB) fun _ =>
    reachStepN_bind (reachStepN_genSignedPrekey a hA) fun _ =>
    reachStepN_bind (reachStepN_genPQPrekey a hA) fun _ =>
    reachStep_genPrekeyPairs a hA nA

/-- `setupTraceN ks` is reachable in `Composed.reachability` for every well-formed `KeygenSetup`. -/
theorem setupTraceN_reachable (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    (setupTraceN ks).Reachable reachability := by
  have _ := hwf
  exact reachStep_setupActN ks.alice ks.bob ks.nA ks.nB Trace.nil .Base

private theorem at?_append_of_some {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} (e1 : E1) {i : Nat} {e2 : E2}
    (h : (tr.at? i : Option E2) = some e2) :
    ((tr.append e1).at? i : Option E2) = some e2 := by
  have hi : i < tr.length := by
    by_contra hge
    simp [Trace.at?, hge] at h
  rw [at?_append_of_lt tr e1 hi]
  exact h

private abbrev PreservesPqState (tr tr' : ExecTrace) : Prop :=
  ∀ {q : DY.Participant} {j : Nat} {st : PQXDHState},
    tr.at? j = some (StE q st) → tr'.at? j = some (StE q st)

private theorem setupTr1_at?_4 (a : DY.Participant) :
    (setupTr1 a).at? 4 = some (StE a { kind := .identity, sk := randTerm 0 32 }) := by
  unfold setupTr1
  exact at?_append_eq _ _ (by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])

private theorem setupTr2_at?_4 (a b : DY.Participant) :
    (setupTr2 a b).at? 4 = some (StE a { kind := .identity, sk := randTerm 0 32 }) := by
  unfold setupTr2
  exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
    (at?_append_of_some _ (at?_append_of_some _ (setupTr1_at?_4 a)))))

private theorem runs_genSignedPrekey_gen {tr : ExecTrace} {p : DY.Participant} {hId : Nat}
    {sk : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genSignedPrekey p hId) tr (tr.length + 3) tr' ∧
      PreservesPqState tr tr' ∧
      (newRandoms Trace.nil tr').length = (newRandoms Trace.nil tr).length + 2 := by
  let spk := randTerm tr.length 32
  let nonce := randTerm (tr.length + 1) 64
  let tr' :=
    ((((((tr.append (RndE 32)).append (RndE 64)).append
      (EvE (.SignedPrekeyPublished p (DY.DiffieHellman.dhPk spk)))).append
      (StE p { kind := .signedPrekey, sk := spk })).append
      (NetE (DY.DiffieHellman.dhPk spk))).append
      (NetE (DY.Signature.sign sk nonce (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk spk)))))
  refine ⟨tr', ?_, ?_, ?_⟩
  · unfold DY.Libsignal.PQXDH.genSignedPrekey
    have hlen1 : (tr.append (RndE 32)).length = tr.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    refine Runs.bind (Runs.getKey hst) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    rw [hlen1]
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine Runs.bind (Runs.storeLocalState _ _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    convert Runs.pure _ _ using 2
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · intro q j st h
    exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
      (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ h)))))
  · dsimp only [tr']
    rw [newRandoms_append_nonRnd _ _ rfl, newRandoms_append_nonRnd _ _ rfl,
      newRandoms_append_nonRnd _ _ rfl, newRandoms_append_nonRnd _ _ rfl,
      newRandoms_append_rnd, newRandoms_append_rnd]
    simp [List.length_append]

private theorem runs_genPQPrekey_gen {tr : ExecTrace} {p : DY.Participant} {hId : Nat}
    {sk : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genPQPrekey p hId) tr (tr.length + 3) tr' ∧
      PreservesPqState tr tr' ∧
      (newRandoms Trace.nil tr').length = (newRandoms Trace.nil tr).length + 2 := by
  let pqsk := randTerm tr.length 64
  let nonce := randTerm (tr.length + 1) 64
  let tr' :=
    ((((((tr.append (RndE 64)).append (RndE 64)).append
      (EvE (.PQPrekeyPublished p (DY.PQKem.kemPk pqsk)))).append
      (StE p { kind := .pqPrekey, sk := pqsk })).append
      (NetE (DY.PQKem.kemPk pqsk))).append
      (NetE (DY.Signature.sign sk nonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqsk)))))
  refine ⟨tr', ?_, ?_, ?_⟩
  · unfold DY.Libsignal.PQXDH.genPQPrekey
    have hlen1 : (tr.append (RndE 64)).length = tr.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    refine Runs.bind (Runs.getKey hst) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    rw [hlen1]
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine Runs.bind (Runs.storeLocalState _ _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    convert Runs.pure _ _ using 2
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · intro q j st h
    exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
      (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ h)))))
  · dsimp only [tr']
    rw [newRandoms_append_nonRnd _ _ rfl, newRandoms_append_nonRnd _ _ rfl,
      newRandoms_append_nonRnd _ _ rfl, newRandoms_append_nonRnd _ _ rfl,
      newRandoms_append_rnd, newRandoms_append_rnd]
    simp [List.length_append]

private theorem runs_genOneTimePrekey_gen (tr : ExecTrace) (p : DY.Participant) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genOneTimePrekey p) tr (tr.length + 2) tr' ∧
      PreservesPqState tr tr' ∧
      (newRandoms Trace.nil tr').length = (newRandoms Trace.nil tr).length + 1 := by
  let opk := randTerm tr.length 32
  let tr' :=
    ((((tr.append (RndE 32)).append
      (EvE (.OneTimePrekeyPublished p (DY.DiffieHellman.dhPk opk)))).append
      (StE p { kind := .oneTimePrekey, sk := opk })).append
      (NetE (DY.DiffieHellman.dhPk opk)))
  refine ⟨tr', ?_, ?_, ?_⟩
  · unfold DY.Libsignal.PQXDH.genOneTimePrekey
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine Runs.bind (Runs.storeLocalState _ _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    convert Runs.pure _ _ using 2
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · intro q j st h
    exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
      (at?_append_of_some _ h)))
  · dsimp only [tr']
    rw [newRandoms_append_nonRnd _ _ rfl, newRandoms_append_nonRnd _ _ rfl,
      newRandoms_append_nonRnd _ _ rfl, newRandoms_append_rnd]
    simp [List.length_append]

private theorem runs_genPrekeyPairs_gen {tr : ExecTrace} {p : DY.Participant} {hId : Nat}
    {sk : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    ∀ n : Nat, ∃ tr', Runs (genPrekeyPairs p hId n) tr () tr' ∧
      PreservesPqState tr tr' ∧
      (newRandoms Trace.nil tr').length = (newRandoms Trace.nil tr).length + 3 * n
  | 0 => ⟨tr, Runs.pure () tr, fun h => h, by omega⟩
  | n + 1 => by
    obtain ⟨tr1, hr1, hp1, hl1⟩ := runs_genPrekeyPairs_gen hst n
    obtain ⟨tr2, hr2, hp2, hl2⟩ := runs_genOneTimePrekey_gen tr1 p
    obtain ⟨tr3, hr3, hp3, hl3⟩ := runs_genPQPrekey_gen (hp2 (hp1 hst))
    refine ⟨tr3, ?_, fun h => hp3 (hp2 (hp1 h)), by omega⟩
    unfold genPrekeyPairs
    exact Runs.bind hr1 (Runs.bind hr2 (Runs.bind hr3 (Runs.pure () tr3)))

/-- Exact count of random draws in `setupTraceN ks`: `10 + 3 * ks.nA + 3 * ks.nB`. -/
theorem setupRandomsN_length (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    (setupRandomsN ks).length = 10 + 3 * ks.nA + 3 * ks.nB := by
  have hNe : ks.alice ≠ ks.bob := hwf.1
  have hrA := runs_registerIdentity_a ks.alice
  have hrB := runs_registerIdentity_b hNe
  have hst4_2 := setupTr2_at?_4 ks.alice ks.bob
  have hst9_2 := setupTr2_at?_9 ks.alice ks.bob
  obtain ⟨tr3, hr3, hp3, hl3⟩ := runs_genSignedPrekey_gen hst9_2
  obtain ⟨tr4, hr4, hp4, hl4⟩ := runs_genPQPrekey_gen (hp3 hst9_2)
  obtain ⟨tr5, hr5, hp5, hl5⟩ := runs_genPrekeyPairs_gen (hp4 (hp3 hst9_2)) ks.nB
  have hst4_5 := hp5 (hp4 (hp3 hst4_2))
  obtain ⟨tr6, hr6, hp6, hl6⟩ := runs_genSignedPrekey_gen hst4_5
  obtain ⟨tr7, hr7, hp7, hl7⟩ := runs_genPQPrekey_gen (hp6 hst4_5)
  obtain ⟨tr8, hr8, _hp8, hl8⟩ := runs_genPrekeyPairs_gen (hp7 (hp6 hst4_5)) ks.nA
  have hrun : Runs (setupActN ks.alice ks.bob ks.nA ks.nB) Trace.nil () tr8 := by
    unfold setupActN
    exact Runs.bind hrA (Runs.bind hrB (Runs.bind hr3 (Runs.bind hr4
      (Runs.bind hr5 (Runs.bind hr6 (Runs.bind hr7 hr8))))))
  have htr : setupTraceN ks = tr8 := hrun.2
  have hlen2 : (newRandoms Trace.nil (setupTr2 ks.alice ks.bob)).length = 2 := by
    rw [newRandoms_setupTr2]; rfl
  unfold setupRandomsN
  rw [List.length_map, htr]
  omega

private theorem runSteps_reachable : ∀ (ss : List Step) (tr : ExecTrace),
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, h, _ => h
  | s :: ss, tr, h, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable ss (s.next tr) (Trace.Reachable.Step s.toInput hpre h) hwf

private theorem trKeyKnown_mono {K₁ K₂ : DY.Bytes → Prop}
    (hk : ∀ t, K₁ t → K₂ t) {mk pqSalt : DY.Bytes}
    (h : TRKeyKnown K₁ mk pqSalt) :
    TRKeyKnown K₂ mk pqSalt :=
  h.imp (hk _) (hk _)

/-- Every faithful model run `ss` from `setupTraceN ks` produces a reachable trace on which all
ten composed model security queries hold against `HwAttackerKnowsKeygen ks vis` whenever
`HwAttackerKnowsKeygen ks vis` is bounded by symbolic `AttackerKnows` on `runTraceN ks ss`. -/
theorem setupActN_reachable_and_secure
    (hmodel : AllModelSecurityQueriesHold)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (ss : List Step) (hrun : ModelRunWFN ks ss)
    (vis : List DY.Libsignal.Composed.Refinement.VisEntry)
    (hknow : ∀ t, HwAttackerKnowsKeygen ks vis t → t.AttackerKnows (runTraceN ks ss)) :
    (runTraceN ks ss).Reachable reachability ∧
    AllSecurityQueriesHold (runTraceN ks ss) (HwAttackerKnowsKeygen ks vis) := by
  have _ := hwf
  have hreach : (runTraceN ks ss).Reachable reachability :=
    runSteps_reachable ss (setupTraceN ks) hrun.2.1 hrun.2.2.1
  rcases hmodel with ⟨hFS, hPCS, hRS, hIS, hAu, hPA, hHFS, hKCI, hSI, hHNDL⟩
  exact ⟨hreach,
    fun mk pqSalt hmk hkn => hFS _ hreach mk pqSalt hmk (trKeyKnown_mono hknow hkn),
    fun mk pqSalt rk_prev ownSk peerSk hmk hkn hown hpeer hder =>
      hPCS _ hreach mk pqSalt rk_prev ownSk peerSk hmk
        (trKeyKnown_mono hknow hkn) hown hpeer hder,
    fun a b ikA ikB spk pqpk opk ek ct keys i hd k hblk hkn =>
      hRS _ hreach a b ikA ikB spk pqpk opk ek ct keys i hd k hblk (hknow _ hkn),
    fun b a ikB ikA spk pqpk opk ek ct keys i hd k hblk hkn =>
      hIS _ hreach b a ikB ikA spk pqpk opk ek ct keys i hd k hblk (hknow _ hkn),
    hAu _ hreach, hPA _ hreach,
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      hHFS _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hknow _ hkn),
    hKCI _ hreach,
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      hSI _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hknow _ hkn),
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      hHNDL _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hknow _ hkn)⟩

end Symbolic.Proofs.Keygen.MultiKeySetup
