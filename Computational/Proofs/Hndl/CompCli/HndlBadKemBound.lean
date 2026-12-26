/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.CliPqBadKemBound -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.CollisionsB -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta -- proof-setup: allow-public-import
import Computational.Proofs.E2E.ComposedKeyIndHop
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.SignalPqxdh.Security.CollisionsC
import VCVio.EvalDist.Monad.Basic

/-!
# HNDL Bad-KEM Monotonicity and ML-KEM Correctness Bound

Extends `CliPqBadKemBound` to `cliHndlDrvImplProj` (where `.revealDhSecrets` is enabled and reads
handshake X25519 scalars without modifying `st.spkBundles` or `ds.initTapes`), proving:
- `cliHndlDrvImplProj_spkAndTapesMono` and `probExpect_simulateQ_cliHndlBadKem_eq_one_of_bad`;
- `two_mul_cliHndlBadKemProb_modelPrims_le_kemCorrTerm`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open MeasureTheory (Measure measure_le_one measure_ne_top)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoGames.SM (GameState)
open CryptoVerification.SignalSession (CliRun)
open CryptoVerification.E2E (BHDrvM BHDrvMode BinState Bytes CliGameAdversary CliSpkAndTapesMono
  ModelDriverInstance ModelDriverInstanceMeta ModelDriverState PEParams UnreachedPqxdhPrimitives
  bhDrvGuard bhDrvKeyInd bhDrvMirror bhNoExtWithSpqr bhRunInitiate blockLevelPrims
  bytesToKey32_keyToBytes32 cliClause2BadKemBool cliClause2BadKemBool_mono cliClause2BadKemPair
  cliDrvImpl cliDrvImpl_spkAndTapesMono cliDrvSM cliDrvStart cliGameDrSpec cliGameSmSpec cliGameSpec
  cliRunStdSM cliStepLocalSM keyToBytes32_bytesToKey32 modelPrims tapeKemCoins u8Vec vecU8
  word256ToBytes_eq_toU8_keyToBytes32)
open Computational.Proofs.Hndl.CompCli.Defs (cliHndlDrvImplProj cliHndlFullPcsRunBadKemExp
  cliHndlRunBadKemExp guardPostCorrCli)

namespace Computational.Proofs.Hndl.CompCli.HndlBadKemBound

/-! ## Helpers -/

private theorem stateT_run_lift_hndl {M : Type → Type} [Monad M] {σ α : Type} (mx : M α) (s : σ) :
    (StateT.lift mx : StateT σ M α).run s = (mx >>= fun x => pure (x, s)) := rfl

private theorem stateT_run_monadLift_hndl {M : Type → Type} [Monad M] {σ α : Type} (mx : M α) (s : σ) :
    (liftM mx : StateT σ M α).run s = (mx >>= fun x => pure (x, s)) := rfl

private theorem simulateQ_query_bind_run_hndl {ι : Type} {spec : OracleSpec ι} {M : Type → Type}
    [Monad M] [LawfulMonad M] {σ₁ σ₂ α : Type} (impl : QueryImpl spec (StateT σ₁ (StateT σ₂ M)))
    (q : ι) (oa : spec.Range q → OracleComp spec α) (ds : σ₁) (st : σ₂) :
    (((simulateQ impl (liftM (OracleSpec.query q) >>= oa)).run ds).run st) =
      (((impl q).run ds).run st >>= fun z => ((simulateQ impl (oa z.1.1)).run z.1.2).run z.2) := by
  simp [simulateQ_bind, StateT.run_bind]

private def wordToVec32Hndl (w : BitVec 256) : List.Vector (BitVec 8) 32 :=
  ⟨CryptoGames.HMAC.keyToBytes32 w, by simp [CryptoGames.HMAC.keyToBytes32]⟩

private def joinTape160Hndl
    (p : List.Vector (BitVec 8) 32 × (List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 96)) :
    List.Vector (BitVec 8) 160 :=
  List.Vector.ofFn fun k : Fin 160 =>
    if h : k.val < 32 then p.2.1.get ⟨k.val, h⟩
    else if (k.val - 32) % 4 = 0 then p.1.get ⟨(k.val - 32) / 4, by omega⟩
    else p.2.2.get ⟨3 * ((k.val - 32) / 4) + ((k.val - 32) % 4 - 1), by omega⟩

private def splitTape160Hndl (t : List.Vector (BitVec 8) 160) :
    List.Vector (BitVec 8) 32 × (List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 96) :=
  (List.Vector.ofFn fun i : Fin 32 => t.get ⟨32 + 4 * i.val, by omega⟩,
   (List.Vector.ofFn fun i : Fin 32 => t.get ⟨i.val, by omega⟩,
    List.Vector.ofFn fun j : Fin 96 => t.get ⟨32 + 4 * (j.val / 3) + (j.val % 3 + 1), by omega⟩))

private theorem bijective_splitTape160Hndl : Function.Bijective splitTape160Hndl :=
  Function.bijective_iff_has_inverse.mpr ⟨joinTape160Hndl, fun t => by
    apply List.Vector.ext; intro k; simp only [joinTape160Hndl, splitTape160Hndl, List.Vector.get_ofFn]
    split_ifs <;> first | rfl | (congr 1; ext; dsimp only; omega), fun ⟨kem, ek, pad⟩ => by
    refine Prod.ext (List.Vector.ext fun i => by simp [splitTape160Hndl, joinTape160Hndl])
      (Prod.ext (List.Vector.ext fun i => by simp [splitTape160Hndl, joinTape160Hndl])
        (List.Vector.ext fun j => ?_))
    simp only [splitTape160Hndl, joinTape160Hndl, List.Vector.get_ofFn]
    have h1 : ¬ (32 + 4 * (j.val / 3) + (j.val % 3 + 1) < 32) := by omega
    have h2 : (32 + 4 * (j.val / 3) + (j.val % 3 + 1) - 32) % 4 ≠ 0 := by omega
    have h3 : 3 * ((32 + 4 * (j.val / 3) + (j.val % 3 + 1) - 32) / 4) +
        ((32 + 4 * (j.val / 3) + (j.val % 3 + 1) - 32) % 4 - 1) = j.val := by omega
    simp [h1, h2, h3]⟩

private theorem evalDist_bind_true_eq_probExpect_hndl {α : Type} (mx : ProbComp α) (k : α → ProbComp Bool) :
    𝒟[mx >>= k] {true} = SignalPqxdh.Security.probExpect mx (fun a => 𝒟[k a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  unfold SignalPqxdh.Security.probExpect
  rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]

private theorem probExpect_tapeKemCoins_eq_sampleCoins32_hndl (k : SignalPqxdh.Bytes → ProbComp Bool) :
    SignalPqxdh.Security.probExpect ($ᵗ List.Vector (BitVec 8) 160)
      (fun t_init => 𝒟[k (tapeKemCoins t_init)] {true}) =
    SignalPqxdh.Security.probExpect SignalPqxdh.sampleCoins32 (fun r => 𝒟[k r] {true}) := by
  rw [← evalDist_bind_true_eq_probExpect_hndl, ← evalDist_bind_true_eq_probExpect_hndl]
  have heq : (SignalPqxdh.sampleCoins32 : ProbComp SignalPqxdh.Bytes) =
      (fun w => vecU8 (wordToVec32Hndl w)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
    unfold SignalPqxdh.sampleCoins32 SignalPqxdh.sampleBytes32
    exact congrArg (· <$> _) (funext word256ToBytes_eq_toU8_keyToBytes32)
  have hBij : Function.Bijective wordToVec32Hndl :=
    Function.bijective_iff_has_inverse.mpr ⟨fun v => CryptoGames.HKDF.bytesToKey32 v.toList,
      bytesToKey32_keyToBytes32, fun v => Subtype.ext (keyToBytes32_bytesToKey32 v.toList v.2)⟩
  rw [heq, bind_map_left]
  exact congrArg (· {true})
    (((Computational.Proofs.GameHop.Rnd.evalDistEq_marginal_fst_bind_of_bijective
        bijective_splitTape160Hndl (fun v => k (vecU8 v))).trans
      (Computational.Proofs.GameHop.Rnd.evalDistEq_uniformSample_bind_of_bijective
        hBij (fun v => k (vecU8 v))).symm).evalDist_eq)

/-! ## Step monotonicity & stickiness for `cliHndlDrvImplProj` -/

theorem cliHndlDrvImplProj_revealDhSecrets_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (mode : BHDrvMode S)
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S) :
    (((cliHndlDrvImplProj S ℓ P run W qep decT encT ext mode
        (.inl (.inl (.inr .revealDhSecrets)))).run ds).run st) =
      pure ((.dhSecretsResp
        (st.principals.map (fun (_, e) => e.secIKA0))
        (st.spkBundles.map (fun (_, b) => b.spkSk))
        (st.opkEntries.map (fun (_, o) => o.opkSk))
        (st.sessions.map (fun s => s.ekASk)), ds), st) := by
  simp [cliHndlDrvImplProj, SignalPqxdh.pqxdhKeyIndImpl]

theorem cliHndlDrvImplProj_spkAndTapesMono (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S) (q : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode q).run ds).run st),
      CliSpkAndTapesMono st y.2 ds y.1.2 := by
  rcases q with ((uq | kq) | ctlq) | iq
  · exact cliDrvImpl_spkAndTapesMono S ℓ P run W qep decT encT mode (.inl (.inl (.inl uq))) st ds
  · cases kq with
    | revealDhSecrets =>
      intro y hy; rw [cliHndlDrvImplProj_revealDhSecrets_run, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact CliSpkAndTapesMono.refl st ds
    | _ => exact cliDrvImpl_spkAndTapesMono S ℓ P run W qep decT encT mode _ st ds
  · exact cliDrvImpl_spkAndTapesMono S ℓ P run W qep decT encT mode (.inl (.inr ctlq)) st ds
  · exact cliDrvImpl_spkAndTapesMono S ℓ P run W qep decT encT mode (.inr iq) st ds

theorem simulateQ_cliHndlDrvImplProj_spkAndTapesMono (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt α : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S) (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((simulateQ (cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode)
        oa).run ds).run st),
      CliSpkAndTapesMono st y.2 ds y.1.2 := by
  induction oa using OracleComp.inductionOn generalizing st ds with
  | pure _ =>
    intro y hy
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact CliSpkAndTapesMono.refl st ds
  | query_bind q _ ih =>
    intro y hy; rw [simulateQ_query_bind_run_hndl, MonadAttach.mem_support_bind] at hy; rcases hy with ⟨z, hz, hy⟩
    exact (cliHndlDrvImplProj_spkAndTapesMono S ℓ P run W qep decT encT mode q st ds z hz).trans
      (ih z.1.1 z.2 z.1.2 y hy)

theorem probExpect_simulateQ_cliHndlBadKem_eq_one_of_bad (S : SignalPqxdh.Setup) (ℓ : ℕ)
    {Pt α : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S)
    (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (hBad : cliClause2BadKemBool S P st ds = true) :
    SignalPqxdh.Security.probExpect
      (((simulateQ (cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode) oa).run ds).run st)
      (fun y => 𝒟[(pure (cliClause2BadKemBool S P y.2 y.1.2) : ProbComp Bool)] {true}) = 1 :=
  (le_antisymm
    (SignalPqxdh.Security.probExpect_mono_of_support _ _ _ fun _ _ => measure_le_one _ _)
    (SignalPqxdh.Security.probExpect_mono_of_support _ _ _ fun y hy => by
      simp [cliClause2BadKemBool_mono P
        (simulateQ_cliHndlDrvImplProj_spkAndTapesMono S ℓ P run W qep decT encT mode oa st ds y hy) hBad])).trans
    (SignalPqxdh.Security.probExpect_const _ 1)

/-! ## Potential proof for `cliHndlDrvImplProj` -/

private def PreservesKemStateHndl {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (st st' : SignalPqxdh.KeyIndState S) (ds ds' : ModelDriverState S ℓ) : Prop :=
  ds'.initTapes = ds.initTapes ∧
  (st'.spkBundles = st.spkBundles ∨
    ∃ key, st'.spkBundles = st.spkBundles.map (fun (idx, e) =>
      if idx == key then (idx, { e with revealed := true }) else (idx, e))) ∧
  (∀ sEntry ∈ st.sessions, ∃ sEntry' ∈ st'.sessions, sEntry'.sid = sEntry.sid)

private theorem PreservesKemStateHndl.refl {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    PreservesKemStateHndl st st ds ds :=
  ⟨rfl, Or.inl rfl, fun sEntry hs => ⟨sEntry, hs, rfl⟩⟩

private theorem PreservesKemStateHndl.bhDrvMirror {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) :
    PreservesKemStateHndl st st ds (CryptoVerification.E2E.bhDrvMirror ds q r) :=
  ⟨rfl, Or.inl rfl, fun sEntry hs => ⟨sEntry, hs, rfl⟩⟩

private theorem cliRunStdSM_preservesKemStateHndl (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : ModelDriverState S ℓ) (i : ℕ) (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : CryptoGames.SM.GameState BinState (Plain ℓ) CryptoVerification.E2E.Bytes)
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (st : SignalPqxdh.KeyIndState S) :
    ∀ y ∈ support (((cliRunStdSM S ℓ run W qep decT encT ds i bi im gs q).run ds).run st),
      PreservesKemStateHndl st y.2 ds y.1.2 := by
  intro y hy
  unfold cliRunStdSM at hy
  simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl,
    StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
  rcases hy with ⟨⟨r, gsOut⟩, _, rfl⟩
  exact ⟨rfl, Or.inl rfl, fun sEntry hs => ⟨sEntry, hs, rfl⟩⟩

private theorem cliStepLocalSM_preservesKemStateHndl (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : ModelDriverState S ℓ) (i : ℕ) (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : CryptoGames.SM.GameState BinState (Plain ℓ) CryptoVerification.E2E.Bytes)
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (st : SignalPqxdh.KeyIndState S) :
    ∀ y ∈ support (((cliStepLocalSM S ℓ run W qep decT encT ds i bi im gs q).run ds).run st),
      PreservesKemStateHndl st y.2 ds y.1.2 := by
  intro y hy
  rcases q with (((_ | ⟨p, _⟩) | ⟨p, _⟩) | _) <;>
    try exact cliRunStdSM_preservesKemStateHndl S ℓ run W qep decT encT ds i bi im gs _ st y hy
  all_goals
    cases p <;> unfold cliStepLocalSM at hy <;> dsimp only at hy <;> split_ifs at hy <;>
      first
      | (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
         subst hy
         exact PreservesKemStateHndl.refl st ds)
      | (simp only [StateT.run_bind, StateT.run_pure, MonadAttach.mem_support_bind,
           support_pure, Set.mem_singleton_iff] at hy
         rcases hy with ⟨⟨⟨r, ds'⟩, st'⟩, hr, rfl⟩
         exact cliRunStdSM_preservesKemStateHndl S ℓ run W qep decT encT ds i bi im gs _ st
           ((r, ds'), st') hr)
      | exact cliRunStdSM_preservesKemStateHndl S ℓ run W qep decT encT ds i bi im gs _ st y hy

private theorem cliDrvSM_preservesKemStateHndl (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (iq : (cliGameDrSpec ℓ (BitVec 512)).Domain) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((cliDrvSM S ℓ run W qep decT encT bhNoExtWithSpqr iq).run ds).run st),
      PreservesKemStateHndl st y.2 ds y.1.2 := by
  intro y hy; rcases iq with ⟨i, q⟩
  unfold cliDrvSM at hy
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  split_ifs at hy
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact PreservesKemStateHndl.refl st ds
  cases hbi : ds.bhInsts[i]? with
  | none =>
    simp only [hbi, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact PreservesKemStateHndl.refl st ds
  | some bi =>
    cases him : ds.instMeta[i]? with
    | none =>
      simp only [hbi, him, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact PreservesKemStateHndl.refl st ds
    | some im =>
      simp only [hbi, him] at hy; split_ifs at hy
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hy
        subst hy
        exact PreservesKemStateHndl.refl st _
      cases hgs : bi.gs with
      | none =>
        simp only [hgs, bhNoExtWithSpqr, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact PreservesKemStateHndl.refl st _
      | some gs =>
        simp only [hgs] at hy
        exact cliStepLocalSM_preservesKemStateHndl S ℓ run W qep decT encT ds i bi im gs q st y hy

private theorem pqxdhKeyIndImpl_testSession_preserves_hndl (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (st : SignalPqxdh.KeyIndState S) :
    ∀ x ∈ support ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run st),
      x.2.spkBundles = st.spkBundles ∧
      ∀ sEntry ∈ st.sessions, ∃ sEntry' ∈ x.2.sessions, sEntry'.sid = sEntry.sid := by
  intro x hx
  unfold SignalPqxdh.pqxdhKeyIndImpl at hx
  dsimp only at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  split_ifs at hx
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, fun s hs => ⟨s, hs, rfl⟩⟩
  all_goals
    cases h1 : st.sessions.find? (fun e => e.sid == sid) with
    | none =>
      simp only [h1] at hx
      cases h2 : st.respSessions.find? (fun r => r.sid == sid) <;>
        (simp only [h2, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, fun s hs => ⟨s, hs, rfl⟩⟩)
    | some _ =>
      simp only [h1, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hx; subst hx
      exact ⟨rfl, fun s hs =>
        ⟨if s.sid == sid then { s with tested := true } else s, List.mem_map.mpr ⟨s, hs, rfl⟩, by split_ifs <;> rfl⟩⟩

private theorem pqxdhKeyIndImpl_revealSpkSk_preserves_hndl (useRo : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) (st : SignalPqxdh.KeyIndState S) :
    ∀ x ∈ support ((SignalPqxdh.pqxdhKeyIndImpl useRo S P (.revealSpkSk u j)).run st),
      (x.2.spkBundles = st.spkBundles ∨
       ∃ key, x.2.spkBundles = st.spkBundles.map (fun (idx, bEntry) =>
         if idx == key then (idx, { bEntry with revealed := true }) else (idx, bEntry))) ∧
      x.2.sessions = st.sessions := by
  intro x hx
  unfold SignalPqxdh.pqxdhKeyIndImpl at hx
  dsimp only at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  cases hFind : st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
  | none =>
    simp only [hFind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Or.inl rfl, rfl⟩
  | some _ =>
    simp only [hFind, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
      Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Or.inr ⟨(u.val, j.val), rfl⟩, rfl⟩

private theorem cliDrvStart_preservesKemStateHndl (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams)
    (mode : BHDrvMode S) (sid : SignalPqxdh.SessionId S) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((cliDrvStart S ℓ P run W mode sid).run ds).run st), PreservesKemStateHndl st y.2 ds y.1.2 := by
  intro y hy
  unfold cliDrvStart at hy
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  rcases hG : bhDrvGuard ds sid with _ | ⟨hdr, bnd, u_resp, j_resp⟩ <;> rw [hG] at hy
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact PreservesKemStateHndl.refl st ds
  · dsimp only at hy
    simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl, StateT.run_get,
      pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hy
    rcases hy with ⟨⟨r_test, st_test⟩, hTest, hy⟩
    obtain ⟨hSpk1, hSess1⟩ := pqxdhKeyIndImpl_testSession_preserves_hndl S P sid st (r_test, st_test) hTest
    cases r_test with
    | drKeyResp dk =>
      dsimp only at hy; simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl,
        pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨⟨r_rev, st_rev⟩, hRev, hy⟩
      obtain ⟨hSpk2, hSess2⟩ :=
        pqxdhKeyIndImpl_revealSpkSk_preserves_hndl false S P u_resp j_resp st_test (r_rev, st_rev) hRev
      have hPres_rev : ∀ ds' : ModelDriverState S ℓ, ds'.initTapes =
        ds.initTapes → PreservesKemStateHndl st st_rev ds ds' :=
        fun ds' hT => ⟨hT, hSpk1 ▸ hSpk2, hSess2 ▸ hSess1⟩
      cases r_rev with
      | spkSkResp spkSk =>
        dsimp only at hy; simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl,
          pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hy
        rcases hy with ⟨t_dr, _, hy⟩
        repeat (first
          | ((try simp only [StateT.run_pure] at hy); simp only [support_pure,
              Set.mem_singleton_iff] at hy; subst hy; exact PreservesKemStateHndl.refl st ds)
          | (simp only [StateT.run_bind, stateT_run_lift_hndl, StateT.run_set, StateT.run_pure,
              pure_bind, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hPres_rev _ rfl)
          | (split at hy; (try simp only [StateT.run_bind] at hy); (try simp only [StateT.run_pure] at hy)))
      | _ =>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact PreservesKemStateHndl.refl st ds
    | _ =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact PreservesKemStateHndl.refl st ds

private theorem pqxdhKeyIndImpl_preserves_spk_and_sess_hndl (useRo : Bool)
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S)
      (st : SignalPqxdh.KeyIndState S)
    (hNot : match q with
      | .genSPK _ _ | .revealSpkSk _ _ | .testSession _ | .revealSessionKey _
      | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => False | _ => True) :
    SignalPqxdh.Security.PreservesAt (fun s : SignalPqxdh.KeyIndState S => (s.spkBundles, s.sessions))
      st (SignalPqxdh.pqxdhKeyIndImpl useRo S P q) := by
  cases q with
  | genSPK _ _ | revealSpkSk _ _ | testSession _ | revealSessionKey _ | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
    exact False.elim hNot
  | _ =>
    unfold SignalPqxdh.pqxdhKeyIndImpl; dsimp only
    repeat (first
      | with_reducible apply SignalPqxdh.Security.PreservesAt.pure
      | with_reducible apply SignalPqxdh.Security.PreservesAt.get_bind
      | (with_reducible apply SignalPqxdh.Security.PreservesAt.liftM_bind; intro _)
      | ((with_reducible apply SignalPqxdh.Security.PreservesAt.recordKeyIndResp_pure); intro _; rfl)
      | ((with_reducible apply SignalPqxdh.Security.PreservesAt.set_bind); rfl)
      | split)

private theorem bhDrvMirror_lift_preservesKemStateHndl (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (m_st : StateT (SignalPqxdh.KeyIndState S) ProbComp SignalPqxdh.KeyIndResponse)
    (q : SignalPqxdh.KeyIndQuery S) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (h : ∀ x ∈ support (m_st.run st), PreservesKemStateHndl st x.2 ds ds) :
    ∀ y ∈ support (((do let r ← StateT.lift m_st; modify (fun ds => bhDrvMirror ds q r); return r :
        BHDrvM S ℓ SignalPqxdh.KeyIndResponse).run ds).run st), PreservesKemStateHndl st y.2 ds y.1.2 := by
  intro y hy
  simp only [StateT.run_bind, stateT_run_lift_hndl, StateT.run_modify, StateT.run_pure,
    pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
  rcases hy with ⟨⟨r, st'⟩, hmem, rfl⟩; exact h (r, st') hmem

private theorem preservesKemStateHndl_of_preserves_spk_and_sess {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (m_st : StateT (SignalPqxdh.KeyIndState S) ProbComp SignalPqxdh.KeyIndResponse)
    (q : SignalPqxdh.KeyIndQuery S) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (hPres : SignalPqxdh.Security.PreservesAt
      (fun s : SignalPqxdh.KeyIndState S => (s.spkBundles, s.sessions)) st m_st) :
    ∀ y ∈ support (((do let r ← StateT.lift m_st; modify (fun ds => bhDrvMirror ds q r); return r :
        BHDrvM S ℓ SignalPqxdh.KeyIndResponse).run ds).run st), PreservesKemStateHndl st y.2 ds y.1.2 :=
  bhDrvMirror_lift_preservesKemStateHndl S m_st q st ds fun x hx =>
    let hEq := Prod.mk.inj (hPres x hx); ⟨rfl, Or.inl hEq.1, fun s hs => ⟨s, hEq.2 ▸ hs, rfl⟩⟩

private theorem bhDrvKeyInd_preservesKemStateHndl_or_gen_or_init (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S) (st : SignalPqxdh.KeyIndState S)
      (ds : ModelDriverState S ℓ) :
    (∀ y ∈ support (((bhDrvKeyInd S ℓ P false q).run ds).run st), PreservesKemStateHndl st y.2 ds y.1.2) ∨
    (∃ u j, q = .genSPK u j) ∨ (∃ u i bnd, q = .initiateOPK u i bnd) ∨ (∃ u i bnd, q = .initiateNoOPK u i bnd) := by
  cases q with
  | genSPK u j => exact Or.inr (Or.inl ⟨u, j, rfl⟩)
  | initiateOPK u i bnd => exact Or.inr (Or.inr (Or.inl ⟨u, i, bnd, rfl⟩))
  | initiateNoOPK u i bnd => exact Or.inr (Or.inr (Or.inr ⟨u, i, bnd, rfl⟩))
  | testSession _ | revealDhSecrets =>
    exact Or.inl fun y hy => by simp only [bhDrvKeyInd, StateT.run_pure, support_pure,
                                 Set.mem_singleton_iff] at hy; subst hy; exact PreservesKemStateHndl.refl st ds
  | roQuery _ =>
    exact Or.inl fun y hy => by
      simp only [bhDrvKeyInd, StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl,
        StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨⟨_, _⟩, _, rfl⟩; exact PreservesKemStateHndl.refl st ds
  | initPrin u =>
    refine Or.inl ?_; unfold bhDrvKeyInd; dsimp only; simp only [Bool.not_false, ↓reduceIte]
    refine bhDrvMirror_lift_preservesKemStateHndl S _ (.initPrin u) st ds fun x hx => ?_
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    split_ifs at hx
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact PreservesKemStateHndl.refl st ds
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; exact PreservesKemStateHndl.refl st ds
  | genOPK _ _ _ | registerKey _ =>
    exact Or.inl (preservesKemStateHndl_of_preserves_spk_and_sess _ _ st ds
      (pqxdhKeyIndImpl_preserves_spk_and_sess_hndl false S P _ st trivial))
  | corruptIK _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ =>
    refine Or.inl fun y hy => ?_; unfold bhDrvKeyInd at hy
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
    split_ifs at hy
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact PreservesKemStateHndl.refl st ds
    · exact preservesKemStateHndl_of_preserves_spk_and_sess _ _ st ds
        (pqxdhKeyIndImpl_preserves_spk_and_sess_hndl false S P _ st trivial) y hy
  | revealSpkSk u j =>
    refine Or.inl (bhDrvMirror_lift_preservesKemStateHndl S _ (.revealSpkSk u j) st ds fun x hx => ?_)
    obtain ⟨hSpk, hSess⟩ := pqxdhKeyIndImpl_revealSpkSk_preserves_hndl false S P u j st x hx
    exact ⟨rfl, hSpk, fun s hs => ⟨s, hSess ▸ hs, rfl⟩⟩
  | revealSessionKey sid =>
    refine Or.inl (bhDrvMirror_lift_preservesKemStateHndl S _ (.revealSessionKey sid) st ds fun x hx => ?_)
    unfold SignalPqxdh.pqxdhKeyIndImpl at hx
    dsimp only at hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    cases h1 : st.sessions.find? (fun e => e.sid == sid) with
    | none =>
      simp only [h1] at hx
      cases h2 : st.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        simp only [h2, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact PreservesKemStateHndl.refl st ds
      | some _ =>
        simp only [h2] at hx; split_ifs at hx <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff] at hx; subst hx; exact PreservesKemStateHndl.refl st ds)
    | some _ =>
      simp only [h1] at hx; split_ifs at hx
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact PreservesKemStateHndl.refl st ds
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨rfl, Or.inl rfl, fun s hs =>
          ⟨if s.sid == sid then { s with revealed := true } else s, List.mem_map.mpr ⟨s, hs, rfl⟩,
            by split_ifs <;> rfl⟩⟩

private def ValidCliBadKemStateHndl (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) : Prop :=
  SignalPqxdh.Security.ValidSpkBundlesKem S st.spkBundles ∧
  (∀ e ∈ ds.initTapes,
    SignalPqxdh.Security.IsSendSessionId S e.1 ∧ ∃ sEntry ∈ st.sessions, sEntry.sid = e.1) ∧
  (ds.initTapes.map (fun e => SignalPqxdh.Security.sessSlotFlatIdx S e.1)).Nodup

private theorem validCliBadKemStateHndl_empty (S : SignalPqxdh.Setup) (ℓ : ℕ) (secb : Bool) :
    ValidCliBadKemStateHndl S (SignalPqxdh.KeyIndState.empty S secb) ({} : ModelDriverState S ℓ) :=
  ⟨SignalPqxdh.Security.validSpkBundlesKem_nil S,
   fun _ h => False.elim (List.not_mem_nil h),
   List.nodup_nil⟩

private theorem PreservesKemStateHndl.valid {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {st st' : SignalPqxdh.KeyIndState S} {ds ds' : ModelDriverState S ℓ}
    (hP : PreservesKemStateHndl st st' ds ds') (hV : ValidCliBadKemStateHndl S st ds) :
    ValidCliBadKemStateHndl S st' ds' :=
  ⟨hP.2.1.elim (· ▸ hV.1) fun ⟨k, hM⟩ =>
    hM ▸ (SignalPqxdh.Security.validSpkBundlesKem_map_revealed S k st.spkBundles hV.1).1,
   fun e he => by
     obtain ⟨hSend, sEntry, hs, hsid⟩ := hV.2.1 e (hP.1 ▸ he)
     obtain ⟨sEntry', hs', hsid'⟩ := hP.2.2 sEntry hs
     exact ⟨hSend, sEntry', hs', hsid'.trans hsid⟩,
   hP.1 ▸ hV.2.2⟩

private theorem reverse_getElem?_cons_hndl {α : Type} (x : α) (xs : List α) (ord : ℕ) :
    (x :: xs).reverse[ord]? =
      if ord < xs.length then xs.reverse[ord]? else if ord = xs.length then some x else none := by
  rw [List.reverse_cons, List.getElem?_append]
  have hlen : xs.reverse.length = xs.length := List.length_reverse
  by_cases h1 : ord < xs.length
  · simp [h1, hlen]
  · by_cases h2 : ord = xs.length
    · subst h2; simp [hlen]
    · simp only [h1, h2, hlen, ↓reduceIte]
      exact List.getElem?_eq_none (by rw [List.length_singleton]; omega)

private theorem nodup_map_lt_length_le_hndl {α : Type} (f : α → ℕ) (N : ℕ) (xs : List α)
    (hLt : ∀ x ∈ xs, f x < N) (hNodup : (xs.map f).Nodup) : xs.length ≤ N := by
  calc xs.length = (xs.map f).length := (List.length_map f).symm
    _ = (xs.map f).toFinset.card := (List.toFinset_card_of_nodup hNodup).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card fun y hy => by
        rw [List.mem_toFinset, List.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Finset.mem_range.mpr (hLt x hx)
    _ = N := Finset.card_range N

private def cliClause2BadKemAtHndl (S : SignalPqxdh.Setup) {ℓ : ℕ} (P : SignalPqxdh.Primitives)
    (bOrd sOrd : ℕ) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) : Bool :=
  match st.spkBundles.reverse[bOrd]?, ds.initTapes.reverse[sOrd]? with
  | some (_, bEntry), some (_, _, bnd, t_init) => cliClause2BadKemPair P bnd t_init bEntry
  | _, _ => false

private noncomputable def cliKemCorrPotentialHndl (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (bOrd sOrd : ℕ)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) : ℝ≥0∞ :=
  match st.spkBundles.reverse[bOrd]?, ds.initTapes.reverse[sOrd]? with
  | none, none =>
      𝒟[do let seed ← SignalPqxdh.sampleRandom64; let r ← SignalPqxdh.sampleCoins32
           pure (SignalPqxdh.kemHonestExchangeFails P seed r)] {true}
  | some (_, bEntry), none =>
      𝒟[do let r ← SignalPqxdh.sampleCoins32
           pure (match P.kemEncaps bEntry.pqspkPk r with
             | none => false | some (ss, ct) => decide (P.kemDecaps bEntry.pqspkSk ct ≠ some ss))] {true}
  | none, some (_, _, _, t_init) =>
      𝒟[do let seed ← SignalPqxdh.sampleRandom64
           pure (SignalPqxdh.kemHonestExchangeFails P seed (tapeKemCoins t_init))] {true}
  | some (_, bEntry), some (_, _, bnd, t_init) =>
      𝒟[(pure (cliClause2BadKemPair P bnd t_init bEntry) : ProbComp Bool)] {true}

private theorem evalDist_cliClause2BadKemAtHndl_le_potential (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (bOrd sOrd : ℕ) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    𝒟[(pure (cliClause2BadKemAtHndl S P bOrd sOrd st ds) : ProbComp Bool)] {true} ≤
      cliKemCorrPotentialHndl S P bOrd sOrd st ds := by
  unfold cliClause2BadKemAtHndl cliKemCorrPotentialHndl
  rcases st.spkBundles.reverse[bOrd]? with _ | ⟨_, _⟩
  · simp
  · rcases ds.initTapes.reverse[sOrd]? with _ | ⟨_, _, _, _⟩ <;> simp

private theorem PreservesKemStateHndl.potential_eq {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (bOrd sOrd : ℕ) {st st' : SignalPqxdh.KeyIndState S} {ds ds' : ModelDriverState S ℓ}
    (hP : PreservesKemStateHndl st st' ds ds') :
    cliKemCorrPotentialHndl S P bOrd sOrd st' ds' = cliKemCorrPotentialHndl S P bOrd sOrd st ds := by
  unfold cliKemCorrPotentialHndl
  rw [hP.1]
  rcases hP.2.1 with hEq | ⟨key, hMap⟩
  · rw [hEq]
  · rw [hMap, ← List.map_reverse, List.getElem?_map]
    rcases st.spkBundles.reverse[bOrd]? with _ | ⟨idx, bEntry⟩
    · rfl
    · dsimp only [Option.map]
      rcases ds.initTapes.reverse[sOrd]? with _ | ⟨_, _, _, _⟩ <;> (split_ifs <;> rfl)

private theorem valid_and_potential_of_preserves {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (P : SignalPqxdh.Primitives) (bIdx sIdx : ℕ) {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ}
    {m : ProbComp ((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S)} (hV : ValidCliBadKemStateHndl S st ds)
    (hP : ∀ y ∈ support m, PreservesKemStateHndl st y.2 ds y.1.2) :
    (∀ y ∈ support m, ValidCliBadKemStateHndl S y.2 y.1.2) ∧
    SignalPqxdh.Security.probExpect m (fun y => cliKemCorrPotentialHndl S P bIdx sIdx y.2 y.1.2) ≤
      cliKemCorrPotentialHndl S P bIdx sIdx st ds :=
  ⟨fun y hy => (hP y hy).valid hV,
   SignalPqxdh.Security.probExpect_const_le_of_support _ _ _ fun y hy => le_of_eq ((hP y hy).potential_eq P bIdx sIdx)⟩

private theorem probExpect_cliKemCorrPotentialHndl_genSPK_le (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (u : Fin S.N_id) (j : Fin S.N_recv)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (_hV : SignalPqxdh.Security.ValidSpkBundlesKem S st.spkBundles)
    (_hFresh : st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false)
    (mkEntry : SignalPqxdh.Bytes × SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.SpkBundleEntry)
    (hpk : ∀ pair rPq, (mkEntry pair rPq).pqspkPk = pair.1)
    (hsk : ∀ pair rPq, (mkEntry pair rPq).pqspkSk = pair.2) (bOrd sOrd : ℕ) :
    SignalPqxdh.Security.probExpect (SignalPqxdh.sampleKemKeyGen P)
      (fun pair => SignalPqxdh.Security.probExpect SignalPqxdh.sampleRandom64
        (fun rPq => cliKemCorrPotentialHndl S P bOrd sOrd
          { st with spkBundles := ((u.val, j.val), mkEntry pair rPq) :: st.spkBundles } ds)) ≤
      cliKemCorrPotentialHndl S P bOrd sOrd st ds := by
  unfold cliKemCorrPotentialHndl cliClause2BadKemPair
  simp only [reverse_getElem?_cons_hndl]
  split_ifs with hlt heq
  · simp [SignalPqxdh.Security.probExpect_const]
  · have hnone' : st.spkBundles.reverse[bOrd]? = none := List.getElem?_eq_none (by simp [heq])
    rw [hnone']
    rcases ds.initTapes.reverse[sOrd]? with _ | ⟨_, _, bnd, t_init⟩
    · dsimp only
      simp only [hpk, hsk, SignalPqxdh.Security.probExpect_const]
      unfold SignalPqxdh.sampleKemKeyGen SignalPqxdh.kemHonestExchangeFails
      rw [evalDist_bind_true_eq_probExpect_hndl, SignalPqxdh.Security.probExpect_bind]
      simp only [SignalPqxdh.Security.probExpect_pure]
      exact le_rfl
    · dsimp only
      simp only [hpk, hsk, SignalPqxdh.Security.probExpect_const]
      unfold SignalPqxdh.sampleKemKeyGen
      rw [evalDist_bind_true_eq_probExpect_hndl, SignalPqxdh.Security.probExpect_bind]
      simp only [SignalPqxdh.Security.probExpect_pure]
      refine SignalPqxdh.Security.probExpect_mono_of_support _ _ _ fun seed _ => ?_
      by_cases hpq : bnd.pqspkB = (P.kemKeyGen seed).1
      · simp [SignalPqxdh.kemHonestExchangeFails, hpq]
        exact le_rfl
      · simp [hpq]
  · have hnone' : st.spkBundles.reverse[bOrd]? = none := List.getElem?_eq_none (by simp; omega)
    rw [hnone']
    simp [SignalPqxdh.Security.probExpect_const]

private theorem find?_sessSlotFlatIdx_none_of_fresh_hndl (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (sid : SignalPqxdh.SessionId S) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (hV : ValidCliBadKemStateHndl S st ds) (hSend : SignalPqxdh.Security.IsSendSessionId S sid)
    (hFresh : st.sessions.any (fun e => e.sid == sid) = false) :
    ds.initTapes.find? (fun e => SignalPqxdh.Security.sessSlotFlatIdx S e.1 ==
        SignalPqxdh.Security.sessSlotFlatIdx S sid) = none := by
  rw [List.find?_eq_none]
  intro e hmem hbeq
  obtain ⟨hSend_e, sEntry, hs, hsid_s⟩ := hV.2.1 e hmem
  have heq := SignalPqxdh.Security.sessSlotFlatIdx_inj S hSend_e hSend (beq_iff_eq.mp hbeq)
  have hany : st.sessions.any (fun x => x.sid == sid) = true := List.any_eq_true.mpr ⟨sEntry, hs, by simp [hsid_s, heq]⟩
  rw [hFresh] at hany
  cases hany

private theorem validCliBadKemStateHndl_cons_initiate (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput)
    (t_init : List.Vector (BitVec 8) 160) (entry : SignalPqxdh.KeyIndInitiatorEntry S)
    (roCache' : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)) (ds ds' : ModelDriverState S ℓ)
    (st : SignalPqxdh.KeyIndState S) (hV : ValidCliBadKemStateHndl S st ds)
    (hSend : SignalPqxdh.Security.IsSendSessionId S sid)
    (hFresh : st.sessions.any (fun e => e.sid == sid) = false) (hSid : entry.sid = sid)
    (hTapes : ds'.initTapes = (sid, u, bundle, t_init) :: ds.initTapes) :
    ValidCliBadKemStateHndl S { st with sessions := entry :: st.sessions, roCache := roCache' } ds' := by
  refine ⟨hV.1, fun e he => ?_, ?_⟩
  · rcases List.mem_cons.mp (hTapes ▸ he) with rfl | hmem
    · exact ⟨hSend, entry, List.mem_cons_self, hSid⟩
    · obtain ⟨hSend_e, sEntry, hs, hsid_s⟩ :=
        hV.2.1 e hmem; exact ⟨hSend_e, sEntry, List.mem_cons_of_mem entry hs, hsid_s⟩
  · rw [hTapes, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, hV.2.2⟩
    rcases List.mem_map.mp h with ⟨e, hmem, heq⟩
    exact List.find?_eq_none.mp (find?_sessSlotFlatIdx_none_of_fresh_hndl S sid st ds hV hSend hFresh) e hmem
      (beq_iff_eq.mpr heq)

private theorem probExpect_cliKemCorrPotentialHndl_initiate_le (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bundle : SignalPqxdh.PreKeyBundleInput) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (_hV : ValidCliBadKemStateHndl S st ds) (_hSend : SignalPqxdh.Security.IsSendSessionId S sid)
    (_hFresh : st.sessions.any (fun e => e.sid == sid) = false) (bOrd sOrd : ℕ) :
    SignalPqxdh.Security.probExpect ($ᵗ List.Vector (BitVec 8) 160)
      (fun t_init => cliKemCorrPotentialHndl S P bOrd sOrd st
        { ds with initTapes := (sid, u, bundle, t_init) :: ds.initTapes }) ≤
      cliKemCorrPotentialHndl S P bOrd sOrd st ds := by
  unfold cliKemCorrPotentialHndl cliClause2BadKemPair
  simp only [reverse_getElem?_cons_hndl]
  split_ifs with hlt heq
  · simp [SignalPqxdh.Security.probExpect_const]
  · have hnone' : ds.initTapes.reverse[sOrd]? = none := List.getElem?_eq_none (by simp [heq])
    rw [hnone']
    rcases st.spkBundles.reverse[bOrd]? with _ | ⟨_, bEntry⟩
    · dsimp only
      rw [probExpect_tapeKemCoins_eq_sampleCoins32_hndl
        (fun r => do let seed ← SignalPqxdh.sampleRandom64; pure (SignalPqxdh.kemHonestExchangeFails P seed r))]
      simp only [evalDist_bind_true_eq_probExpect_hndl]
      exact le_of_eq (SignalPqxdh.Security.probExpect_swap _ _ _)
    · dsimp only
      refine le_trans
        (b := SignalPqxdh.Security.probExpect ($ᵗ List.Vector (BitVec 8) 160) (fun t_init =>
          𝒟[(pure (match P.kemEncaps bEntry.pqspkPk (tapeKemCoins t_init) with | none => false
                                                                               | some (ss, ct) =>
                                                                                 decide (P.kemDecaps bEntry.pqspkSk
                                                                                   ct ≠ some ss)) :
                                                                                     ProbComp Bool)] {true}))
        (SignalPqxdh.Security.probExpect_mono_of_support _ _ _ fun t_init _ => by
          by_cases hpq : bundle.pqspkB = bEntry.pqspkPk
          · simp [hpq]
            exact le_rfl
          · simp [hpq]) (le_of_eq ?_)
      rw [probExpect_tapeKemCoins_eq_sampleCoins32_hndl (fun r => (pure (match P.kemEncaps bEntry.pqspkPk r with
        | none => false | some (ss, ct) => decide (P.kemDecaps bEntry.pqspkSk ct ≠ some ss)) : ProbComp Bool)),
        SignalPqxdh.Security.evalDist_bind_true_eq_probExpect]
  · have hnone' : ds.initTapes.reverse[sOrd]? = none := List.getElem?_eq_none (by simp; omega)
    rw [hnone']
    simp [SignalPqxdh.Security.probExpect_const]

private theorem bhDrvMirror_wrapper_valid_and_potential_le_hndl (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (bIdx sIdx : ℕ) (m : BHDrvM S ℓ SignalPqxdh.KeyIndResponse)
    (q : SignalPqxdh.KeyIndQuery S) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (hm : (∀ y ∈ support ((m.run ds).run st), ValidCliBadKemStateHndl S y.2 y.1.2) ∧
      SignalPqxdh.Security.probExpect ((m.run ds).run st) (fun y => cliKemCorrPotentialHndl S P bIdx sIdx y.2 y.1.2) ≤
        cliKemCorrPotentialHndl S P bIdx sIdx st ds) :
    let m' :=
      (((do let r ← m; modify (fun ds => bhDrvMirror ds q r); return r :
                                                                BHDrvM S ℓ SignalPqxdh.KeyIndResponse).run ds).run st)
    (∀ y ∈ support m', ValidCliBadKemStateHndl S y.2 y.1.2) ∧
    SignalPqxdh.Security.probExpect m' (fun y => cliKemCorrPotentialHndl S P bIdx sIdx y.2 y.1.2) ≤
      cliKemCorrPotentialHndl S P bIdx sIdx st ds := by
  intro m'
  have hRunEq : m' = ((m.run ds).run st >>= fun y => pure ((y.1.1, bhDrvMirror y.1.2 q y.1.1), y.2)) := by
    simp only [m', StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
  rw [hRunEq]
  refine ⟨fun y hy => ?_, ?_⟩
  · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨z, hz, rfl⟩; exact (PreservesKemStateHndl.bhDrvMirror z.2 z.1.2 q z.1.1).valid (hm.1 z hz)
  · simp only [SignalPqxdh.Security.probExpect_bind, SignalPqxdh.Security.probExpect_pure]
    simpa only [show ∀ z : (SignalPqxdh.KeyIndResponse × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S,
      cliKemCorrPotentialHndl S P bIdx sIdx z.2 (bhDrvMirror z.1.2 q z.1.1) =
        cliKemCorrPotentialHndl S P bIdx sIdx z.2 z.1.2 from
      fun z => (PreservesKemStateHndl.bhDrvMirror z.2 z.1.2 q z.1.1).potential_eq P bIdx sIdx] using hm.2

private theorem bhRunInitiate_valid_and_potential_le_hndl (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput)
    (hSend : SignalPqxdh.Security.IsSendSessionId S sid) (bIdx sIdx : ℕ)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) (hV : ValidCliBadKemStateHndl S st ds) :
    let m := (((bhRunInitiate S P sid u bundle false).run ds).run st)
    (∀ y ∈ support m, ValidCliBadKemStateHndl S y.2 y.1.2) ∧
    SignalPqxdh.Security.probExpect m (fun y => cliKemCorrPotentialHndl S P bIdx sIdx y.2 y.1.2) ≤
      cliKemCorrPotentialHndl S P bIdx sIdx st ds := by
  intro m
  dsimp only [m]
  unfold bhRunInitiate
  simp only [StateT.run_bind, stateT_run_lift_hndl, StateT.run_get, pure_bind, bind_assoc]
  cases hFresh : st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [StateT.run_pure, SignalPqxdh.Security.probExpect_pure, hV]
    | some uPair =>
      rcases uPair with ⟨_, uEntry⟩
      dsimp only
      split_ifs
      · simp [StateT.run_pure, SignalPqxdh.Security.probExpect_pure, hV]
      · simp [StateT.run_pure, SignalPqxdh.Security.probExpect_pure, hV]
      · simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl, StateT.run_pure,
          pure_bind, bind_assoc,
          SignalPqxdh.Security.probExpect_bind, SignalPqxdh.Security.probExpect_pure,
            SignalPqxdh.Security.probExpect_const]
        exact ⟨fun y hy =>
          by simp only [MonadAttach.mem_support_bind, support_pure,
              Set.mem_singleton_iff] at hy; rcases hy with ⟨_, _, rfl⟩; exact hV, le_rfl⟩
      · rcases hEnc bundle.pqspkB with hNone | hSome
        · simp only [hNone, StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl, StateT.run_pure,
            pure_bind, bind_assoc,
            SignalPqxdh.Security.probExpect_bind, SignalPqxdh.Security.probExpect_pure,
              SignalPqxdh.Security.probExpect_const]
          exact ⟨fun y hy =>
            by simp only [MonadAttach.mem_support_bind, support_pure,
                Set.mem_singleton_iff] at hy; rcases hy with ⟨_, _, rfl⟩; exact hV, le_rfl⟩
        · simp only [hSome, SignalPqxdh.evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
            stateT_run_lift_hndl, stateT_run_monadLift_hndl, pure_bind, bind_assoc]
          refine ⟨fun y hy => ?_, ?_⟩
          · simp only [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨t_init, _, hy⟩
            rcases hKPR : SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ with _ | dk <;>
              (rw [hKPR] at hy; dsimp only at hy)
            · simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl,
                StateT.run_set, StateT.run_modify, pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hy
              rcases hy with ⟨_, _, hy⟩
              cases hFHP : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;>
                (rw [hFHP] at hy; simp only [StateT.run_pure, support_pure,
                  Set.mem_singleton_iff] at hy; subst hy; exact validCliBadKemStateHndl_cons_initiate S sid u
                    bundle t_init _ _ ds _ st hV hSend hFresh rfl rfl)
            · cases hFHP : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;>
                (rw [hFHP] at hy; simp only [StateT.run_bind, stateT_run_lift_hndl, StateT.run_set,
                  StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc, support_pure,
                  Set.mem_singleton_iff] at hy; subst hy; exact validCliBadKemStateHndl_cons_initiate S sid u
                    bundle t_init _ _ ds _ st hV hSend hFresh rfl rfl)
          · rw [SignalPqxdh.Security.probExpect_bind]
            refine (SignalPqxdh.Security.probExpect_mono_of_support _ _ _ fun t_init _ => ?_).trans
              (probExpect_cliKemCorrPotentialHndl_initiate_le S P sid u bundle st ds hV hSend hFresh bIdx sIdx)
            cases SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ <;>
              cases SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;>
              simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl, StateT.run_set,
                StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc,
                SignalPqxdh.Security.probExpect_bind, SignalPqxdh.Security.probExpect_pure] <;>
              first | exact le_rfl | exact SignalPqxdh.Security.probExpect_const_le_of_support _ _ _ (fun _ _ => le_rfl)
  · simp [StateT.run_pure, SignalPqxdh.Security.probExpect_pure, hV]

private theorem bhDrvKeyInd_valid_and_potential_le_hndl (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (bIdx sIdx : ℕ) (q : SignalPqxdh.KeyIndQuery S)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) (hV : ValidCliBadKemStateHndl S st ds) :
    (∀ y ∈ support (((bhDrvKeyInd S ℓ P false q).run ds).run st), ValidCliBadKemStateHndl S y.2 y.1.2) ∧
    SignalPqxdh.Security.probExpect (((bhDrvKeyInd S ℓ P false q).run ds).run st)
      (fun y => cliKemCorrPotentialHndl S P bIdx sIdx y.2 y.1.2) ≤
      cliKemCorrPotentialHndl S P bIdx sIdx st ds := by
  rcases bhDrvKeyInd_preservesKemStateHndl_or_gen_or_init S ℓ P q st ds with hPres | ⟨u, j, rfl⟩
                                                                                     | ⟨u, i, bnd, rfl⟩ | ⟨u, i, bnd, rfl⟩
  · exact valid_and_potential_of_preserves P bIdx sIdx hV hPres
  · unfold bhDrvKeyInd
    apply bhDrvMirror_wrapper_valid_and_potential_le_hndl
    unfold SignalPqxdh.pqxdhKeyIndImpl
    dsimp only
    simp only [StateT.run_bind, stateT_run_lift_hndl, StateT.run_get, StateT.run_pure, pure_bind, bind_assoc]
    cases hFresh : st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [StateT.run_pure, SignalPqxdh.Security.probExpect_pure, hV]
      | some uPair =>
        rcases uPair with ⟨_, uEntry⟩
        dsimp only
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind]
        refine ⟨fun y hy => by
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
          rcases hy with ⟨_, _, _, _, ⟨_, _⟩, _, _, _, rfl⟩
          exact ⟨SignalPqxdh.Security.validSpkBundlesKem_cons S u j _ st.spkBundles hV.1 hFresh, hV.2.1, hV.2.2⟩, ?_⟩
        simp only [SignalPqxdh.Security.probExpect_bind, SignalPqxdh.Security.probExpect_pure]
        refine SignalPqxdh.Security.probExpect_const_le_of_support _ _ _ fun spkSk _ =>
          SignalPqxdh.Security.probExpect_const_le_of_support _ _ _ fun rSpk _ =>
            probExpect_cliKemCorrPotentialHndl_genSPK_le S P u j st ds hV.1 hFresh
              (fun pair rPq =>
                ⟨spkSk, P.x25519Base spkSk,
                  P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC (P.x25519Base spkSk)) rSpk,
                pair.2, pair.1, P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pair.1) rPq, false⟩)
              (fun _ _ => rfl) (fun _ _ => rfl) bIdx sIdx
    · simp [StateT.run_pure, SignalPqxdh.Security.probExpect_pure, hV]
  · unfold bhDrvKeyInd
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp [StateT.run_pure, SignalPqxdh.Security.probExpect_pure, hV]
    · exact bhDrvMirror_wrapper_valid_and_potential_le_hndl S P bIdx sIdx _ _ st ds
        (bhRunInitiate_valid_and_potential_le_hndl S P enc hEnc (.sendOPK u i) u bnd trivial bIdx sIdx st ds hV)
  · unfold bhDrvKeyInd
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp [StateT.run_pure, SignalPqxdh.Security.probExpect_pure, hV]
    · exact bhDrvMirror_wrapper_valid_and_potential_le_hndl S P bIdx sIdx _ _ st ds
        (bhRunInitiate_valid_and_potential_le_hndl S P enc hEnc (.sendNoOPK u i) u bnd trivial bIdx sIdx st ds hV)

private theorem cliHndlDrvImplProj_valid_and_potential_le (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S) (bIdx sIdx : ℕ) (q : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) (hV : ValidCliBadKemStateHndl S st ds) :
    let m := (((cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode q).run ds).run st)
    (∀ y ∈ support m, ValidCliBadKemStateHndl S y.2 y.1.2) ∧
    SignalPqxdh.Security.probExpect m (fun y => cliKemCorrPotentialHndl S P bIdx sIdx y.2 y.1.2) ≤
      cliKemCorrPotentialHndl S P bIdx sIdx st ds := by
  intro m
  dsimp only [m]
  rcases q with ((uq | kq) | ctlq) | iq
  · have hUnif :
      (((cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode (.inl (.inl (.inl uq)))).run ds).run st) =
        (fun u => ((u, ds), st)) <$> (liftM (unifSpec.query uq) : ProbComp (unifSpec.Range uq)) := by
      simp [cliHndlDrvImplProj, cliDrvImpl, map_eq_bind_pure_comp, bind_assoc]
    rw [hUnif]
    refine valid_and_potential_of_preserves P bIdx sIdx hV fun y hy => by
      simp only [support_map, Set.mem_image] at hy; rcases hy with ⟨_, _, rfl⟩; exact PreservesKemStateHndl.refl st ds
  · cases kq with
    | revealDhSecrets =>
      rw [cliHndlDrvImplProj_revealDhSecrets_run]
      simp [SignalPqxdh.Security.probExpect_pure, hV]
    | _ =>
      simp only [cliHndlDrvImplProj, cliDrvImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact bhDrvKeyInd_valid_and_potential_le_hndl S ℓ P enc hEnc bIdx sIdx _ st ds hV
  · cases ctlq with
    | startDR sid =>
      exact valid_and_potential_of_preserves P bIdx sIdx hV
        (cliDrvStart_preservesKemStateHndl S ℓ P run W mode sid st ds)
  · exact valid_and_potential_of_preserves P bIdx sIdx hV
      (cliDrvSM_preservesKemStateHndl S ℓ run W qep decT encT iq st ds)

private theorem simulateQ_cliHndlDrvImplProj_valid_and_potential_le (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt α : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S) (bIdx sIdx : ℕ) (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) (hV : ValidCliBadKemStateHndl S st ds) :
    let m := (((simulateQ (cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode) oa).run ds).run st)
    (∀ y ∈ support m, ValidCliBadKemStateHndl S y.2 y.1.2) ∧
    SignalPqxdh.Security.probExpect m (fun y => cliKemCorrPotentialHndl S P bIdx sIdx y.2 y.1.2) ≤
      cliKemCorrPotentialHndl S P bIdx sIdx st ds := by
  intro m; induction oa using OracleComp.inductionOn generalizing st ds with
  | pure _ =>
    exact ⟨fun y hy =>
      by simp only [m, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hy; subst hy; exact hV,
            by simp [m, simulateQ_pure, StateT.run_pure, SignalPqxdh.Security.probExpect_pure]⟩
  | query_bind q _ ih =>
    dsimp only [m]; rw [simulateQ_query_bind_run_hndl]
    have hStep := cliHndlDrvImplProj_valid_and_potential_le S ℓ P enc hEnc run W qep decT encT mode bIdx sIdx q st ds hV
    refine ⟨fun y hy =>
      by rw [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨z, hz, hy⟩; exact
                                                                              (ih z.1.1 z.2 z.1.2
                                                                                (hStep.1 z hz)).1 y hy, ?_⟩
    rw [SignalPqxdh.Security.probExpect_bind]
    exact (SignalPqxdh.Security.probExpect_mono_of_support _ _ _ fun z hz =>
      (ih z.1.1 z.2 z.1.2 (hStep.1 z hz)).2).trans hStep.2

private theorem cliClause2BadKemBool_imp_any_double_range_of_lengths_hndl (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (nSpk nSend : ℕ) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (hSpk : st.spkBundles.length ≤ nSpk) (hSend : ds.initTapes.length ≤ nSend)
    (hBad : cliClause2BadKemBool S P st ds = true) :
    ((List.range nSpk).any (fun bOrd =>
      (List.range nSend).any (fun sOrd => cliClause2BadKemAtHndl S P bOrd sOrd st ds))) = true := by
  unfold cliClause2BadKemBool at hBad
  simp only [List.any_eq_true] at hBad
  rcases hBad with ⟨⟨sid, u, bnd, t_init⟩, ht, ⟨idx, bEntry⟩, hb, hpair⟩
  rcases List.mem_iff_getElem.mp (List.mem_reverse.mpr hb) with ⟨bOrd, hbOrd, hbGet⟩
  rcases List.mem_iff_getElem.mp (List.mem_reverse.mpr ht) with ⟨sOrd, hsOrd, htGet⟩
  simp only [List.any_eq_true, List.mem_range]
  refine ⟨bOrd, Nat.lt_of_lt_of_le (by simpa using hbOrd) hSpk,
    sOrd, Nat.lt_of_lt_of_le (by simpa using hsOrd) hSend, ?_⟩
  unfold cliClause2BadKemAtHndl
  rw [List.getElem?_eq_getElem hbOrd, hbGet, List.getElem?_eq_getElem hsOrd, htGet]
  exact hpair

private theorem validCliBadKemStateHndl_lengths_le {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ} (hV : ValidCliBadKemStateHndl S st ds) :
    st.spkBundles.length ≤ S.N_spk_tot ∧ ds.initTapes.length ≤ S.N_send_tot :=
  ⟨nodup_map_lt_length_le_hndl (fun e => SignalPqxdh.Security.spkSlotFlatIdx S e.1) S.N_spk_tot st.spkBundles
      (fun e he => SignalPqxdh.Security.spkSlotFlatIdx_lt S (hV.1.1 e he).1 (hV.1.1 e he).2) hV.1.2,
   nodup_map_lt_length_le_hndl (fun e => SignalPqxdh.Security.sessSlotFlatIdx S e.1) S.N_send_tot ds.initTapes
      (fun e he => SignalPqxdh.Security.sessSlotFlatIdx_lt S e.1 (hV.2.1 e he).1) hV.2.2⟩

private def isCliOnlineKiQueryHndl {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain) : Bool :=
  (q matches .inl (.inl (.inr _))) && !(q matches .inl (.inl (.inr (.roQuery _))))

private theorem bhRunInitiate_lengths_step_hndl (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bundle : SignalPqxdh.PreKeyBundleInput) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ z ∈ support (((bhRunInitiate S P sid u bundle false : BHDrvM S ℓ _).run ds).run st),
      z.2.spkBundles.length ≤ st.spkBundles.length + 1 ∧ z.1.2.initTapes.length ≤ ds.initTapes.length + 1 := by
  intro z hz
  unfold bhRunInitiate at hz
  simp only [StateT.run_bind, stateT_run_lift_hndl, StateT.run_get, pure_bind, bind_assoc] at hz
  cases hFresh : st.sessions.any (fun e => e.sid == sid)
  · rw [hFresh] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz
    cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
        rw [hFind] at hz; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | some p =>
        rw [hFind] at hz; dsimp only at hz
        split_ifs at hz
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        · simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl, StateT.run_pure,
            pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        · simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl,
            pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hz
          rcases hz with ⟨t_init, _, hz⟩
          cases hEnc : P.kemEncaps bundle.pqspkB (tapeKemCoins t_init) with
          | none =>
              rw [hEnc] at hz; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
          | some enc =>
              rw [hEnc] at hz
              simp only [SignalPqxdh.evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                stateT_run_lift_hndl, stateT_run_monadLift_hndl, pure_bind, bind_assoc] at hz
              rcases hKPR : SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ with _ | dk <;>
                (rw [hKPR] at hz; dsimp only at hz)
              · simp only [StateT.run_bind, stateT_run_lift_hndl, stateT_run_monadLift_hndl,
                  StateT.run_set, StateT.run_modify, pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hz
                rcases hz with ⟨_, _, hz⟩
                cases hFHP : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;>
                  (rw [hFHP] at hz; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz;
                   subst hz; simp)
              · cases hFHP : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;>
                  (rw [hFHP] at hz; simp only [StateT.run_bind, stateT_run_lift_hndl, StateT.run_set,
                    StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc, support_pure,
                    Set.mem_singleton_iff] at hz;
                   subst hz; simp)
  · rw [hFresh] at hz; simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private theorem cliHndlDrvImplProj_lengths_step (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    let d := if isCliOnlineKiQueryHndl q then 1 else 0
    ∀ y ∈ support (((cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode q).run ds).run st),
      y.2.spkBundles.length ≤ st.spkBundles.length + d ∧ y.1.2.initTapes.length ≤ ds.initTapes.length + d := by
  intro d y hy
  have hPresLen : ∀ {st' : SignalPqxdh.KeyIndState S} {ds' : ModelDriverState S ℓ},
      PreservesKemStateHndl st st' ds ds' →
      st'.spkBundles.length ≤ st.spkBundles.length + d ∧ ds'.initTapes.length ≤ ds.initTapes.length + d :=
    fun hP => ⟨by rcases hP.2.1 with hEq | ⟨_, hMap⟩ <;> [rw [hEq]; rw [hMap, List.length_map]] <;> omega,
               by rw [hP.1]; omega⟩
  rcases q with ((uq | kq) | ctlq) | iq
  · have hUnif :
      (((cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode (.inl (.inl (.inl uq)))).run ds).run st) =
        (fun u => ((u, ds), st)) <$> (liftM (unifSpec.query uq) : ProbComp (unifSpec.Range uq)) := by
      simp [cliHndlDrvImplProj, cliDrvImpl, map_eq_bind_pure_comp, bind_assoc]
    rw [hUnif, support_map, Set.mem_image] at hy
    rcases hy with ⟨_, _, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · by_cases hkq : kq = .revealDhSecrets
    · subst hkq
      rw [cliHndlDrvImplProj_revealDhSecrets_run, support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · have hEqProj : cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode (.inl (.inl (.inr kq))) =
          bhDrvKeyInd S ℓ P false kq := by
        cases kq with
        | revealDhSecrets => exact False.elim (hkq rfl)
        | _ => rfl
      rw [hEqProj] at hy
      rcases bhDrvKeyInd_preservesKemStateHndl_or_gen_or_init S ℓ P kq st ds with
        hPres | ⟨u, j, rfl⟩ | ⟨u, i, bnd, rfl⟩ | ⟨u, i, bnd, rfl⟩
      · exact hPresLen (hPres y hy)
      · have hd1 : d = 1 := rfl
        unfold bhDrvKeyInd at hy
        simp only [StateT.run_bind, stateT_run_lift_hndl, StateT.run_modify, StateT.run_pure,
          pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
        rcases hy with ⟨⟨r, st'⟩, hmem, rfl⟩
        unfold SignalPqxdh.pqxdhKeyIndImpl at hmem; dsimp only at hmem
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
        split_ifs at hmem
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩; simp [bhDrvMirror, hd1]
        · cases hFindU : st.principals.find? (fun (idx, _) => idx == u.val) with
          | none =>
              rw [hFindU] at hmem
              simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩; simp [bhDrvMirror, hd1]
          | some uPair =>
              rw [hFindU] at hmem; dsimp only at hmem
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
                Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩; simp [bhDrvMirror, hd1]
      · have hd1 : d = 1 := rfl
        unfold bhDrvKeyInd at hy
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
        split_ifs at hy
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; simp [hd1]
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
          rcases hy with ⟨z, hz, rfl⟩
          simpa [bhDrvMirror, hd1] using bhRunInitiate_lengths_step_hndl S P _ u bnd st ds z hz
      · have hd1 : d = 1 := rfl
        unfold bhDrvKeyInd at hy
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
        split_ifs at hy
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; simp [hd1]
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
          rcases hy with ⟨z, hz, rfl⟩
          simpa [bhDrvMirror, hd1] using bhRunInitiate_lengths_step_hndl S P _ u bnd st ds z hz
  · cases ctlq with | startDR sid =>
      exact hPresLen (cliDrvStart_preservesKemStateHndl S ℓ P run W mode sid st ds y hy)
  · exact hPresLen (cliDrvSM_preservesKemStateHndl S ℓ run W qep decT encT iq st ds y hy)

private theorem simulateQ_cliHndlDrvImplProj_lengths_le (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt α : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α) (q_on : ℕ)
    (hQb : OracleComp.IsQueryBoundP oa (fun q => isCliOnlineKiQueryHndl q = true) q_on)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((simulateQ (cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr mode) oa).run ds).run st),
      y.2.spkBundles.length ≤ st.spkBundles.length + q_on ∧ y.1.2.initTapes.length ≤ ds.initTapes.length + q_on := by
  induction oa using OracleComp.inductionOn generalizing st ds q_on with
  | pure _ =>
      intro y hy
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | query_bind q _ ih =>
      intro y hy
      rw [simulateQ_query_bind_run_hndl, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨z, hz, hy⟩
      have hStep := cliHndlDrvImplProj_lengths_step S ℓ P run W qep decT encT mode q st ds z hz
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hQb
      cases hOn : isCliOnlineKiQueryHndl q with
      | true =>
          have hPos : 0 < q_on := hQb.1.resolve_left (by simp [hOn])
          have hStep' : z.2.spkBundles.length ≤ st.spkBundles.length + 1 ∧
              z.1.2.initTapes.length ≤ ds.initTapes.length + 1 := by simpa [hOn] using hStep
          rcases ih z.1.1 (q_on - 1) (by simpa [hOn] using hQb.2 z.1.1) z.2 z.1.2 y hy with ⟨hB, hT⟩
          exact ⟨by omega, by omega⟩
      | false =>
          have hStep' : z.2.spkBundles.length ≤ st.spkBundles.length ∧
              z.1.2.initTapes.length ≤ ds.initTapes.length := by simpa [hOn] using hStep
          rcases ih z.1.1 q_on (by simpa [hOn] using hQb.2 z.1.1) z.2 z.1.2 y hy with ⟨hB, hT⟩
          exact ⟨by omega, by omega⟩

private theorem cliHndlFullPcsBadKemProb_le_bound_of_caps (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ) (hKem : SignalPqxdh.KemDeltaCorrectReal P δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) (nSpk nSend : ℕ)
    (hCaps : ∀ (bBit : Bool) (y : (Bool × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S),
      y ∈ support (((simulateQ
          (cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some bBit))
          A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true)) →
      y.2.spkBundles.length ≤ nSpk ∧ y.1.2.initTapes.length ≤ nSend) :
    (𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true}).toReal ≤
      (nSpk : ℝ) * (nSend : ℝ) * δ_kem := by
  let runSim : ProbComp (Bool × (Bool × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S) := do
    let bBit ← $ᵗ Bool
    let y ← ((simulateQ
            (cliHndlDrvImplProj S ℓ P run W qep decT encT bhNoExtWithSpqr
              (fun _ _ _ _ _ => some bBit)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true)
    return (bBit, y)
  have hExpEq : cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A =
    (runSim >>= fun (_, y) => pure (cliClause2BadKemBool S P y.2 y.1.2)) := by
    unfold cliHndlFullPcsRunBadKemExp runSim
    simp only [bind_assoc, pure_bind]
  rw [hExpEq]
  have hCaps_runSim : ∀ x ∈ support runSim, x.2.2.spkBundles.length ≤ nSpk ∧ x.2.1.2.initTapes.length ≤ nSend :=
    fun x hx => by
      simp only [runSim, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨bBit, _, y, hy, rfl⟩
      exact hCaps bBit y hy
  have hSim := fun bOrd sOrd (bBit : Bool) =>
    simulateQ_cliHndlDrvImplProj_valid_and_potential_le S ℓ P enc hEnc run W qep decT encT
      (fun _ _ _ _ _ => some bBit) bOrd sOrd A.run
      (SignalPqxdh.KeyIndState.empty S true) {} (validCliBadKemStateHndl_empty S ℓ true)
  have hPair_le : ∀ bOrd sOrd : ℕ,
    (𝒟[runSim >>=
      fun (_, y) => pure (cliClause2BadKemAtHndl S P bOrd sOrd y.2 y.1.2)] {true}).toReal ≤ δ_kem := fun bOrd sOrd => by
    have h_enn : 𝒟[runSim >>= fun (_, y) => pure (cliClause2BadKemAtHndl S P bOrd sOrd y.2 y.1.2)] {true} ≤
        cliKemCorrPotentialHndl S P bOrd sOrd (SignalPqxdh.KeyIndState.empty S true) ({} : ModelDriverState S ℓ) := by
      rw [SignalPqxdh.Security.evalDist_bind_true_eq_probExpect]
      simp only [runSim, SignalPqxdh.Security.probExpect_bind, SignalPqxdh.Security.probExpect_pure]
      exact SignalPqxdh.Security.probExpect_const_le_of_support _ _ _ fun bBit _ =>
        (SignalPqxdh.Security.probExpect_mono_of_support _ _ _ fun y _ =>
          evalDist_cliClause2BadKemAtHndl_le_potential S P bOrd sOrd y.2 y.1.2).trans (hSim bOrd sOrd bBit).2
    exact le_trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr h_enn) hKem
  calc (𝒟[runSim >>= fun (_, y) => pure (cliClause2BadKemBool S P y.2 y.1.2)] {true}).toReal
      ≤ (𝒟[runSim >>=
        fun (_, y) =>
          pure ((List.range nSpk).any
            (fun bOrd =>
              (List.range nSend).any (fun sOrd => cliClause2BadKemAtHndl S P bOrd sOrd y.2 y.1.2)))]
                {true}).toReal :=
        SignalPqxdh.Security.toReal_bind_bool_mono_of_support runSim _ _ fun x hx hBad =>
          cliClause2BadKemBool_imp_any_double_range_of_lengths_hndl S P nSpk nSend x.2.2 x.2.1.2
            (hCaps_runSim x hx).1 (hCaps_runSim x hx).2 hBad
    _ ≤ ∑ bOrd ∈ Finset.range nSpk,
        (𝒟[runSim >>=
          fun (_, y) =>
            pure ((List.range nSend).any (fun sOrd => cliClause2BadKemAtHndl S P bOrd sOrd y.2 y.1.2))]
              {true}).toReal :=
        SignalPqxdh.Security.toReal_any_range_le_sum runSim nSpk _
    _ ≤ ∑ bOrd ∈ Finset.range nSpk, ∑ sOrd ∈ Finset.range nSend,
        (𝒟[runSim >>= fun (_, y) => pure (cliClause2BadKemAtHndl S P bOrd sOrd y.2 y.1.2)] {true}).toReal :=
        Finset.sum_le_sum fun bOrd _ => SignalPqxdh.Security.toReal_any_range_le_sum runSim nSend _
    _ ≤ ∑ _bOrd ∈ Finset.range nSpk, ∑ _sOrd ∈ Finset.range nSend, δ_kem :=
        Finset.sum_le_sum fun bOrd _ => Finset.sum_le_sum fun sOrd _ => hPair_le bOrd sOrd
    _ = (nSpk : ℝ) * (nSend : ℝ) * δ_kem := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- Bounds the bad-KEM probability of `cliHndlFullPcsRunBadKemExp` (for any adversary `A`) by
`N_spk_tot * N_send_tot * δ_kem`. -/
theorem cliHndlFullPcsBadKemProb_le_bound (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ) (hKem : SignalPqxdh.KemDeltaCorrectReal P δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    (𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ_kem :=
  cliHndlFullPcsBadKemProb_le_bound_of_caps S ℓ qep P enc hEnc run W decT encT δ_kem hKem A
    S.N_spk_tot S.N_send_tot fun bBit y hy =>
    validCliBadKemStateHndl_lengths_le
      ((simulateQ_cliHndlDrvImplProj_valid_and_potential_le S ℓ P enc hEnc run W qep decT encT
        (fun _ _ _ _ _ => some bBit) 0 0 A.run (SignalPqxdh.KeyIndState.empty S true) {}
        (validCliBadKemStateHndl_empty S ℓ true)).1 y hy)

/-- Activity-bounded bad-KEM probability of `cliHndlFullPcsRunBadKemExp`:
`≤ activeSpkCount S q_on * activeSendCount S q_on * δ_kem`. -/
theorem cliHndlFullPcsBadKemProb_le_bound_active (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ) (hKem : SignalPqxdh.KemDeltaCorrectReal P δ_kem)
    (q_on : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hQb : OracleComp.IsQueryBoundP A.run
      (fun q => q matches .inl (.inl (.inr _)) && !(q matches .inl (.inl (.inr (.roQuery _))))) q_on) :
    (𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true}).toReal ≤
      (SignalPqxdh.activeSpkCount S q_on : ℝ) * (SignalPqxdh.activeSendCount S q_on : ℝ) * δ_kem :=
  cliHndlFullPcsBadKemProb_le_bound_of_caps S ℓ qep P enc hEnc run W decT encT δ_kem hKem A
    (SignalPqxdh.activeSpkCount S q_on) (SignalPqxdh.activeSendCount S q_on) fun bBit y hy => by
      have hStat := validCliBadKemStateHndl_lengths_le
        ((simulateQ_cliHndlDrvImplProj_valid_and_potential_le S ℓ P enc hEnc run W qep decT encT
          (fun _ _ _ _ _ => some bBit) 0 0 A.run (SignalPqxdh.KeyIndState.empty S true) {}
          (validCliBadKemStateHndl_empty S ℓ true)).1 y hy)
      have hOn := simulateQ_cliHndlDrvImplProj_lengths_le S ℓ P run W qep decT encT
        (fun _ _ _ _ _ => some bBit) A.run q_on hQb (SignalPqxdh.KeyIndState.empty S true) {} y hy
      simp only [SignalPqxdh.KeyIndState.empty, List.length_nil, Nat.zero_add] at hOn
      exact ⟨Nat.le_min.mpr ⟨hOn.1, hStat.1⟩, Nat.le_min.mpr ⟨hOn.2, hStat.2⟩⟩

/-- Activity-bounded `2 * 𝒟[cliHndlFullPcsRunBadKemExp ...] {true}` by
`2 * kemDecapsFailureTermActive S q_on δ_kem`. -/
theorem two_mul_cliHndlFullPcsBadKemProb_le_kemCorrTermActive (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    {Pt : Type} (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect P δ_kem)
    (q_on : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hQb : OracleComp.IsQueryBoundP A.run
      (fun q => q matches .inl (.inl (.inr _)) && !(q matches .inl (.inl (.inr (.roQuery _))))) q_on) :
    2 * 𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true} ≤
      2 * SignalPqxdh.Security.kemDecapsFailureTermActive S q_on δ_kem := by
  set δ' : ℝ≥0∞ := min δ_kem 1
  have hReal : 𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true} ≤
      ENNReal.ofReal (SignalPqxdh.Security.kemDecapsFailureTermActiveReal S q_on δ'.toReal) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (by
      have := cliHndlFullPcsBadKemProb_le_bound_active S ℓ qep P enc hEnc run W decT encT δ'.toReal
        hKem.min_one_real q_on A hQb
      unfold SignalPqxdh.Security.kemDecapsFailureTermActiveReal; linarith)
  rw [SignalPqxdh.Security.ofReal_kemDecapsFailureTermActiveReal S q_on
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))] at hReal
  exact mul_le_mul_of_nonneg_left
    (hReal.trans (SignalPqxdh.Security.kemDecapsFailureTermActive_mono (min_le_left δ_kem 1))) zero_le

/-- Activity-bounded `2 * 𝒟[cliHndlFullPcsRunBadKemExp ...] {true}` at `modelPrims X W`. -/
theorem two_mul_cliHndlFullPcsBadKemProb_modelPrims_le_kemCorrTermActive
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (X : UnreachedPqxdhPrimitives) (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (q_on : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hQb : OracleComp.IsQueryBoundP A.run
      (fun q => q matches .inl (.inl (.inr _)) && !(q matches .inl (.inl (.inr (.roQuery _))))) q_on) :
    2 * 𝒟[cliHndlFullPcsRunBadKemExp S (modelPrims X W) run W ℓ qep decT encT A] {true} ≤
      2 * SignalPqxdh.Security.kemDecapsFailureTermActive S q_on δ_kem :=
  two_mul_cliHndlFullPcsBadKemProb_le_kemCorrTermActive S ℓ qep (modelPrims X W)
    (fun pk r =>
      let (ct, ss) := W.Q.encaps (u8Vec SignalPqxdh.kyberPkLen pk) (u8Vec 32 r)
      (vecU8 ss, vecU8 ct))
    (fun pk => by
      dsimp only [modelPrims, blockLevelPrims]
      by_cases hpk : (pk.length == SignalPqxdh.kyberPkLen) = true
      · exact Or.inr (fun r => by simp [hpk])
      · exact Or.inl (fun r => by simp [hpk]))
    run W decT encT δ_kem hKem q_on A hQb

/-- Bounds the bad-KEM probability of `cliHndlRunBadKemExp` by `N_spk_tot * N_send_tot * δ_kem`. -/
theorem cliHndlBadKemProb_le_bound (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ) (hKem : SignalPqxdh.KemDeltaCorrectReal P δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    (𝒟[cliHndlRunBadKemExp S P run W ℓ qep decT encT A] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ_kem :=
  cliHndlFullPcsBadKemProb_le_bound S ℓ qep P enc hEnc run W decT encT δ_kem hKem (guardPostCorrCli A)

theorem two_mul_cliHndlFullPcsBadKemProb_le_kemCorrTerm (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    {Pt : Type} (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect P δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    2 * 𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true} ≤
      SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem := by
  set δ' : ℝ≥0∞ := min δ_kem 1
  have hδ' : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hReal : 2 * 𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true} ≤
      ENNReal.ofReal (SignalPqxdh.Security.kemDecapsFailureTermReal S δ'.toReal) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _))]
    apply ENNReal.ofReal_le_ofReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    have hBound := cliHndlFullPcsBadKemProb_le_bound S ℓ qep P enc hEnc run W decT encT δ'.toReal hKem.min_one_real A
    unfold SignalPqxdh.Security.kemDecapsFailureTermReal
    linarith
  rw [SignalPqxdh.Security.ofReal_kemDecapsFailureTermReal S hδ'] at hReal
  exact hReal.trans (SignalPqxdh.Security.kemDecapsFailureTerm_mono (min_le_left δ_kem 1))

theorem two_mul_cliHndlBadKemProb_le_kemCorrTerm (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect P δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    2 * 𝒟[cliHndlRunBadKemExp S P run W ℓ qep decT encT A] {true} ≤
      SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem :=
  two_mul_cliHndlFullPcsBadKemProb_le_kemCorrTerm S ℓ qep P enc hEnc run W decT encT δ_kem hKem
    (guardPostCorrCli A)

/-- Bounds `2 * 𝒟[cliHndlFullPcsRunBadKemExp ...] {true}` at `modelPrims X W` by
`kemDecapsFailureTerm S δ_kem`. -/
theorem two_mul_cliHndlFullPcsBadKemProb_modelPrims_le_kemCorrTerm
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (X : UnreachedPqxdhPrimitives) (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    2 * 𝒟[cliHndlFullPcsRunBadKemExp S (modelPrims X W) run W ℓ qep decT encT A] {true} ≤
      SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem :=
  two_mul_cliHndlFullPcsBadKemProb_le_kemCorrTerm S ℓ qep (modelPrims X W)
    (fun pk r =>
      let (ct, ss) := W.Q.encaps (u8Vec SignalPqxdh.kyberPkLen pk) (u8Vec 32 r)
      (vecU8 ss, vecU8 ct))
    (fun pk => by
      dsimp only [modelPrims, blockLevelPrims]
      by_cases hpk : (pk.length == SignalPqxdh.kyberPkLen) = true
      · exact Or.inr (fun r => by simp [hpk])
      · exact Or.inl (fun r => by simp [hpk]))
    run W decT encT δ_kem hKem A

/-- Bounds `2 * 𝒟[cliHndlRunBadKemExp ...] {true}` at `modelPrims X W` by `kemDecapsFailureTerm S δ_kem`. -/
theorem two_mul_cliHndlBadKemProb_modelPrims_le_kemCorrTerm
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (X : UnreachedPqxdhPrimitives) (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    2 * 𝒟[cliHndlRunBadKemExp S (modelPrims X W) run W ℓ qep decT encT A] {true} ≤
      SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem :=
  two_mul_cliHndlFullPcsBadKemProb_modelPrims_le_kemCorrTerm S ℓ qep X run W decT encT δ_kem hKem
    (guardPostCorrCli A)

end Computational.Proofs.Hndl.CompCli.HndlBadKemBound
