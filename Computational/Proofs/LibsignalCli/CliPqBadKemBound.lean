/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Game.StatementPq -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.CollisionsB -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.E2E.ComposedKeyIndHop
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.SignalPqxdh.Security.CollisionsC
import VCVio.EvalDist.Monad.Basic

/-!
# Bad-KEM event and ML-KEM correctness bound for `cliDrvImpl`

Defines the bad-KEM indicator `cliClause2BadKemBool` over initiator handshake tapes and responder
SPK bundles, proves its stickiness across `simulateQ (cliDrvImpl ...)`, and bounds its probability
by ML-KEM correctness (`cliBadKemProb_le_bound`, `two_mul_cliBadKemProb_modelPrims_le_kemCorrTerm`).
Also exports shared tag-3 pre-key wire decoding, protobuf length bounds, and Bob directory
well-formedness helpers reused by `CliPqAdapterSmBobSim`, `CliPqAdapterSmSendCorrA`, and
`CliPqRetainedDirEq`.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.E2E

open scoped BigOperators ENNReal
open Computational.Proofs.GameHop.Rnd (
  evalDistEq_marginal_fst_bind_of_bijective evalDistEq_uniformSample_bind_of_bijective
)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (IdentityKey PublicKey currentVersion versionByte)
open CryptoGames.LibsignalSessionApi (
  Prost.bytesField Prost.key Prost.uint32Field Prost.varint ProtoPreKeySignalMessage
)
open CryptoVerification.LibsignalProtoCodec (
  WireType encodeBytesField encodeKey encodeUint32Field encodeVarint encodeVarintAux
)
open CryptoVerification.LibsignalTripleRatchetRepr (utf8)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure
  encodeProto3BytesField encodeProto3Fixed64Field encodeProto3Uint32Field
)
open CryptoVerification.SignalSession (
  Address CliRun PqParty PqxdhPartyInSpecDomain baseKeysBytes encodeDir fileCapBytes
  kyberRecordBytes le32 markKyberUsed oneTimeRecordBytes partyAddress removeOpk signedRecordBytes
  textBytes
)
open SignalPqxdh.Security (
  IsSendSessionId PreservesAt ValidSpkBundlesKem evalDist_bind_true_eq_probExpect
  kemDecapsFailureTermActiveReal kemDecapsFailureTermReal probExpect probExpect_bind probExpect_const
  probExpect_const_le_of_support probExpect_mono_of_support probExpect_pure probExpect_swap
  sessSlotFlatIdx sessSlotFlatIdx_inj sessSlotFlatIdx_lt spkSlotFlatIdx spkSlotFlatIdx_lt
  toReal_any_range_le_sum toReal_bind_bool_mono_of_support validSpkBundlesKem_cons
  validSpkBundlesKem_nil
)
open _root_.MeasureTheory (Measure measure_le_one measure_ne_top)

/-! ## Expectation and handshake tape helpers -/

private theorem simulateQ_query_bind_run_cli {ι : Type} {spec : OracleSpec ι} {M : Type → Type}
    [Monad M] [LawfulMonad M] {σ₁ σ₂ α : Type}
    (impl : QueryImpl spec (StateT σ₁ (StateT σ₂ M)))
    (q : ι) (oa : spec.Range q → OracleComp spec α) (ds : σ₁) (st : σ₂) :
    (((simulateQ impl (liftM (OracleSpec.query q) >>= oa)).run ds).run st) =
      (((impl q).run ds).run st >>= fun z => ((simulateQ impl (oa z.1.1)).run z.1.2).run z.2) := by
  simp [simulateQ_bind, StateT.run_bind]

private theorem evalDist_bind_true_eq_probExpect_comp {α : Type}
    (mx : ProbComp α) (k : α → ProbComp Bool) :
    𝒟[mx >>= k] {true} = probExpect mx (fun a => 𝒟[k a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [probExpect, evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]

private theorem probExpect_tapeKemCoins_eq_sampleCoins32 (k : SignalPqxdh.Bytes → ProbComp Bool) :
    probExpect ($ᵗ List.Vector (BitVec 8) 160) (fun t_init => 𝒟[k (tapeKemCoins t_init)] {true}) =
    probExpect SignalPqxdh.sampleCoins32 (fun r => 𝒟[k r] {true}) := by
  let splitTape : List.Vector (BitVec 8) 160 →
      List.Vector (BitVec 8) 32 × (List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 96) := fun t =>
    (List.Vector.ofFn (fun i : Fin 32 => t.get (Fin.mk (32 + 4 * i.val) (by omega))),
     (List.Vector.ofFn (fun i : Fin 32 => t.get (Fin.mk i.val (by omega))),
      List.Vector.ofFn (fun j : Fin 96 => t.get (Fin.mk (32 + 4 * (j.val / 3) + (j.val % 3 + 1)) (by omega)))))
  let joinTape :
      List.Vector (BitVec 8) 32 × (List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 96) →
      List.Vector (BitVec 8) 160 := fun p =>
    List.Vector.ofFn fun k : Fin 160 =>
      if h : k.val < 32 then p.2.1.get ⟨k.val, h⟩
      else if (k.val - 32) % 4 = 0 then p.1.get (Fin.mk ((k.val - 32) / 4) (by omega))
      else p.2.2.get (Fin.mk (3 * ((k.val - 32) / 4) + ((k.val - 32) % 4 - 1)) (by omega))
  have hSplitBij : Function.Bijective splitTape := by
    refine Function.bijective_iff_has_inverse.mpr ⟨joinTape, ?_, ?_⟩
    · intro t
      refine List.Vector.ext fun k => ?_
      simp only [joinTape, splitTape, List.Vector.get_ofFn]
      split_ifs
      · rfl
      all_goals
        congr 1
        apply Fin.ext
        dsimp only
        omega
    · rintro ⟨kem, ek, pad⟩
      refine Prod.ext (List.Vector.ext fun _ => ?_)
        (Prod.ext (List.Vector.ext fun _ => ?_) (List.Vector.ext fun j => ?_))
      · simp [splitTape, joinTape]
      · simp [splitTape, joinTape]
      · simp only [splitTape, joinTape, List.Vector.get_ofFn]
        have h1 : ¬ (32 + 4 * (j.val / 3) + (j.val % 3 + 1) < 32) := by omega
        have h2 : (32 + 4 * (j.val / 3) + (j.val % 3 + 1) - 32) % 4 ≠ 0 := by omega
        have h3 : 3 * ((32 + 4 * (j.val / 3) + (j.val % 3 + 1) - 32) / 4) +
            ((32 + 4 * (j.val / 3) + (j.val % 3 + 1) - 32) % 4 - 1) = j.val := by omega
        simp [h1, h2, h3]
  let wordToVec : BitVec 256 → List.Vector (BitVec 8) 32 := fun w =>
    Subtype.mk (keyToBytes32 w) (by simp [keyToBytes32])
  have hBij : Function.Bijective wordToVec :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun v => bytesToKey32 v.toList, bytesToKey32_keyToBytes32,
       fun v => Subtype.ext (keyToBytes32_bytesToKey32 v.toList v.2)⟩
  rw [← evalDist_bind_true_eq_probExpect_comp, ← evalDist_bind_true_eq_probExpect_comp,
    show (SignalPqxdh.sampleCoins32 : ProbComp SignalPqxdh.Bytes) =
      (fun w => vecU8 (wordToVec w)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) from
      congrArg (· <$> _) (funext word256ToBytes_eq_toU8_keyToBytes32),
    bind_map_left]
  exact congrArg (· {true})
    (((evalDistEq_marginal_fst_bind_of_bijective hSplitBij (fun v => k (vecU8 v))).trans
      (evalDistEq_uniformSample_bind_of_bijective hBij (fun v => k (vecU8 v))).symm).evalDist_eq)

/-! ## Bad-KEM predicate and monotonicity -/

/-- Whether ML-KEM decapsulation on responder pre-key bundle entry `b` disagrees with
`P.kemEncaps bnd.pqspkB (tapeKemCoins t_init)` when `bnd.pqspkB = b.pqspkPk`. -/
@[expose] def cliClause2BadKemPair (P : SignalPqxdh.Primitives)
    (bnd : SignalPqxdh.PreKeyBundleInput) (t_init : List.Vector (BitVec 8) 160)
    (b : SignalPqxdh.SpkBundleEntry) : Bool :=
  decide (bnd.pqspkB = b.pqspkPk) &&
  match P.kemEncaps bnd.pqspkB (tapeKemCoins t_init) with
  | none => false
  | some (ss, kemCt) => decide (P.kemDecaps b.pqspkSk kemCt ≠ some ss)

/-- Bad-KEM event indicator over all initiator handshake tapes in `ds.initTapes` and all
honest responder SPK bundles in `st.spkBundles`. -/
@[expose] def cliClause2BadKemBool (S : SignalPqxdh.Setup) {ℓ : ℕ} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) : Bool :=
  ds.initTapes.any fun (_, _, bnd, t_init) =>
    st.spkBundles.any fun (_, b) => cliClause2BadKemPair P bnd t_init b

/-- Outside `cliClause2BadKemBool`, honest responder decapsulation recovers the encapsulated shared
secret. -/
theorem not_cliClause2BadKemBool_decaps_eq {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ}
    {sid : SignalPqxdh.SessionId S} {u : Fin S.N_id}
    {bnd : SignalPqxdh.PreKeyBundleInput} {t_init : List.Vector (BitVec 8) 160}
    {idx : ℕ × ℕ} {b : SignalPqxdh.SpkBundleEntry} {ss ct : SignalPqxdh.Bytes}
    (hNoBad : cliClause2BadKemBool S P st ds = false)
    (hTape : (sid, u, bnd, t_init) ∈ ds.initTapes) (hSpk : (idx, b) ∈ st.spkBundles)
    (hPk : b.pqspkPk = bnd.pqspkB) (hEnc : P.kemEncaps bnd.pqspkB (tapeKemCoins t_init) = some (ss, ct)) :
    P.kemDecaps b.pqspkSk ct = some ss := by
  by_contra hNe
  have hBad : cliClause2BadKemBool S P st ds = true := by
    refine List.any_eq_true.mpr ⟨(sid, u, bnd, t_init), hTape, List.any_eq_true.mpr ⟨(idx, b), hSpk, ?_⟩⟩
    simp [cliClause2BadKemPair, hPk, hEnc, hNe]
  rw [hNoBad] at hBad
  cases hBad

/-- Monotonicity relation on `ds.initTapes` and the Kyber keypairs in `st.spkBundles`. -/
def CliSpkAndTapesMono {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (st st' : SignalPqxdh.KeyIndState S) (ds ds' : ModelDriverState S ℓ) : Prop :=
  (∀ e ∈ ds.initTapes, e ∈ ds'.initTapes) ∧
  (∀ idx b, (idx, b) ∈ st.spkBundles →
    ∃ b', (idx, b') ∈ st'.spkBundles ∧ b'.pqspkPk = b.pqspkPk ∧ b'.pqspkSk = b.pqspkSk)

theorem CliSpkAndTapesMono.refl {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) : CliSpkAndTapesMono st st ds ds :=
  ⟨fun _ h => h, fun _ b h => ⟨b, h, rfl, rfl⟩⟩

theorem CliSpkAndTapesMono.trans {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {st₀ st₁ st₂ : SignalPqxdh.KeyIndState S} {ds₀ ds₁ ds₂ : ModelDriverState S ℓ}
    (h₀₁ : CliSpkAndTapesMono st₀ st₁ ds₀ ds₁) (h₁₂ : CliSpkAndTapesMono st₁ st₂ ds₁ ds₂) :
    CliSpkAndTapesMono st₀ st₂ ds₀ ds₂ :=
  ⟨fun e he => h₁₂.1 e (h₀₁.1 e he), fun idx b hb =>
    let ⟨b₁, hb₁, hpk₁, hsk₁⟩ := h₀₁.2 idx b hb
    let ⟨b₂, hb₂, hpk₂, hsk₂⟩ := h₁₂.2 idx b₁ hb₁
    ⟨b₂, hb₂, hpk₂.trans hpk₁, hsk₂.trans hsk₁⟩⟩

theorem cliClause2BadKemBool_mono {S : SignalPqxdh.Setup} {ℓ : ℕ} (P : SignalPqxdh.Primitives)
    {st st' : SignalPqxdh.KeyIndState S} {ds ds' : ModelDriverState S ℓ}
    (hMono : CliSpkAndTapesMono st st' ds ds') (hBad : cliClause2BadKemBool S P st ds = true) :
    cliClause2BadKemBool S P st' ds' = true := by
  unfold cliClause2BadKemBool at hBad ⊢
  simp only [List.any_eq_true] at hBad ⊢
  rcases hBad with ⟨⟨sid, u, bnd, t_init⟩, ht, ⟨idx, b⟩, hb, hpair⟩
  obtain ⟨b', hb', hpk, hsk⟩ := hMono.2 idx b hb
  refine ⟨(sid, u, bnd, t_init), hMono.1 _ ht, (idx, b'), hb', ?_⟩
  simpa [cliClause2BadKemPair, hpk, hsk] using hpair

section KemPreservation
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}

private def spkKemView (l : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)) :
    List ((ℕ × ℕ) × SignalPqxdh.Bytes × SignalPqxdh.Bytes) :=
  l.map fun (idx, e) => (idx, e.pqspkPk, e.pqspkSk)

private def PreservesKemState (st st' : SignalPqxdh.KeyIndState S) (ds ds' : ModelDriverState S ℓ) : Prop :=
  ds'.initTapes = ds.initTapes ∧
  spkKemView st'.spkBundles = spkKemView st.spkBundles ∧
  (∀ sEntry ∈ st.sessions, ∃ sEntry' ∈ st'.sessions, sEntry'.sid = sEntry.sid)

private theorem PreservesKemState.refl (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    PreservesKemState st st ds ds :=
  ⟨rfl, rfl, fun sEntry hs => ⟨sEntry, hs, rfl⟩⟩

private theorem PreservesKemState.trans
    {st₀ st₁ st₂ : SignalPqxdh.KeyIndState S} {ds₀ ds₁ ds₂ : ModelDriverState S ℓ}
    (h₀₁ : PreservesKemState st₀ st₁ ds₀ ds₁) (h₁₂ : PreservesKemState st₁ st₂ ds₁ ds₂) :
    PreservesKemState st₀ st₂ ds₀ ds₂ :=
  ⟨h₁₂.1.trans h₀₁.1, h₁₂.2.1.trans h₀₁.2.1, fun sEntry hs =>
    let ⟨s₁, hs₁, hsid₁⟩ := h₀₁.2.2 sEntry hs
    let ⟨s₂, hs₂, hsid₂⟩ := h₁₂.2.2 s₁ hs₁
    ⟨s₂, hs₂, hsid₂.trans hsid₁⟩⟩

private theorem preservesKemState_pure_bh {α : Type} {a : α}
    {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ}
    {y : (α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S}
    (hy : y ∈ support (((pure a : BHDrvM S ℓ α).run ds).run st)) :
    PreservesKemState st y.2 ds y.1.2 := by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
  exact hy ▸ PreservesKemState.refl st ds

private theorem preservesKemState_pure_st {α : Type} {a : α}
    {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ}
    {x : α × SignalPqxdh.KeyIndState S}
    (hx : x ∈ support ((pure a : StateT (SignalPqxdh.KeyIndState S) ProbComp α).run st)) :
    PreservesKemState st x.2 ds ds := by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
  exact hx ▸ PreservesKemState.refl st ds

private theorem cliDrvSM_preservesKemState (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (iq : (cliGameDrSpec ℓ (BitVec 512)).Domain) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((cliDrvSM S ℓ run W qep decT encT bhNoExtWithSpqr iq).run ds).run st),
      PreservesKemState st y.2 ds y.1.2 := by
  have hStd : ∀ i bi im gs q y,
      y ∈ support (((cliRunStdSM S ℓ run W qep decT encT ds i bi im gs q).run ds).run st) →
      PreservesKemState st y.2 ds y.1.2 := fun i bi im gs q y hy => by
    unfold cliRunStdSM at hy
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, StateT.run_get,
      StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨⟨_, _⟩, _, rfl⟩
    exact PreservesKemState.refl st ds
  intro y hy
  rcases iq with ⟨i, q⟩
  unfold cliDrvSM at hy
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  split_ifs at hy
  · exact preservesKemState_pure_bh hy
  rcases hbi : ds.bhInsts[i]? with _ | bi
  · exact preservesKemState_pure_bh (by simpa only [hbi] using hy)
  rcases him : ds.instMeta[i]? with _ | im
  · exact preservesKemState_pure_bh (by simpa only [hbi, him] using hy)
  simp only [hbi, him] at hy
  split_ifs at hy
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
      Set.mem_singleton_iff] at hy
    exact hy ▸ PreservesKemState.refl st ds
  rcases hgs : bi.gs with _ | gs
  · simp only [hgs, bhNoExtWithSpqr, StateT.run_bind, StateT.run_set, StateT.run_pure,
      pure_bind, support_pure, Set.mem_singleton_iff] at hy
    exact hy ▸ PreservesKemState.refl st ds
  simp only [hgs] at hy
  rcases q with (((_ | ⟨p, _⟩) | ⟨p, _⟩) | _)
  · exact hStd i bi im gs _ y hy
  · cases p
    all_goals
      unfold cliStepLocalSM at hy
      dsimp only at hy
      split_ifs at hy
      all_goals
        first
        | (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
           exact hy ▸ PreservesKemState.refl st ds)
        | exact hStd i bi im gs _ y hy
  · cases p
    all_goals
      unfold cliStepLocalSM at hy
      dsimp only at hy
      split_ifs at hy
      all_goals
        first
        | (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
           exact hy ▸ PreservesKemState.refl st ds)
        | (simp only [StateT.run_bind, StateT.run_pure, MonadAttach.mem_support_bind,
            support_pure, Set.mem_singleton_iff] at hy
           rcases hy with ⟨z, hz, rfl⟩
           exact hStd i bi im gs _ z hz)
        | exact hStd i bi im gs _ y hy
  · exact hStd i bi im gs _ y hy

private theorem pqxdhKeyIndImpl_preservesKem (P : SignalPqxdh.Primitives)
    (q : SignalPqxdh.KeyIndQuery S) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (hNot : (∀ u j, q ≠ .genSPK u j) ∧ (∀ u i bnd, q ≠ .initiateOPK u i bnd) ∧
      (∀ u i bnd, q ≠ .initiateNoOPK u i bnd)) :
    ∀ x ∈ support ((SignalPqxdh.pqxdhKeyIndImpl false S P q).run st),
      PreservesKemState st x.2 ds ds := by
  rcases hNot with ⟨h1, h2, h3⟩
  cases q with
  | genSPK u j => exact absurd rfl (h1 u j)
  | initiateOPK u i bnd => exact absurd rfl (h2 u i bnd)
  | initiateNoOPK u i bnd => exact absurd rfl (h3 u i bnd)
  | revealSpkSk u j =>
    intro x hx
    unfold SignalPqxdh.pqxdhKeyIndImpl at hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    cases hF : st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none =>
      rw [hF] at hx
      exact preservesKemState_pure_st hx
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨rfl, ?_, fun s hs => ⟨s, hs, rfl⟩⟩
      unfold spkKemView
      rw [List.map_map]
      refine List.map_congr_left fun ⟨_, _⟩ _ => by
        dsimp only [Function.comp]
        split_ifs
        all_goals rfl
  | testSession _ | revealSessionKey _ =>
    intro x hx
    unfold SignalPqxdh.pqxdhKeyIndImpl at hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    repeat
      first
      | exact preservesKemState_pure_st hx
      | (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
           Set.mem_singleton_iff] at hx
         subst hx
         first
         | exact ⟨rfl, rfl, fun s hs => ⟨s, hs, rfl⟩⟩
         | (refine ⟨rfl, rfl, fun s hs => ⟨_, List.mem_map_of_mem hs, ?_⟩⟩
            split_ifs
            · rfl
            · rfl))
      | (split at hx
         all_goals try dsimp only at hx)
  | _ =>
    intro x hx
    have hP : (x.2.spkBundles, x.2.sessions) = (st.spkBundles, st.sessions) := by
      revert x hx
      change PreservesAt (fun s : SignalPqxdh.KeyIndState S => (s.spkBundles, s.sessions)) st _
      unfold SignalPqxdh.pqxdhKeyIndImpl
      dsimp only
      repeat
        first
        | with_reducible apply PreservesAt.pure
        | with_reducible apply PreservesAt.get_bind
        | (with_reducible apply PreservesAt.liftM_bind
           intro _)
        | (with_reducible apply PreservesAt.recordKeyIndResp_pure
           intro _
           rfl)
        | (with_reducible apply PreservesAt.set_bind
           rfl)
        | (split
           all_goals try dsimp only)
    obtain ⟨hspk, hsess⟩ := Prod.mk.inj hP
    exact ⟨rfl, congrArg spkKemView hspk, fun s hs => ⟨s, hsess ▸ hs, rfl⟩⟩

private theorem cliDrvStart_preservesKemState (P : SignalPqxdh.Primitives) (run : CliRun)
    (W : PEParams) (mode : BHDrvMode S) (sid : SignalPqxdh.SessionId S)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((cliDrvStart S ℓ P run W mode sid).run ds).run st),
      PreservesKemState st y.2 ds y.1.2 := by
  intro y hy
  unfold cliDrvStart at hy
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  cases hG : bhDrvGuard ds sid with
  | none =>
    rw [hG] at hy
    exact preservesKemState_pure_bh hy
  | some g =>
    rcases g with ⟨hdr, bnd, u_resp, j_resp⟩
    simp only [hG, StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, StateT.run_get,
      pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hy
    rcases hy with ⟨⟨r_test, st_test⟩, hTest, hy⟩
    have hP1 := pqxdhKeyIndImpl_preservesKem P (.testSession sid) st ds
      (by simp) (r_test, st_test) hTest
    cases r_test with
    | drKeyResp _ =>
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, pure_bind,
        bind_assoc, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨⟨r_rev, st_rev⟩, hRev, hy⟩
      have hP12 := hP1.trans (pqxdhKeyIndImpl_preservesKem P (.revealSpkSk u_resp j_resp)
        st_test ds (by simp) (r_rev, st_rev) hRev)
      cases r_rev with
      | spkSkResp _ =>
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, pure_bind,
          bind_assoc, MonadAttach.mem_support_bind] at hy
        rcases hy with ⟨_, _, hy⟩
        repeat
          first
          | (simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
              pure_bind, support_pure, Set.mem_singleton_iff] at hy
             subst hy
             first
             | exact PreservesKemState.refl st ds
             | exact hP12)
          | (split at hy
             all_goals try dsimp only at hy)
      | _ => exact preservesKemState_pure_bh hy
    | _ => exact preservesKemState_pure_bh hy

private theorem bhDrvKeyInd_preservesKemState_or_gen_or_init (P : SignalPqxdh.Primitives)
    (q : SignalPqxdh.KeyIndQuery S) (st : SignalPqxdh.KeyIndState S)
    (ds : ModelDriverState S ℓ) :
    (∀ y ∈ support (((bhDrvKeyInd S ℓ P false q).run ds).run st), PreservesKemState st y.2 ds y.1.2) ∨
    (∃ u j, q = .genSPK u j) ∨ (∃ u i bnd, q = .initiateOPK u i bnd) ∨
    (∃ u i bnd, q = .initiateNoOPK u i bnd) := by
  have hLift : ∀ {m_st : StateT (SignalPqxdh.KeyIndState S) ProbComp SignalPqxdh.KeyIndResponse}
      {q' : SignalPqxdh.KeyIndQuery S},
      (∀ x ∈ support (m_st.run st), PreservesKemState st x.2 ds ds) →
      ∀ y ∈ support (((do
          let r ← StateT.lift m_st
          modify (fun ds => bhDrvMirror ds q' r)
          return r : BHDrvM S ℓ SignalPqxdh.KeyIndResponse).run ds).run st),
        PreservesKemState st y.2 ds y.1.2 := fun hm y hy => by
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind,
      bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨⟨r, st'⟩, hmem, rfl⟩
    exact hm (r, st') hmem
  cases q with
  | genSPK u j => exact Or.inr (Or.inl ⟨u, j, rfl⟩)
  | initiateOPK u i bnd => exact Or.inr (Or.inr (Or.inl ⟨u, i, bnd, rfl⟩))
  | initiateNoOPK u i bnd => exact Or.inr (Or.inr (Or.inr ⟨u, i, bnd, rfl⟩))
  | testSession _ | revealDhSecrets =>
    exact Or.inl fun _ hy => by
      unfold bhDrvKeyInd at hy
      exact preservesKemState_pure_bh hy
  | roQuery _ =>
    refine Or.inl fun y hy => ?_
    simp only [bhDrvKeyInd, StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
      StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨⟨_, _⟩, _, rfl⟩
    exact PreservesKemState.refl st ds
  | initPrin u =>
    left
    unfold bhDrvKeyInd
    simp only [Bool.not_false, ↓reduceIte]
    refine hLift fun x hx => ?_
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    split_ifs at hx
    · exact preservesKemState_pure_st hx
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩
      exact PreservesKemState.refl st ds
  | genOPK _ _ _ | registerKey _ | revealSpkSk _ _ | revealSessionKey _ =>
    exact Or.inl (hLift (pqxdhKeyIndImpl_preservesKem P _ st ds (by simp)))
  | corruptIK _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ =>
    refine Or.inl fun y hy => ?_
    unfold bhDrvKeyInd at hy
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
    split_ifs at hy
    · exact preservesKemState_pure_bh hy
    · exact hLift (pqxdhKeyIndImpl_preservesKem P _ st ds (by simp)) y hy

private theorem bhRunInitiate_support_cases (P : SignalPqxdh.Primitives)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput)
    (useRo : Bool) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((bhRunInitiate S P sid u bundle useRo :
        BHDrvM S ℓ SignalPqxdh.KeyIndResponse).run ds).run st),
      (y.2 = st ∧ y.1.2 = ds) ∨
      st.sessions.any (fun e => e.sid == sid) = false ∧
      ∃ t_init entry roCache',
        y.2 =
          { st with
            sessions := entry :: st.sessions
            roCache := roCache' } ∧
        entry.sid = sid ∧
        y.1.2 = { ds with initTapes := (sid, u, bundle, t_init) :: ds.initTapes } := by
  intro y hy
  have hPure : ∀ {a : SignalPqxdh.KeyIndResponse},
      y ∈ support (((pure a : BHDrvM S ℓ _).run ds).run st) → (y.2 = st ∧ y.1.2 = ds) := fun h => by
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
    exact h ▸ ⟨rfl, rfl⟩
  unfold bhRunInitiate at hy
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc] at hy
  split at hy
  · exact Or.inl (hPure hy)
  next hFresh =>
    have hFreshF : st.sessions.any (fun e => e.sid == sid) = false := Bool.eq_false_iff.mpr hFresh
    rcases hFindU : st.principals.find? (fun (idx, _) => idx == u.val) with _ | p
    · exact Or.inl (hPure (by simpa only [hFindU] using hy))
    simp only [hFindU] at hy
    split_ifs at hy
    all_goals try exact Or.inl (hPure hy)
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, StateT.run_pure,
        pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨_, _, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, pure_bind,
        bind_assoc, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨t_init, _, hy⟩
      rcases hEnc : P.kemEncaps bundle.pqspkB (tapeKemCoins t_init) with _ | sc
      · exact Or.inl (hPure (by simpa only [hEnc] using hy))
      simp only [hEnc, StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
        pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨⟨_, roCache'⟩, _, hy⟩
      cases hKPR : SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _
      all_goals
        rw [hKPR] at hy
        dsimp only at hy
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_modify, pure_bind, bind_assoc] at hy
        try
          rw [MonadAttach.mem_support_bind] at hy
          rcases hy with ⟨_, _, hy⟩
        cases hFHP : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB
        all_goals
          rw [hFHP] at hy
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact Or.inr ⟨hFreshF, t_init, _, roCache', rfl, rfl, rfl⟩

private def isCliOnlineKiQuery (q : (cliGameSpec S ℓ (BitVec 512)).Domain) : Bool :=
  (q matches .inl (.inl (.inr _))) && !(q matches .inl (.inl (.inr (.roQuery _))))

private theorem cliDrvImpl_step_support (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain) (st : SignalPqxdh.KeyIndState S)
    (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((cliDrvImpl S ℓ P run W qep decT encT bhNoExtWithSpqr mode q).run ds).run st),
      PreservesKemState st y.2 ds y.1.2 ∨
      (isCliOnlineKiQuery q = true ∧
        ((y.1.2.initTapes = ds.initTapes ∧ ∃ idx b, y.2.spkBundles = (idx, b) :: st.spkBundles) ∨
         (y.2.spkBundles = st.spkBundles ∧ ∃ e, y.1.2.initTapes = e :: ds.initTapes))) := by
  intro y hy
  rcases q with ((uq | kq) | cq) | iq
  · simp [cliDrvImpl, QueryImpl.liftTarget, StateT.run_monadLift, Functor.map_map] at hy
    rcases hy with ⟨_, _, rfl⟩
    exact Or.inl (PreservesKemState.refl st ds)
  · change y ∈ support (((bhDrvKeyInd S ℓ P false kq).run ds).run st) at hy
    rcases bhDrvKeyInd_preservesKemState_or_gen_or_init P kq st ds with
      hPres | ⟨u, j, rfl⟩ | ⟨u, i, bnd, rfl⟩ | ⟨u, i, bnd, rfl⟩
    · exact Or.inl (hPres y hy)
    · unfold bhDrvKeyInd at hy
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
        pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨⟨r, st'⟩, hmem, rfl⟩
      unfold SignalPqxdh.pqxdhKeyIndImpl at hmem
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact Or.inl (hmem.2 ▸ PreservesKemState.refl st ds)
      cases hFindU : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [hFindU, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact Or.inl (hmem.2 ▸ PreservesKemState.refl st ds)
      | some p =>
        simp only [hFindU, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, _, _, _, ⟨_, _⟩, _, _, _, rfl, rfl⟩
        exact Or.inr ⟨rfl, Or.inl ⟨rfl, _, _, rfl⟩⟩
    all_goals
      unfold bhDrvKeyInd at hy
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
      split_ifs at hy
      · exact Or.inl (preservesKemState_pure_bh hy)
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨z, hz, rfl⟩
      rcases bhRunInitiate_support_cases P _ u bnd false st ds z hz with
        ⟨h1, h2⟩ | ⟨_, _, _, _, h1, _, h2⟩
      · refine Or.inl ⟨?_, ?_, fun s hs => ⟨s, h1 ▸ hs, rfl⟩⟩
        · rw [h2]
          rfl
        · rw [h1]
      · refine Or.inr ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
        · rw [h1]
        · rw [h2]
          exact ⟨_, rfl⟩
  · cases cq with
    | startDR sid => exact Or.inl (cliDrvStart_preservesKemState P run W mode sid st ds y hy)
  · exact Or.inl (cliDrvSM_preservesKemState run W qep decT encT iq st ds y hy)

end KemPreservation

theorem cliDrvImpl_spkAndTapesMono (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain) (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((cliDrvImpl S ℓ P run W qep decT encT bhNoExtWithSpqr mode q).run ds).run st),
      CliSpkAndTapesMono st y.2 ds y.1.2 := by
  intro y hy
  rcases cliDrvImpl_step_support P run W qep decT encT mode q st ds y hy with
    hPres | ⟨_, ⟨hT, _, _, hS⟩ | ⟨hS, _, hT⟩⟩
  · refine ⟨fun _ he => hPres.1 ▸ he, fun idx bEntry hb => ?_⟩
    have hmem : (idx, bEntry.pqspkPk, bEntry.pqspkSk) ∈ spkKemView st.spkBundles :=
      List.mem_map_of_mem hb
    rw [← hPres.2.1] at hmem
    rcases List.mem_map.mp hmem with ⟨⟨_, b'⟩, hb', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, hpksk⟩
    exact ⟨b', hb', (Prod.mk.inj hpksk).1, (Prod.mk.inj hpksk).2⟩
  · exact ⟨fun _ he => hT ▸ he, fun _ b hb => ⟨b, hS ▸ List.mem_cons_of_mem _ hb, rfl, rfl⟩⟩
  · exact ⟨fun _ he => hT ▸ List.mem_cons_of_mem _ he, fun _ b hb => ⟨b, hS ▸ hb, rfl, rfl⟩⟩

theorem simulateQ_cliDrvImpl_spkAndTapesMono (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt α : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((simulateQ (cliDrvImpl S ℓ P run W qep decT encT bhNoExtWithSpqr mode) oa).run ds).run st),
      CliSpkAndTapesMono st y.2 ds y.1.2 := by
  induction oa using OracleComp.inductionOn generalizing st ds with
  | pure a =>
    intro y hy
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    exact hy ▸ CliSpkAndTapesMono.refl st ds
  | query_bind q oa ih =>
    intro y hy
    rw [simulateQ_query_bind_run_cli, MonadAttach.mem_support_bind] at hy
    rcases hy with ⟨z, hz, hy⟩
    exact (cliDrvImpl_spkAndTapesMono S ℓ P run W qep decT encT mode q st ds z hz).trans
      (ih z.1.1 z.2 z.1.2 y hy)

/-- Once `cliClause2BadKemBool` holds, it remains `true` across `simulateQ (cliDrvImpl ...)`. -/
theorem probExpect_simulateQ_cliBadKem_eq_one_of_bad (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt α : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ)
    (hBad : cliClause2BadKemBool S P st ds = true) :
    SignalPqxdh.Security.probExpect
      (((simulateQ (cliDrvImpl S ℓ P run W qep decT encT bhNoExtWithSpqr mode) oa).run ds).run st)
      (fun y => 𝒟[(pure (cliClause2BadKemBool S P y.2 y.1.2) : ProbComp Bool)] {true}) = 1 := by
  exact (le_antisymm
    (probExpect_mono_of_support _ _ _ fun _ _ => measure_le_one _ _)
    (probExpect_mono_of_support _ _ _ fun y hy => by
      simp [cliClause2BadKemBool_mono P
        (simulateQ_cliDrvImpl_spkAndTapesMono S ℓ P run W qep decT encT mode oa st ds y hy) hBad])).trans
    (probExpect_const _ 1)

/-- Bad-KEM experiment running `runCliDriver` from the empty `KeyIndState` and `{}`. -/
@[expose] def cliRunBadKemExp (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (run : CliRun) (W : PEParams) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let ((_, ds), st) ←
    (runCliDriver S ℓ P run W qep decT encT bhNoExtWithSpqr
      (fun _ _ _ _ _ => some b) A).run (SignalPqxdh.KeyIndState.empty S true)
  return cliClause2BadKemBool S P st ds

/-! ## ML-KEM correctness bound -/

section KemCorrectnessBound
variable {S : SignalPqxdh.Setup} {ℓ qep : ℕ} {Pt : Type}

private def ValidCliBadKemState (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) : Prop :=
  ValidSpkBundlesKem S st.spkBundles ∧
  (∀ e ∈ ds.initTapes, IsSendSessionId S e.1 ∧ ∃ sEntry ∈ st.sessions, sEntry.sid = e.1) ∧
  (ds.initTapes.map (fun e => sessSlotFlatIdx S e.1)).Nodup

private theorem PreservesKemState.validCliBadKemState
    {st st' : SignalPqxdh.KeyIndState S} {ds ds' : ModelDriverState S ℓ}
    (hP : PreservesKemState st st' ds ds') (hV : ValidCliBadKemState st ds) :
    ValidCliBadKemState st' ds' := by
  have hKeys : st'.spkBundles.map Prod.fst = st.spkBundles.map Prod.fst := by
    simpa [spkKemView, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hP.2.1
  refine ⟨⟨fun e he => ?_, ?_⟩, fun e he => ?_, hP.1 ▸ hV.2.2⟩
  · rcases List.mem_map.mp (hKeys ▸ List.mem_map_of_mem he) with ⟨e₀, he₀, heq⟩
    simpa [heq] using hV.1.1 e₀ he₀
  · have hFlat : st'.spkBundles.map (fun e => spkSlotFlatIdx S e.1) =
        st.spkBundles.map (fun e => spkSlotFlatIdx S e.1) := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map (spkSlotFlatIdx S)) hKeys
    exact hFlat ▸ hV.1.2
  · obtain ⟨hSend, sEntry, hs, hsid⟩ := hV.2.1 e (hP.1 ▸ he)
    obtain ⟨sEntry', hs', hsid'⟩ := hP.2.2 sEntry hs
    exact ⟨hSend, sEntry', hs', hsid'.trans hsid⟩

private theorem reverse_getElem?_cons {α : Type} (x : α) (xs : List α) (ord : ℕ) :
    (x :: xs).reverse[ord]? =
      if ord < xs.length then xs.reverse[ord]? else if ord = xs.length then some x else none := by
  rw [List.reverse_cons, List.getElem?_append]
  simp only [List.length_reverse]
  split_ifs with h1 h2
  · rfl
  · subst h2
    simp
  · exact List.getElem?_eq_none (by
      rw [List.length_singleton]
      omega)

private def cliClause2BadKemAt (P : SignalPqxdh.Primitives) (bOrd sOrd : ℕ)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) : Bool :=
  match st.spkBundles.reverse[bOrd]?, ds.initTapes.reverse[sOrd]? with
  | some (_, bEntry), some (_, _, bnd, t_init) => cliClause2BadKemPair P bnd t_init bEntry
  | _, _ => false

private noncomputable def cliKemCorrPotential (P : SignalPqxdh.Primitives) (bOrd sOrd : ℕ)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) : ℝ≥0∞ :=
  match st.spkBundles.reverse[bOrd]?, ds.initTapes.reverse[sOrd]? with
  | none, none =>
      𝒟[do
        let seed ← SignalPqxdh.sampleRandom64
        let r ← SignalPqxdh.sampleCoins32
        pure (SignalPqxdh.kemHonestExchangeFails P seed r)] {true}
  | some (_, bEntry), none =>
      𝒟[do
        let r ← SignalPqxdh.sampleCoins32
        pure (match P.kemEncaps bEntry.pqspkPk r with
          | none => false
          | some (ss, ct) => decide (P.kemDecaps bEntry.pqspkSk ct ≠ some ss))] {true}
  | none, some (_, _, _, t_init) =>
      𝒟[do
        let seed ← SignalPqxdh.sampleRandom64
        pure (SignalPqxdh.kemHonestExchangeFails P seed (tapeKemCoins t_init))] {true}
  | some (_, bEntry), some (_, _, bnd, t_init) =>
      𝒟[(pure (cliClause2BadKemPair P bnd t_init bEntry) : ProbComp Bool)] {true}

private theorem PreservesKemState.cliKemCorrPotential_eq (P : SignalPqxdh.Primitives) (bOrd sOrd : ℕ)
    {st st' : SignalPqxdh.KeyIndState S} {ds ds' : ModelDriverState S ℓ}
    (hP : PreservesKemState st st' ds ds') :
    cliKemCorrPotential P bOrd sOrd st' ds' = cliKemCorrPotential P bOrd sOrd st ds := by
  have hAt : (st'.spkBundles.reverse[bOrd]?).map (fun (idx, e) => (idx, e.pqspkPk, e.pqspkSk)) =
      (st.spkBundles.reverse[bOrd]?).map (fun (idx, e) => (idx, e.pqspkPk, e.pqspkSk)) := by
    simpa [spkKemView, ← List.map_reverse, List.getElem?_map] using
      congrArg (fun l => l.reverse[bOrd]?) hP.2.1
  unfold cliKemCorrPotential
  rw [hP.1]
  cases h1 : st'.spkBundles.reverse[bOrd]? with
  | none =>
    cases h2 : st.spkBundles.reverse[bOrd]?
    · rfl
    · simp [h1, h2] at hAt
  | some _ =>
    cases h2 : st.spkBundles.reverse[bOrd]? with
    | none => simp [h1, h2] at hAt
    | some _ =>
      simp only [h1, h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hAt
      rcases hAt with ⟨_, hpk, hsk⟩
      cases ds.initTapes.reverse[sOrd]?
      all_goals simp [cliClause2BadKemPair, hpk, hsk]

private theorem PreservesKemState.toValidAndPotential {α : Type}
    (P : SignalPqxdh.Primitives) (bIdx sIdx : ℕ)
    {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ} (hV : ValidCliBadKemState st ds)
    {m : ProbComp ((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S)}
    (hP : ∀ y ∈ support m, PreservesKemState st y.2 ds y.1.2) :
    (∀ y ∈ support m, ValidCliBadKemState y.2 y.1.2) ∧
    probExpect m (fun y => cliKemCorrPotential P bIdx sIdx y.2 y.1.2) ≤
      cliKemCorrPotential P bIdx sIdx st ds :=
  ⟨fun y hy => (hP y hy).validCliBadKemState hV,
   probExpect_const_le_of_support _ _ _ fun y hy =>
     le_of_eq ((hP y hy).cliKemCorrPotential_eq P bIdx sIdx)⟩

private theorem simulateQ_cliDrvImpl_valid_and_potential_le {α : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S) (bIdx sIdx : ℕ) (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) (hV : ValidCliBadKemState st ds) :
    let m := (((simulateQ (cliDrvImpl S ℓ P run W qep decT encT bhNoExtWithSpqr mode) oa).run ds).run st)
    (∀ y ∈ support m, ValidCliBadKemState y.2 y.1.2) ∧
    probExpect m (fun y => cliKemCorrPotential P bIdx sIdx y.2 y.1.2) ≤
      cliKemCorrPotential P bIdx sIdx st ds := by
  have hMirror : ∀ (m : BHDrvM S ℓ SignalPqxdh.KeyIndResponse) (q : SignalPqxdh.KeyIndQuery S) st ds,
      ((∀ y ∈ support ((m.run ds).run st), ValidCliBadKemState y.2 y.1.2) ∧
        probExpect ((m.run ds).run st) (fun y => cliKemCorrPotential P bIdx sIdx y.2 y.1.2) ≤
          cliKemCorrPotential P bIdx sIdx st ds) →
      let m' := (((do
          let r ← m
          modify (fun ds => bhDrvMirror ds q r)
          return r : BHDrvM S ℓ SignalPqxdh.KeyIndResponse).run ds).run st)
      (∀ y ∈ support m', ValidCliBadKemState y.2 y.1.2) ∧
      probExpect m' (fun y => cliKemCorrPotential P bIdx sIdx y.2 y.1.2) ≤
        cliKemCorrPotential P bIdx sIdx st ds := fun _ _ _ _ hm => by
    refine ⟨?_, ?_⟩
    · intro _ hy
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨z, hz, rfl⟩
      exact (PreservesKemState.refl z.2 z.1.2).validCliBadKemState (hm.1 z hz)
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, probExpect_bind, probExpect_pure]
      exact (probExpect_mono_of_support _ _ _ fun z _ =>
        le_of_eq ((PreservesKemState.refl z.2 z.1.2).cliKemCorrPotential_eq P bIdx sIdx)).trans hm.2
  have hStep : ∀ (q : (cliGameSpec S ℓ (BitVec 512)).Domain) st ds, ValidCliBadKemState st ds →
      (∀ y ∈ support (((cliDrvImpl S ℓ P run W qep decT encT bhNoExtWithSpqr mode q).run ds).run st),
        ValidCliBadKemState y.2 y.1.2) ∧
      probExpect (((cliDrvImpl S ℓ P run W qep decT encT bhNoExtWithSpqr mode q).run ds).run st)
        (fun y => cliKemCorrPotential P bIdx sIdx y.2 y.1.2) ≤
        cliKemCorrPotential P bIdx sIdx st ds := fun q st ds hV => by
    rcases q with ((uq | kq) | cq) | iq
    · exact PreservesKemState.toValidAndPotential P bIdx sIdx hV fun y hy =>
        (cliDrvImpl_step_support P run W qep decT encT mode (.inl (.inl (.inl uq))) st ds y
          hy).resolve_right (by simp [isCliOnlineKiQuery])
    · change (∀ y ∈ support (((bhDrvKeyInd S ℓ P false kq).run ds).run st), ValidCliBadKemState y.2 y.1.2) ∧
        probExpect (((bhDrvKeyInd S ℓ P false kq).run ds).run st)
          (fun y => cliKemCorrPotential P bIdx sIdx y.2 y.1.2) ≤ cliKemCorrPotential P bIdx sIdx st ds
      have hInit : ∀ sid u bnd, IsSendSessionId S sid →
          (∀ y ∈ support (((bhRunInitiate S P sid u bnd).run ds).run st), ValidCliBadKemState y.2 y.1.2) ∧
          probExpect (((bhRunInitiate S P sid u bnd).run ds).run st)
            (fun y => cliKemCorrPotential P bIdx sIdx y.2 y.1.2) ≤
            cliKemCorrPotential P bIdx sIdx st ds := fun sid u bnd hSend => by
        refine ⟨fun y hy => ?_, ?_⟩
        · rcases bhRunInitiate_support_cases P sid u bnd false st ds y hy with
            ⟨h1, h2⟩ | ⟨hFresh, t_init, entry, _, h1, hsid, h2⟩
          · exact h1 ▸ h2 ▸ hV
          · rw [h1, h2]
            refine ⟨hV.1, fun e he => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hV.2.2⟩⟩
            · rcases List.mem_cons.mp he with rfl | hmem
              · exact ⟨hSend, entry, List.mem_cons_self, hsid⟩
              · obtain ⟨hS, sE, hs, hsid'⟩ := hV.2.1 e hmem
                exact ⟨hS, sE, List.mem_cons_of_mem entry hs, hsid'⟩
            · rcases List.mem_map.mp hm with ⟨e, hmem, heq⟩
              obtain ⟨hSend_e, sEntry, hs, hsid_s⟩ := hV.2.1 e hmem
              rw [List.any_eq_false] at hFresh
              exact absurd (beq_iff_eq.mpr (hsid_s.trans (sessSlotFlatIdx_inj S hSend_e hSend heq)))
                (by simpa using hFresh sEntry hs)
        · unfold bhRunInitiate
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
          split
          · simp [StateT.run_pure, probExpect_pure]
          cases st.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp [StateT.run_pure, probExpect_pure]
          | some _ =>
            dsimp only
            split_ifs
            · simp [StateT.run_pure, probExpect_pure]
            · simp [StateT.run_pure, probExpect_pure]
            · simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
                StateT.run_pure, pure_bind, bind_assoc, probExpect_bind, probExpect_pure, probExpect_const, le_refl]
            · rcases hEnc bnd.pqspkB with hNone | hSome
              · simp only [hNone, StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
                  StateT.run_pure, pure_bind, bind_assoc, probExpect_bind, probExpect_pure, probExpect_const, le_refl]
              · simp only [hSome, SignalPqxdh.evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                  StateT.run_lift, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc, probExpect_bind]
                refine le_trans (probExpect_mono_of_support _ _
                  (fun t_init => cliKemCorrPotential P bIdx sIdx st
                    { ds with initTapes := (sid, u, bnd, t_init) :: ds.initTapes }) fun _ _ => ?_) ?_
                · cases SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _
                  all_goals
                    cases SignalPqxdh.findHonestPrincipal P st.principals bnd.ikB
                    all_goals
                      simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
                        StateT.run_set, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc,
                        probExpect_bind, probExpect_pure]
                      try exact probExpect_const_le_of_support _ _ _ fun _ _ => le_rfl
                      try exact le_rfl
                · unfold cliKemCorrPotential cliClause2BadKemPair
                  simp only [reverse_getElem?_cons]
                  split_ifs with hlt heq
                  · simp [probExpect_const]
                  · rw [List.getElem?_eq_none (l := ds.initTapes.reverse) (by simp [heq])]
                    cases st.spkBundles.reverse[bIdx]? with
                    | none =>
                      rw [probExpect_tapeKemCoins_eq_sampleCoins32 (fun r => do
                        let seed ← SignalPqxdh.sampleRandom64
                        pure (SignalPqxdh.kemHonestExchangeFails P seed r))]
                      simp only [evalDist_bind_true_eq_probExpect_comp]
                      exact le_of_eq (probExpect_swap _ _ _)
                    | some sb =>
                      rcases sb with ⟨_, bEntry⟩
                      dsimp only
                      let f : SignalPqxdh.Bytes → ProbComp Bool := fun r =>
                        pure (match P.kemEncaps bEntry.pqspkPk r with
                          | none => false
                          | some (ss, ct) => decide (P.kemDecaps bEntry.pqspkSk ct ≠ some ss))
                      refine le_trans (probExpect_mono_of_support _ _ _ (fun t_init _ => by
                          by_cases hpq : bnd.pqspkB = bEntry.pqspkPk
                          · simp only [hpq, decide_true, Bool.true_and]
                            exact le_rfl
                          · simp [hpq]))
                        (by rw [probExpect_tapeKemCoins_eq_sampleCoins32 f, evalDist_bind_true_eq_probExpect])
                  · rw [List.getElem?_eq_none (l := ds.initTapes.reverse) (by
                      simp only [List.length_reverse]
                      omega)]
                    simp [probExpect_const]
      rcases bhDrvKeyInd_preservesKemState_or_gen_or_init P kq st ds with
        hPres | ⟨u, j, rfl⟩ | ⟨u, i, bnd, rfl⟩ | ⟨u, i, bnd, rfl⟩
      · exact PreservesKemState.toValidAndPotential P bIdx sIdx hV hPres
      · unfold bhDrvKeyInd
        refine hMirror _ _ st ds ?_
        unfold SignalPqxdh.pqxdhKeyIndImpl
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_pure, pure_bind, bind_assoc]
        cases hFresh : st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) with
        | true => simp [StateT.run_pure, probExpect_pure, hV]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases st.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp [StateT.run_pure, probExpect_pure, hV]
          | some p =>
            rcases p with ⟨_, uEntry⟩
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind]
            refine ⟨fun y hy => ?_, ?_⟩
            · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
              rcases hy with ⟨_, _, _, _, ⟨_, _⟩, _, _, _, rfl⟩
              exact ⟨validSpkBundlesKem_cons S u j _ st.spkBundles hV.1 hFresh, hV.2.1, hV.2.2⟩
            · simp only [probExpect_bind, probExpect_pure]
              refine probExpect_const_le_of_support _ _ _ fun spkSk _ =>
                probExpect_const_le_of_support _ _ _ fun rSpk _ => ?_
              unfold cliKemCorrPotential cliClause2BadKemPair
              simp only [reverse_getElem?_cons]
              split_ifs with hlt heq
              · simp [probExpect_const]
              · rw [List.getElem?_eq_none (l := st.spkBundles.reverse) (by simp [heq])]
                cases ds.initTapes.reverse[sIdx]? with
                | none =>
                  dsimp only
                  unfold SignalPqxdh.sampleKemKeyGen SignalPqxdh.kemHonestExchangeFails
                  rw [evalDist_bind_true_eq_probExpect_comp, probExpect_bind]
                  simp only [probExpect_pure]
                  exact probExpect_mono_of_support _ _ _ fun _ _ =>
                    probExpect_const_le_of_support _ _ _ fun _ _ => le_rfl
                | some tape =>
                  rcases tape with ⟨_, _, bnd, t_init⟩
                  dsimp only
                  unfold SignalPqxdh.sampleKemKeyGen
                  rw [evalDist_bind_true_eq_probExpect, probExpect_bind]
                  simp only [probExpect_pure]
                  refine probExpect_mono_of_support _ _ _ fun seed _ =>
                    probExpect_const_le_of_support _ _ _ fun _ _ => ?_
                  by_cases hpq : bnd.pqspkB = (P.kemKeyGen seed).1
                  · simp only [SignalPqxdh.kemHonestExchangeFails, hpq, decide_true, Bool.true_and]
                    exact le_rfl
                  · simp [hpq]
              · rw [List.getElem?_eq_none (l := st.spkBundles.reverse) (by
                  simp only [List.length_reverse]
                  omega)]
                simp [probExpect_const]
      all_goals
        unfold bhDrvKeyInd
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs
        · simp [StateT.run_pure, probExpect_pure, hV]
        · exact hMirror _ _ st ds (hInit _ u bnd trivial)
    · cases cq with
      | startDR sid =>
        exact PreservesKemState.toValidAndPotential P bIdx sIdx hV
          (cliDrvStart_preservesKemState P run W mode sid st ds)
    · exact PreservesKemState.toValidAndPotential P bIdx sIdx hV
        (cliDrvSM_preservesKemState run W qep decT encT iq st ds)
  dsimp only
  induction oa using OracleComp.inductionOn generalizing st ds with
  | pure a =>
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      exact hy ▸ hV
    · simp [simulateQ_pure, StateT.run_pure, probExpect_pure]
  | query_bind q oa ih =>
    rw [simulateQ_query_bind_run_cli]
    have hS := hStep q st ds hV
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨z, hz, hy⟩
      exact (ih z.1.1 z.2 z.1.2 (hS.1 z hz)).1 y hy
    · rw [probExpect_bind]
      exact le_trans (probExpect_mono_of_support _ _ _ fun z hz => (ih z.1.1 z.2 z.1.2 (hS.1 z hz)).2) hS.2

private theorem simulateQ_cliDrvImpl_lengths_le {α : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α) (q_on : ℕ)
    (hQb : OracleComp.IsQueryBoundP oa (fun q => isCliOnlineKiQuery q = true) q_on)
    (st : SignalPqxdh.KeyIndState S) (ds : ModelDriverState S ℓ) :
    ∀ y ∈ support (((simulateQ (cliDrvImpl S ℓ P run W qep decT encT bhNoExtWithSpqr mode) oa).run ds).run st),
      y.2.spkBundles.length ≤ st.spkBundles.length + q_on ∧
      y.1.2.initTapes.length ≤ ds.initTapes.length + q_on := by
  induction oa using OracleComp.inductionOn generalizing st ds q_on with
  | pure a =>
    intro y hy
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    exact hy ▸ ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | query_bind q oa ih =>
    intro y hy
    rw [simulateQ_query_bind_run_cli, MonadAttach.mem_support_bind] at hy
    rcases hy with ⟨z, hz, hy⟩
    have hStep : z.2.spkBundles.length ≤ st.spkBundles.length + (if isCliOnlineKiQuery q then 1 else 0) ∧
        z.1.2.initTapes.length ≤ ds.initTapes.length + (if isCliOnlineKiQuery q then 1 else 0) := by
      rcases cliDrvImpl_step_support P run W qep decT encT mode q st ds z hz with
        hPres | ⟨hOn, ⟨hT, _, _, hS⟩ | ⟨hS, _, hT⟩⟩
      · have hLen : z.2.spkBundles.length = st.spkBundles.length := by
          simpa [spkKemView] using congrArg List.length hPres.2.1
        rw [hLen, hPres.1]
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      all_goals simp [hOn, hS, hT]
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hQb
    cases hOn : isCliOnlineKiQuery q with
    | true =>
      have hPos : 0 < q_on := hQb.1.resolve_left (by simp [hOn])
      simp only [hOn, ↓reduceIte] at hStep
      rcases ih z.1.1 (q_on - 1) (by simpa [hOn] using hQb.2 z.1.1) z.2 z.1.2 y hy with ⟨hB, hT⟩
      exact ⟨by omega, by omega⟩
    | false =>
      simp only [hOn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hStep
      rcases ih z.1.1 q_on (by simpa [hOn] using hQb.2 z.1.1) z.2 z.1.2 y hy with ⟨hB, hT⟩
      exact ⟨by omega, by omega⟩

private theorem cliBadKemProb_le_bound_of_caps (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ) (hKem : SignalPqxdh.KemDeltaCorrectReal P δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) (nSpk nSend : ℕ)
    (hCaps : ∀ (bBit : Bool) (y : (Bool × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S),
      y ∈ support (((simulateQ (cliDrvImpl S ℓ P run W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
        some bBit)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true)) →
      y.2.spkBundles.length ≤ S.N_spk_tot → y.1.2.initTapes.length ≤ S.N_send_tot →
      y.2.spkBundles.length ≤ nSpk ∧ y.1.2.initTapes.length ≤ nSend) :
    (𝒟[cliRunBadKemExp S P run W ℓ qep decT encT A] {true}).toReal ≤ (nSpk : ℝ) * (nSend : ℝ) * δ_kem := by
  have hEmpty : ValidCliBadKemState (S := S) (ℓ := ℓ) (SignalPqxdh.KeyIndState.empty S true) {} :=
    ⟨validSpkBundlesKem_nil S, fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩
  have hLen : ∀ {α : Type} (f : α → ℕ) (N : ℕ) (xs : List α),
      (∀ x ∈ xs, f x < N) → (xs.map f).Nodup → xs.length ≤ N := fun f N xs hLt hNodup => by
    rw [← List.length_map f, ← List.toFinset_card_of_nodup hNodup, ← Finset.card_range N]
    refine Finset.card_le_card fun y hy => ?_
    rcases List.mem_map.mp (List.mem_toFinset.mp hy) with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (hLt x hx)
  let runSim : ProbComp (Bool × (Bool × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S) := do
    let bBit ← $ᵗ Bool
    let y ← (runCliDriver S ℓ P run W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
      some bBit) A).run (SignalPqxdh.KeyIndState.empty S true)
    return (bBit, y)
  rw [show cliRunBadKemExp S P run W ℓ qep decT encT A =
      (runSim >>= fun (_, y) => pure (cliClause2BadKemBool S P y.2 y.1.2)) by
    simp only [cliRunBadKemExp, runSim, bind_assoc, pure_bind]]
  have hCaps_runSim : ∀ x ∈ support runSim, x.2.2.spkBundles.length ≤ nSpk ∧ x.2.1.2.initTapes.length ≤ nSend :=
    fun x hx => by
      simp only [runSim, runCliDriver, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨bBit, _, y, hy, rfl⟩
      have hV := (simulateQ_cliDrvImpl_valid_and_potential_le (qep := qep) P enc hEnc run W decT encT
        (fun _ _ _ _ _ => some bBit) 0 0 A.run (SignalPqxdh.KeyIndState.empty S true) {} hEmpty).1 y hy
      exact hCaps bBit y hy
        (hLen (fun e => spkSlotFlatIdx S e.1) S.N_spk_tot y.2.spkBundles
          (fun e he => spkSlotFlatIdx_lt S (hV.1.1 e he).1 (hV.1.1 e he).2) hV.1.2)
        (hLen (fun e => sessSlotFlatIdx S e.1) S.N_send_tot y.1.2.initTapes
          (fun e he => sessSlotFlatIdx_lt S e.1 (hV.2.1 e he).1) hV.2.2)
  have hPair_le : ∀ bOrd sOrd : ℕ, (𝒟[runSim >>= fun (_, y) =>
      pure (cliClause2BadKemAt P bOrd sOrd y.2 y.1.2)] {true}).toReal ≤ δ_kem := fun bOrd sOrd => by
    refine le_trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr ?_) hKem
    rw [evalDist_bind_true_eq_probExpect]
    simp only [runSim, runCliDriver, probExpect_bind, probExpect_pure]
    refine probExpect_const_le_of_support _ _ _ fun bBit _ => le_trans
      (probExpect_mono_of_support _ _ _ fun y _ => by
        unfold cliClause2BadKemAt cliKemCorrPotential
        cases y.2.spkBundles.reverse[bOrd]?
        · simp
        · cases y.1.2.initTapes.reverse[sOrd]?
          all_goals simp)
      (simulateQ_cliDrvImpl_valid_and_potential_le (qep := qep) P enc hEnc run W decT encT
        (fun _ _ _ _ _ => some bBit) bOrd sOrd A.run (SignalPqxdh.KeyIndState.empty S true) {} hEmpty).2
  calc (𝒟[runSim >>= fun (_, y) => pure (cliClause2BadKemBool S P y.2 y.1.2)] {true}).toReal
      ≤ (𝒟[runSim >>= fun (_, y) => pure ((List.range nSpk).any (fun bOrd => (List.range nSend).any (fun sOrd =>
        cliClause2BadKemAt P bOrd sOrd y.2 y.1.2)))] {true}).toReal :=
        toReal_bind_bool_mono_of_support runSim _ _ fun x hx hBad => by
          unfold cliClause2BadKemBool at hBad
          simp only [List.any_eq_true, List.mem_range] at hBad ⊢
          rcases hBad with ⟨⟨sid, u, bnd, t_init⟩, ht, ⟨idx, bEntry⟩, hb, hpair⟩
          rcases List.mem_iff_getElem.mp (List.mem_reverse.mpr hb) with ⟨bOrd, hbOrd, hbGet⟩
          rcases List.mem_iff_getElem.mp (List.mem_reverse.mpr ht) with ⟨sOrd, hsOrd, htGet⟩
          refine ⟨bOrd, Nat.lt_of_lt_of_le (List.length_reverse ▸ hbOrd) (hCaps_runSim x hx).1,
            sOrd, Nat.lt_of_lt_of_le (List.length_reverse ▸ hsOrd) (hCaps_runSim x hx).2, ?_⟩
          simp only [cliClause2BadKemAt, List.getElem?_eq_getElem hbOrd, hbGet, List.getElem?_eq_getElem hsOrd, htGet,
            hpair]
    _ ≤ ∑ bOrd ∈ Finset.range nSpk, ∑ sOrd ∈ Finset.range nSend, (𝒟[runSim >>= fun (_, y) =>
      pure (cliClause2BadKemAt P bOrd sOrd y.2 y.1.2)] {true}).toReal :=
        (toReal_any_range_le_sum runSim nSpk _).trans
          (Finset.sum_le_sum fun _ _ => toReal_any_range_le_sum runSim nSend _)
    _ ≤ ∑ _bOrd ∈ Finset.range nSpk, ∑ _sOrd ∈ Finset.range nSend, δ_kem :=
        Finset.sum_le_sum fun bOrd _ => Finset.sum_le_sum fun sOrd _ => hPair_le bOrd sOrd
    _ = (nSpk : ℝ) * (nSend : ℝ) * δ_kem := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end KemCorrectnessBound

/-- Bounds the bad-KEM probability of `cliRunBadKemExp` by `N_spk_tot * N_send_tot * δ_kem`. -/
theorem cliBadKemProb_le_bound (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ) (hKem : SignalPqxdh.KemDeltaCorrectReal P δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    (𝒟[cliRunBadKemExp S P run W ℓ qep decT encT A] {true}).toReal ≤ (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ_kem :=
  cliBadKemProb_le_bound_of_caps (qep := qep) P enc hEnc run W decT encT δ_kem hKem A S.N_spk_tot S.N_send_tot
    fun _ _ _ h1 h2 => ⟨h1, h2⟩

/-- Activity-bounded bad-KEM probability of `cliRunBadKemExp`:
`≤ activeSpkCount S q_on * activeSendCount S q_on * δ_kem`. -/
theorem cliBadKemProb_le_bound_active (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ) (hKem : SignalPqxdh.KemDeltaCorrectReal P δ_kem)
    (q_on : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hQb : OracleComp.IsQueryBoundP A.run
      (fun q => q matches .inl (.inl (.inr _)) && !(q matches .inl (.inl (.inr (.roQuery _))))) q_on) :
    (𝒟[cliRunBadKemExp S P run W ℓ qep decT encT A] {true}).toReal ≤
      (SignalPqxdh.activeSpkCount S q_on : ℝ) * (SignalPqxdh.activeSendCount S q_on : ℝ) * δ_kem :=
  cliBadKemProb_le_bound_of_caps (qep := qep) P enc hEnc run W decT encT δ_kem hKem A
    (SignalPqxdh.activeSpkCount S q_on) (SignalPqxdh.activeSendCount S q_on) fun bBit y hy hS1 hS2 => by
      have hOn := simulateQ_cliDrvImpl_lengths_le (qep := qep) P run W decT encT (fun _ _ _ _ _ =>
        some bBit) A.run q_on hQb (SignalPqxdh.KeyIndState.empty S true) {} y hy
      simp only [SignalPqxdh.KeyIndState.empty, List.length_nil, Nat.zero_add] at hOn
      exact ⟨Nat.le_min.mpr ⟨hOn.1, hS1⟩, Nat.le_min.mpr ⟨hOn.2, hS2⟩⟩

private theorem modelPrims_kemEncaps_cases (X : UnreachedPqxdhPrimitives) (W : PEParams) (pk : SignalPqxdh.Bytes) :
    (∀ r, (modelPrims X W).kemEncaps pk r = none) ∨
    (∀ r, (modelPrims X W).kemEncaps pk r =
      some (let (ct, ss) := W.Q.encaps (u8Vec SignalPqxdh.kyberPkLen pk) (u8Vec 32 r); (vecU8 ss, vecU8 ct))) := by
  dsimp only [modelPrims, blockLevelPrims]
  by_cases hpk : (pk.length == SignalPqxdh.kyberPkLen) = true
  · exact Or.inr fun r => by simp [hpk]
  · exact Or.inl fun r => by simp [hpk]

theorem two_mul_cliBadKemProb_le_kemCorrTermActive (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect P δ_kem)
    (q_on : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hQb : OracleComp.IsQueryBoundP A.run
      (fun q => q matches .inl (.inl (.inr _)) && !(q matches .inl (.inl (.inr (.roQuery _))))) q_on) :
    2 * 𝒟[cliRunBadKemExp S P run W ℓ qep decT encT A] {true} ≤
      2 * SignalPqxdh.Security.kemDecapsFailureTermActive S q_on δ_kem := by
  set δ' : ℝ≥0∞ := min δ_kem 1
  have hReal : 𝒟[cliRunBadKemExp S P run W ℓ qep decT encT A] {true} ≤
      ENNReal.ofReal (SignalPqxdh.Security.kemDecapsFailureTermActiveReal S q_on δ'.toReal) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := cliBadKemProb_le_bound_active S ℓ qep P enc hEnc run W decT encT δ'.toReal hKem.min_one_real q_on A hQb
    unfold kemDecapsFailureTermActiveReal
    linarith
  rw [SignalPqxdh.Security.ofReal_kemDecapsFailureTermActiveReal S q_on (ne_top_of_le_ne_top ENNReal.one_ne_top
    (min_le_right _ _))] at hReal
  exact mul_le_mul_of_nonneg_left
    (hReal.trans (SignalPqxdh.Security.kemDecapsFailureTermActive_mono (min_le_left δ_kem 1))) zero_le

/-- Activity-bounded `2 * 𝒟[cliRunBadKemExp ...] {true}` at `modelPrims X W`. -/
theorem two_mul_cliBadKemProb_modelPrims_le_kemCorrTermActive
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (X : UnreachedPqxdhPrimitives) (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (q_on : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hQb : OracleComp.IsQueryBoundP A.run
      (fun q => q matches .inl (.inl (.inr _)) && !(q matches .inl (.inl (.inr (.roQuery _))))) q_on) :
    2 * 𝒟[cliRunBadKemExp S (modelPrims X W) run W ℓ qep decT encT A] {true} ≤
      2 * SignalPqxdh.Security.kemDecapsFailureTermActive S q_on δ_kem :=
  two_mul_cliBadKemProb_le_kemCorrTermActive S ℓ qep (modelPrims X W) _ (modelPrims_kemEncaps_cases X W)
    run W decT encT δ_kem hKem q_on A hQb

theorem two_mul_cliBadKemProb_le_kemCorrTerm (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (enc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes)
    (hEnc : ∀ pk, (∀ r, P.kemEncaps pk r = none) ∨ (∀ r, P.kemEncaps pk r = some (enc pk r)))
    (run : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect P δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    2 * 𝒟[cliRunBadKemExp S P run W ℓ qep decT encT A] {true} ≤
      SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem := by
  set δ' : ℝ≥0∞ := min δ_kem 1
  have hReal : 2 * 𝒟[cliRunBadKemExp S P run W ℓ qep decT encT A] {true} ≤
      ENNReal.ofReal (SignalPqxdh.Security.kemDecapsFailureTermReal S δ'.toReal) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    have := cliBadKemProb_le_bound S ℓ qep P enc hEnc run W decT encT δ'.toReal hKem.min_one_real A
    unfold kemDecapsFailureTermReal
    linarith
  rw [SignalPqxdh.Security.ofReal_kemDecapsFailureTermReal S (ne_top_of_le_ne_top ENNReal.one_ne_top
    (min_le_right _ _))] at hReal
  exact hReal.trans (SignalPqxdh.Security.kemDecapsFailureTerm_mono (min_le_left δ_kem 1))

/-- Bounds `2 * 𝒟[cliRunBadKemExp ...] {true}` at `modelPrims X W` by `kemDecapsFailureTerm S δ_kem`. -/
theorem two_mul_cliBadKemProb_modelPrims_le_kemCorrTerm
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ) {Pt : Type}
    (X : UnreachedPqxdhPrimitives) (run : CliRun) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (δ_kem : ℝ≥0∞) (hKem : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    2 * 𝒟[cliRunBadKemExp S (modelPrims X W) run W ℓ qep decT encT A] {true} ≤
      SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem :=
  two_mul_cliBadKemProb_le_kemCorrTerm S ℓ qep (modelPrims X W) _ (modelPrims_kemEncaps_cases X W)
    run W decT encT δ_kem hKem A

/-! ## Shared tag-3 pre-key wire, protobuf length, and Bob directory helpers -/

private theorem encodeVarintAux_len_le : ∀ (k : ℕ) (v : BitVec 64), (encodeVarintAux k v).length ≤ k
  | 0, _ => by simp [encodeVarintAux]
  | k + 1, v => by
    unfold encodeVarintAux
    split_ifs
    · simp
    · exact Nat.add_le_add_right (encodeVarintAux_len_le k (v >>> 7)) 1

/-- Length upper bound for protobuf length-delimited field encoding `encodeBytesField`. -/
theorem encodeBytesField_len_le (tag : ℕ) (bs : List (BitVec 8)) :
    (encodeBytesField tag (some bs)).length ≤ 20 + bs.length := by
  have := encodeVarintAux_len_le 10 (BitVec.ofNat 64 (tag * 8 + WireType.lengthDelimited.toNat))
  have := encodeVarintAux_len_le 10 (BitVec.ofNat 64 bs.length)
  simp only [encodeBytesField, encodeKey, encodeVarint, List.length_append]
  omega

/-- Length upper bound for protobuf `uint32` field encoding `encodeUint32Field`. -/
theorem encodeUint32Field_len_le (tag : ℕ) (v : Option (BitVec 32)) :
    (encodeUint32Field tag v).length ≤ 20 := by
  cases v with
  | none => simp [encodeUint32Field]
  | some v =>
    have := encodeVarintAux_len_le 10 (BitVec.ofNat 64 (tag * 8 + WireType.varint.toNat))
    have := encodeVarintAux_len_le 10 (v.zeroExtend 64)
    simp only [encodeUint32Field, encodeKey, encodeVarint, List.length_append]
    omega

/-- Decoding a canonical tag-3 `PreKeyMessageFields` wire encoding recovers the message fields. -/
theorem cliBhDecodePreKeyMsgE_wirePrekey (m : PreKeyMessageFields) :
    bhDecodePreKeyMsgE (wirePrekey :: m.bytes) = some m := by
  have hKey : ∀ t w, 8 * t + w < 128 → Prost.key t w = [BitVec.ofNat 8 (8 * t + w)] := fun t w h => by
    unfold Prost.key
    rw [Prost.varint]
    simp [h]
  have hU32 : ∀ t (v : BitVec 32), 8 * t < 128 →
      Prost.uint32Field t (some v) = [BitVec.ofNat 8 (8 * t)] ++ Prost.varint v.toNat := fun t v h => by
    unfold Prost.uint32Field
    simp only [hKey t 0 (by omega), Nat.add_zero]
  have hDjb : ∀ t (k : List.Vector (BitVec 8) 32), 8 * t + 2 < 128 →
      Prost.bytesField t (some (djbKey k)) = [BitVec.ofNat 8 (8 * t + 2), 0x21#8, 0x05#8] ++ k.toList :=
      fun t ⟨kl, hkl⟩ h => by
    have hv33 : Prost.varint 33 = [0x21#8] := by
      rw [Prost.varint]
      simp
    unfold Prost.bytesField djbKey
    simp only [List.Vector.toList_mk, List.length_cons, hkl, show 32 + 1 = 33 from rfl, hKey t 2 h, hv33,
      List.cons_append, List.nil_append]
  have hraw : bhDecodePreKeyMsgERaw (wirePrekey :: m.bytes) = some m := by
    rcases m with ⟨regId, opkId, spkId, kpkId, ⟨kyberCtL, hct⟩, ⟨baseKeyL, hbk⟩, ⟨idPubL, hid⟩, inner⟩
    have hv1569 : Prost.varint 1569 = [0xa1#8, 0x0c#8] := by
      rw [Prost.varint]
      simp only [show ¬ (1569 < 128) by omega, ↓reduceDIte]
      rw [Prost.varint]
      simp [show 1569 / 128 < 128 by omega]
    have hf8 : Prost.bytesField 8 (some (kyberKey ⟨kyberCtL, hct⟩)) =
        [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kyberCtL := by
      unfold Prost.bytesField kyberKey
      simp only [List.Vector.toList_mk, List.length_cons, hct, show 1568 + 1 = 1569 from rfl,
        hKey 8 2 (by omega), hv1569, List.cons_append, List.nil_append]
    let tail2 := 0x12#8 :: 0x21#8 :: 0x05#8 :: (baseKeyL ++
      0x1a#8 :: 0x21#8 :: 0x05#8 :: (idPubL ++
      0x22#8 :: (Prost.varint inner.length ++ (inner ++
      0x28#8 :: (Prost.varint regId.toNat ++
      0x30#8 :: (Prost.varint spkId.toNat ++
      0x38#8 :: (Prost.varint kpkId.toNat ++
      0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: kyberCtL)))))))
    have hbytes : (PreKeyMessageFields.mk regId opkId spkId kpkId ⟨kyberCtL, hct⟩ ⟨baseKeyL, hbk⟩
        ⟨idPubL, hid⟩ inner).bytes = versionByte currentVersion :: (Prost.uint32Field 1 opkId ++ tail2) := by
      unfold PreKeyMessageFields.bytes ProtoPreKeySignalMessage.encode
      rw [hDjb 2 ⟨baseKeyL, hbk⟩ (by omega), hDjb 3 ⟨idPubL, hid⟩ (by omega),
        show Prost.bytesField 4 (some inner) = [0x22#8] ++ Prost.varint inner.length ++ inner by
          unfold Prost.bytesField
          rw [hKey 4 2 (by omega)],
        hU32 5 regId (by omega), hU32 6 spkId (by omega), hU32 7 kpkId (by omega), hf8]
      simp [tail2, List.append_assoc]
    have hopk : bhParseOptPreKeyId (Prost.uint32Field 1 opkId ++ tail2) =
        some (opkId.map (fun v => UInt32.ofNat v.toNat), tail2) := by
      cases opkId with
      | none => simp [Prost.uint32Field, tail2, bhParseOptPreKeyId]
      | some v =>
        rw [hU32 1 v (by omega)]
        simp [bhParseOptPreKeyId, bhReadProstVarint_varint_append]
    rw [hbytes]
    unfold bhDecodePreKeyMsgERaw
    simp only [hopk, Option.bind]
    cases opkId
    all_goals
      simp [tail2, bhParseDjbKeyField, bhParseInnerMsgFieldWithRest, bhReadProstVarint_varint_append,
        bhParseUint32Field, bhParseKyberCtField, Option.bind, show kyberCtL.take 1568 = kyberCtL by simp [hct],
        hbk, hid, hct]
  simp [bhDecodePreKeyMsgE, hraw]

/-- Any byte string accepted by `bhDecodePreKeyMsgE` equals `wirePrekey :: m.bytes`. -/
theorem bhDecodePreKeyMsgE_eq_some_imp {c : Bytes} {m : PreKeyMessageFields}
    (h : bhDecodePreKeyMsgE c = some m) : c = wirePrekey :: m.bytes ∧ c.head? = some wirePrekey := by
  unfold bhDecodePreKeyMsgE at h
  cases hraw : bhDecodePreKeyMsgERaw c with
  | none => simp [hraw] at h
  | some m' =>
    simp only [hraw, beq_iff_eq] at h
    split_ifs at h with hc
    cases h
    refine ⟨hc, ?_⟩
    simp [hc]

private theorem byteArray_loop_len (bs : ByteArray) (i : ℕ) (acc : List UInt8) (hi : i ≤ bs.size) :
    (ByteArray.toList.loop bs i acc).length = acc.length + (bs.size - i) := by
  unfold ByteArray.toList.loop
  split
  · rw [byteArray_loop_len bs (i + 1) _ (by omega)]
    simp
    omega
  · simp
    omega
termination_by bs.size - i
decreasing_by
  have : i < bs.size := ‹_›
  omega

/-- Bob's pre-accept retained directory `cliPqxdhDirBobBeforeAccept bi sigs` lies in the CLI spec
domain. -/
theorem wfPq_cliPqDirB0 {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (W : PEParams) (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) :
    PqxdhPartyInSpecDomain W (cliPqxdhDirBobBeforeAccept bi sigs) := by
  have hB3 : ∀ tag v, (encodeProto3BytesField tag v).length ≤ 20 + v.length := fun tag v => by
    unfold encodeProto3BytesField
    split_ifs
    · simp
    · exact encodeBytesField_len_le tag v
  have hU3 : ∀ tag v, (encodeProto3Uint32Field tag v).length ≤ 20 := fun tag v => by
    unfold encodeProto3Uint32Field
    split_ifs
    · simp
    · exact encodeUint32Field_len_le tag (some v)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h
    simp [cliPqxdhDirBobBeforeAccept] at h
  · intro f hf
    have hlt_cap : fileCapBytes < 2 ^ 31 := by decide
    suffices h : f.2.length ≤ fileCapBytes from ⟨Nat.lt_of_le_of_lt h hlt_cap, fun _ => h⟩
    unfold cliPqxdhDirBobBeforeAccept encodeDir at hf
    simp only [List.map_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at hf
    rcases hf with ((((rfl | rfl | rfl) | rfl) | ⟨⟨i, k⟩, hm, rfl⟩) | ⟨⟨i, ok⟩, hm, rfl⟩) | hf_lr
    · have htb : ∀ s : String, (textBytes s).length = s.utf8ByteSize := fun s => by
        unfold textBytes utf8 ByteArray.toList
        rw [List.length_map, byteArray_loop_len _ 0 [] (Nat.zero_le _), String.toUTF8_eq_toByteArray]
        simp [String.size_toByteArray]
      have hname : (partyAddressName .B).utf8ByteSize ≤ 64 := by decide
      have hdot : ".".utf8ByteSize = 1 := by decide
      have ht1 : toString (1 : ℕ) = String.singleton (Nat.digitChar 1) :=
        Nat.repr_of_lt (by omega)
      have hch := Char.utf8Size_le_four (Nat.digitChar 1)
      rw [htb]
      simp only [Address.text, partyAddress, ht1, String.utf8ByteSize_append,
        String.utf8ByteSize_singleton, fileCapBytes]
      omega
    · have := hB3 1 (djbKey (keyPairOf W.C bi.meB.idPriv).publicKey.bytes)
      have := hB3 2 bi.meB.idPriv.toList
      simp only [IdentityKeyPairStructure.encode, List.length_append, djbKey, List.length_cons,
        List.Vector.toList_length, fileCapBytes] at *
      omega
    · simp [le32, fileCapBytes]
    · simp [IdentityKey.serialize, PublicKey.serialize, fileCapBytes]
    · rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
      have := hU3 1 bi.keysB.spkId
      have := hB3 2 (djbKey (keyPairOf W.C bi.keysB.spkPriv).publicKey.bytes)
      have := hB3 3 bi.keysB.spkPriv.toList
      have := hB3 4 sigs.1.toList
      simp only [signedRecordBytes, SignedPreKeyRecordStructure.encode, encodeProto3Fixed64Field,
        show (0#64 : BitVec 64) = 0 from rfl, ↓reduceIte, List.length_append, List.length_nil,
        djbKey, List.length_cons, List.Vector.toList_length, fileCapBytes] at *
      omega
    · cases h_opk : bi.keysB.opk with
      | none => simp [h_opk] at hm
      | some p =>
        rcases p with ⟨oid, osk⟩
        simp only [h_opk, List.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        have := hU3 1 i
        have := hB3 2 (djbKey (keyPairOf W.C osk).publicKey.bytes)
        have := hB3 3 osk.toList
        simp only [oneTimeRecordBytes, PreKeyRecordStructure.encode, List.length_append, djbKey,
          List.length_cons, List.Vector.toList_length, fileCapBytes] at *
        omega
    · rcases by simpa using hf_lr with rfl | rfl
      · have := hU3 1 bi.keysB.kpkId
        have := hB3 2 (kyberKey bi.keysB.kpkPub)
        have := hB3 3 (0x08#8 :: bi.keysB.kpkSec.toList)
        have := hB3 4 sigs.2.toList
        simp only [kyberRecordBytes, SignedPreKeyRecordStructure.encode, encodeProto3Fixed64Field,
          show (0#64 : BitVec 64) = 0 from rfl, ↓reduceIte, List.length_append, List.length_nil,
          kyberKey, List.length_cons, List.Vector.toList_length, fileCapBytes] at *
        omega
      · simp [baseKeysBytes, fileCapBytes]
  · simp [cliPqxdhDirBobBeforeAccept]
  · unfold cliPqxdhDirBobBeforeAccept
    dsimp only
    cases bi.keysB.opk
    all_goals simp
  · simp [cliPqxdhDirBobBeforeAccept]
  · simp [cliPqxdhDirBobBeforeAccept]

/-- Structural properties of Bob's post-accept base directory `cliPqxdhDirBobAfterAccept bi sigs`,
shared between `CliPqRetainedDirEq` and `CliPqAdapterSmBobSim`. -/
theorem cliPqDirB1_props {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) :
    (cliPqxdhDirBobAfterAccept bi sigs).party = .B ∧
    (cliPqxdhDirBobAfterAccept bi sigs).me = bi.meB ∧
    (cliPqxdhDirBobAfterAccept bi sigs).peerId = some (bhIdKeyOf bi.hdr.ikAPk) ∧
    (cliPqxdhDirBobAfterAccept bi sigs).session = none ∧
    (cliPqxdhDirBobAfterAccept bi sigs).trusts (bhIdKeyOf bi.hdr.ikAPk) = true ∧
    ((cliPqxdhDirBobAfterAccept bi sigs).kyberLastResort.map fun e => e.2.2.length).sum ≤ 1 ∧
    cliPqPartyPathsOf (cliPqxdhDirBobAfterAccept bi sigs) =
      cliPqPartyPathsOf (cliPqxdhDirBobBeforeAccept bi sigs) := by
  unfold cliPqxdhDirBobAfterAccept
  set m0 := bhExpectedPreKeyMsg bi.meA.regId bi.hdr []
  set d0 := cliPqxdhDirBobBeforeAccept bi sigs
  have hMapFst : ∀ {α β : Type} (l : List (α × β)) (f : α × β → α × β),
      (∀ p, (f p).1 = p.1) → (l.map f).map (·.1) = l.map (·.1) := fun _ _ hf =>
    (List.map_map).trans (List.map_congr_left fun p _ => hf p)
  have hrm : ∀ st : PqParty, (removeOpk st m0).party = st.party ∧ (removeOpk st m0).me = st.me ∧
      (removeOpk st m0).peerId = st.peerId ∧ (removeOpk st m0).session = st.session ∧
      (removeOpk st m0).kyberLastResort = st.kyberLastResort ∧
      cliPqPartyPathsOf (removeOpk st m0) = cliPqPartyPathsOf st := fun st => by
    unfold removeOpk
    cases m0.opkId with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some _ =>
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      unfold cliPqPartyPathsOf
      dsimp only
      rw [hMapFst _ _ fun ⟨_, _⟩ => by
        split_ifs
        all_goals rfl]
  obtain ⟨hp, hme, hpeer, hsess, hlr, hpaths⟩ := hrm ((markKyberUsed d0 m0).getD d0)
  have hd0 : ((markKyberUsed d0 m0).getD d0).party = .B ∧ ((markKyberUsed d0 m0).getD d0).me = bi.meB ∧
      ((markKyberUsed d0 m0).getD d0).peerId = some (bhIdKeyOf bi.hdr.ikAPk) ∧
      ((markKyberUsed d0 m0).getD d0).session = none ∧
      (((markKyberUsed d0 m0).getD d0).kyberLastResort.map fun e => e.2.2.length).sum ≤ 1 ∧
      cliPqPartyPathsOf ((markKyberUsed d0 m0).getD d0) = cliPqPartyPathsOf d0 := by
    unfold markKyberUsed
    rw [show List.lookup m0.kpkId d0.kyberOneTime = none by simp [d0, cliPqxdhDirBobBeforeAccept]]
    by_cases hk : (m0.kpkId == bi.keysB.kpkId) = true
    · simp only [d0, cliPqxdhDirBobBeforeAccept, List.lookup, hk, List.length_nil, Nat.mul_zero,
        fileCapBytes, Nat.not_lt_zero, List.not_mem_nil, or_self, ↓reduceIte, Option.getD_some]
      refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩
      · simp [beq_iff_eq.mp hk]
      · unfold cliPqPartyPathsOf
        dsimp only
        rw [hMapFst _ _ fun ⟨_, _, _⟩ => by
          split_ifs
          all_goals rfl]
    · simp [d0, cliPqxdhDirBobBeforeAccept, List.lookup, Bool.eq_false_iff.mpr hk]
  refine ⟨hp.trans hd0.1, hme.trans hd0.2.1, hpeer.trans hd0.2.2.1, hsess.trans hd0.2.2.2.1, ?_,
    hlr ▸ hd0.2.2.2.2.1, hpaths.trans hd0.2.2.2.2.2⟩
  simp [PqParty.trusts, hpeer.trans hd0.2.2.1]

end CryptoVerification.E2E
