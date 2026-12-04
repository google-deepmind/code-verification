/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
public import Computational.Proofs.Hndl.Pqxdh.PrimSimBase
import Computational.Proofs.GameHop.Rnd

/-!
# Hop 2: KEM IND-CCA2 + δ-Correctness Hybrid (`H_0` → `H_M`)

Reduces the distinguishing distance between KEM hybrid `H_0` (real encapsulated shared secrets on all
honest PQSPK bundles) and `H_M` (`M = S.N_spk_tot * S.N_send_tot`, independent uniform 32-byte
shared secrets on all honest PQSPK bundles) to `M * (KemIndCca P (hndlKemCcaRed S b A) + δ)`.

The reduction `hndlKemCcaRed S b A` is straight-line and non-rewinding: it generates all X25519
identity, signed pre-key, one-time pre-key, and initiator ephemeral scalars itself so
`.revealDhSecrets` is answered faithfully, embeds the single KEM IND-CCA2 challenge
`(pkStar, ctStar, ssStar)` at a uniformly chosen pair index `k = (bStar, sStar) : Fin M`, and
routes dishonest responder decapsulations under `bStar` (for `ct ≠ ctStar`) through the IND-CCA2
decapsulation oracle.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.Hop2KemCca

open scoped ENNReal
open OracleComp OracleSpec
open MeasureTheory (Measure lintegral_congr lintegral_mono lintegral_add_right measure_ne_top)
open OracleComp.ProgramLogic (wp_add wp_mono_of_support)
open SignalPqxdh (Bytes DRKey Setup Primitives WellFormedKemδ KemDeltaCorrect
  kemHonestExchangeFails PreKeyBundleInput HandshakeHdr AcceptKeysInput
  SessionId PrincipalEntry SpkBundleEntry OpkEntry KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndState KeyIndQuery KeyIndResponse keyIndSpec KeyIndAdversary QueryBudget BoundedAdv
  isGameQuery sampleScalar32 sampleRandom64 sampleCoins32 sampleBytes32 sampleDRKey96
  sampleKemKeyGen encodeEC encodeKEM kyberPkLen kyberCtLen buildSecrets
  findHonestPrincipal resolveSigPk isHonestUncorruptedPeer koskSenderOk koskBundleOk
  checkBundleProvenance checkAndMarkKyberBaseKeySeen keyIndPartner keyIndPartnerRandKey?
  recordKeyIndResp isKeyIndSessionTestable registerAdvKey pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal
  PrimQuery PrimBaseSpec primBaseImpl isPrimQuery)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.Hndl.Pqxdh.Defs (allTestedCleanHndl KemCcaQuery kemCcaSpec
  KemIndCcaAdv kemIndCcaExp KemIndCca spkFlatIdx spkFlatIdx_inj sendOpkFlatIdx sendNoOpkFlatIdx
  sendSlotIdx pairFlatIdx pairFlatIdx_inj hndlRedPrimBudget)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (embedUnifTo primChalQ chalQ
  simulateQ_embedUnifTo evalDist_bind_true_eq_wp evalDist_pure_true_eq_ite
  boolBias_bind_uniformBool_beq_eq_boolDist sampleFin boolDist_uniformAvg_telescope
  sampleFinVec sampleFinVec_support evalDist_sampleFinVec_split_at
  length_of_mem_support_sampleCoins32)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (pairUnflat pairFlatIdx_pairUnflat
  pairUnflat_pairFlatIdx HndlTables sampleHndlTables kemEncAt kemCtAt
  hasPkCollision hasEkCollision hasCtCollision badHndlTable badHndlTable_eq_false_iff
  acceptKeysPreChecks findHonestBundleIdx findHonestCtSlotBelow
  findHonestCtSlotBelow_eq_some_imp findHonestCtSlotBelow_lt_of_kemCtAt
  findHonestCtSlotBelow_succ_of_kemCtAt findHonestCtSlotBelow_succ_of_ne_ct
  findHonestCtSlotBelow_succ_of_ne_bundle
  hndlKemHybridInitiate hndlKemHybridImpl hndlKemHybridExpCoreAt hndlKemHybridExpAt
  hndlKemHybridExp)
open Computational.Proofs.Hndl.Pqxdh.PrimSimBase (evalPrim IsPrimRightBounded SimPure SimProb
  simulateQ_chalQ mapFinPrim mapFinPrim_bounded mapFinPrim_simPure mapFinPrim_simProb_const
  sampleKemKeyGenPrim sampleKemKeyGenPrim_bounded sampleKemKeyGenPrim_simProb
  findHonestPrincipalPrim findHonestPrincipalPrim_bounded findHonestPrincipalPrim_simPure
  resolveSigPkPrim resolveSigPkPrim_bounded resolveSigPkPrim_simPure
  koskSenderOkPrim koskSenderOkPrim_bounded koskSenderOkPrim_simPure
  koskBundleOkPrim koskBundleOkPrim_bounded koskBundleOkPrim_simPure
  recordKeyIndRespPrim recordKeyIndRespPrim_bounded recordKeyIndRespPrim_simProb
  acceptKeysPreChecksPrim acceptKeysPreChecksPrim_bounded acceptKeysPreChecksPrim_simPure
  allTestedCleanHndlPrim allTestedCleanHndlPrim_bounded allTestedCleanHndlPrim_simPure
  hasBadPrecompTable StateLenInv stateLenInv_empty StateLenInv.mono
  hndlStepPrimBudget commonStepPrim commonStepPrim_bounded
  finishInitiatePrim finishInitiatePrim_bounded finishInitiateProb finishInitiatePrim_simProb
  dummyUnitImpl stateLenInv_commonStep stateLenInv_finishInitiateProb
  stateLenInv_acceptOPK_tail stateLenInv_acceptNoOPK_tail
  runWithFuel runWithFuel_pure runWithFuel_query_inl_bind runWithFuel_query_inr_bind
  runWithFuel_bounded)

/-! ## 1. Coupling helpers, precomputed lookups, and PQSPK secret masking -/

/-- If `f₁ a =ᵈ f₂ a` on all `a ∈ support mx` with `bad a = false`, then `boolDist` between
`mx >>= f₁` and `mx >>= f₂` is at most `Pr[bad = true]`. -/
theorem boolDist_bind_le_of_eq_outside_bad {α : Type} (mx : ProbComp α)
    (f₁ f₂ : α → ProbComp Bool) (bad : α → Bool)
    (hEq : ∀ a ∈ support mx, bad a = false → f₁ a =ᵈ f₂ a) :
    𝒟[mx >>= f₁].boolDist 𝒟[mx >>= f₂] ≤ 𝒟[mx >>= fun a => pure (bad a)] {true} := by
  have h1 : 𝒟[mx >>= f₁] {true} ≤
      𝒟[mx >>= f₂] {true} + 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    simp only [evalDist_bind_true_eq_wp, ← wp_add]
    refine wp_mono_of_support mx fun a ha => ?_
    cases hb : bad a
    · have hdeq := (hEq a ha hb).evalDist_eq
      simp [hdeq]
    · simp only [evalDist_pure_true_eq_ite, ↓reduceIte]
      exact (MeasureTheory.measure_le_one 𝒟[f₁ a] {true}).trans le_add_self
  have h2 : 𝒟[mx >>= f₂] {true} ≤
      𝒟[mx >>= f₁] {true} + 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    simp only [evalDist_bind_true_eq_wp, ← wp_add]
    refine wp_mono_of_support mx fun a ha => ?_
    cases hb : bad a
    · have hdeq := (hEq a ha hb).evalDist_eq
      simp [hdeq]
    · simp only [evalDist_pure_true_eq_ite, ↓reduceIte]
      exact (MeasureTheory.measure_le_one 𝒟[f₂ a] {true}).trans le_add_self
  exact ENNReal.absDiff_le_iff.mpr ⟨h1, h2⟩

theorem hasBadPrecompTable_eq_of_pk_ct {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hPk : ∀ b, (kemKeys b).1 = (tbl.kemKeys b).1)
    (hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s))
    (hCt : ∀ b s, (kemEncs (pairFlatIdx S b s)).map Prod.snd = kemCtAt P tbl b s) :
    hasBadPrecompTable S kemKeys ekPks kemEncs = badHndlTable P tbl := by
  unfold hasBadPrecompTable badHndlTable hasPkCollision hasEkCollision hasCtCollision
  simp_rw [hPk, hEk, hCt]
  rfl

/-- Precomputed version of `findHonestCtSlotBelow` reading ciphertexts directly from `kemEncs`. -/
@[expose] def findHonestCtSlotBelowPrecomp (S : Setup)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (k : Nat) (b : Fin S.N_spk_tot) (ct : Bytes) : Option (Fin S.N_send_tot) :=
  (List.finRange S.N_send_tot).find? fun s =>
    decide ((pairFlatIdx S b s).val < k) &&
      ((kemEncs (pairFlatIdx S b s)).map Prod.snd == some ct)

theorem findHonestCtSlotBelowPrecomp_eq {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hCt : ∀ b s, (kemEncs (pairFlatIdx S b s)).map Prod.snd = kemCtAt P tbl b s)
    (k : Nat) (b : Fin S.N_spk_tot) (ct : Bytes) :
    findHonestCtSlotBelowPrecomp S kemEncs k b ct = findHonestCtSlotBelow S P tbl k b ct := by
  unfold findHonestCtSlotBelowPrecomp findHonestCtSlotBelow
  congr 1; funext s; rw [hCt b s]

/-- Masks `pqspkSk` to `[]` for bundle `bStar` in a `KeyIndState S` (all other fields are
untouched). Used to relate the KEM IND-CCA reduction state (which never holds `skStar`) to the
hybrid game state. -/
@[expose] def maskSpkEntry (S : Setup) (bStar : Fin S.N_spk_tot)
    (e : (Nat × Nat) × SpkBundleEntry) : (Nat × Nat) × SpkBundleEntry :=
  if h : e.1.1 < S.N_id ∧ e.1.2 < S.N_recv then
    if spkFlatIdx S ⟨e.1.1, h.1⟩ ⟨e.1.2, h.2⟩ == bStar then
      (e.1, { e.2 with pqspkSk := [] })
    else e
  else e

@[expose] def maskPqspkSk (S : Setup) (bStar : Fin S.N_spk_tot) (st : KeyIndState S) :
    KeyIndState S :=
  { st with spkBundles := st.spkBundles.map (maskSpkEntry S bStar) }

theorem maskSpkEntry_fst (S : Setup) (bStar : Fin S.N_spk_tot) (e : (Nat × Nat) × SpkBundleEntry) :
    (maskSpkEntry S bStar e).1 = e.1 := by
  unfold maskSpkEntry; split_ifs <;> rfl

theorem maskSpkEntry_spkSk (S : Setup) (bStar : Fin S.N_spk_tot) (e : (Nat × Nat) × SpkBundleEntry) :
    (maskSpkEntry S bStar e).2.spkSk = e.2.spkSk := by
  unfold maskSpkEntry; split_ifs <;> rfl

theorem maskSpkEntry_spkPk (S : Setup) (bStar : Fin S.N_spk_tot) (e : (Nat × Nat) × SpkBundleEntry) :
    (maskSpkEntry S bStar e).2.spkPk = e.2.spkPk := by
  unfold maskSpkEntry; split_ifs <;> rfl

theorem maskSpkEntry_pqspkPk (S : Setup) (bStar : Fin S.N_spk_tot)
    (e : (Nat × Nat) × SpkBundleEntry) :
    (maskSpkEntry S bStar e).2.pqspkPk = e.2.pqspkPk := by
  unfold maskSpkEntry; split_ifs <;> rfl

theorem maskSpkEntry_pqspkSk_of_ne (S : Setup) (bStar : Fin S.N_spk_tot)
    (u : Fin S.N_id) (j : Fin S.N_recv) (b : SpkBundleEntry)
    (hne : spkFlatIdx S u j ≠ bStar) :
    (maskSpkEntry S bStar ((u.val, j.val), b)).2.pqspkSk = b.pqspkSk := by
  unfold maskSpkEntry
  have hlt : u.val < S.N_id ∧ j.val < S.N_recv := ⟨u.isLt, j.isLt⟩
  have hbeq : (spkFlatIdx S u j == bStar) = false := beq_false_of_ne hne
  simp [hlt, hbeq]

theorem maskPqspkSk_empty (S : Setup) (bStar : Fin S.N_spk_tot) (secb : Bool) :
    maskPqspkSk S bStar (KeyIndState.empty S secb) = KeyIndState.empty S secb := rfl

theorem maskPqspkSk_stateLenInv {S : Setup} {q : ℕ} {st : KeyIndState S}
    (bStar : Fin S.N_spk_tot) (hInv : StateLenInv S q st) :
    StateLenInv S q (maskPqspkSk S bStar st) := by
  have hMapFst : (st.spkBundles.map (maskSpkEntry S bStar)).map Prod.fst =
      st.spkBundles.map Prod.fst := by
    rw [List.map_map]
    exact List.map_congr_left fun e _ => maskSpkEntry_fst S bStar e
  refine { hInv with
    spks_lt := fun x hx => by
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      rw [maskSpkEntry_fst]
      exact hInv.spks_lt e he
    spks_nd := hMapFst ▸ hInv.spks_nd }

theorem koskBundleOk_maskPqspkSk {S : Setup} (P : Primitives) (bStar : Fin S.N_spk_tot)
    (st : KeyIndState S) (bundle : PreKeyBundleInput) :
    koskBundleOk P (maskPqspkSk S bStar st).principals (maskPqspkSk S bStar st).spkBundles
      (maskPqspkSk S bStar st).opkEntries (maskPqspkSk S bStar st).advKeys bundle =
    koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle := by
  unfold koskBundleOk SignalPqxdh.isGameSpk maskPqspkSk
  simp only [List.any_map, Function.comp_def, maskSpkEntry_spkPk]

theorem checkBundleProvenance_maskPqspkSk {S : Setup} (P : Primitives) (bStar : Fin S.N_spk_tot)
    (st : KeyIndState S) (bundle : PreKeyBundleInput) :
    checkBundleProvenance P (maskPqspkSk S bStar st).principals (maskPqspkSk S bStar st).spkBundles
      (maskPqspkSk S bStar st).opkEntries bundle =
    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle := by
  unfold checkBundleProvenance maskPqspkSk
  cases findHonestPrincipal P st.principals bundle.ikB with
  | none => rfl
  | some p =>
    dsimp only
    have h1 : (st.spkBundles.map (maskSpkEntry S bStar)).any
        (fun ((u, _), b) => u == p.1 && P.pow8 b.spkPk == P.pow8 bundle.spkB) =
        st.spkBundles.any (fun ((u, _), b) => u == p.1 && P.pow8 b.spkPk == P.pow8 bundle.spkB) := by
      rw [List.any_map]
      refine List.any_congr rfl fun e => ?_
      dsimp only [Function.comp_def]
      have hf := maskSpkEntry_fst S bStar e
      have hs := maskSpkEntry_spkPk S bStar e
      rw [show (maskSpkEntry S bStar e).1.1 = e.1.1 from congrArg Prod.fst hf, hs]
    have h2 : (st.spkBundles.map (maskSpkEntry S bStar)).any
        (fun ((u, _), b) => u == p.1 && b.pqspkPk == bundle.pqspkB) =
        st.spkBundles.any (fun ((u, _), b) => u == p.1 && b.pqspkPk == bundle.pqspkB) := by
      rw [List.any_map]
      refine List.any_congr rfl fun e => ?_
      dsimp only [Function.comp_def]
      have hf := maskSpkEntry_fst S bStar e
      have hp := maskSpkEntry_pqspkPk S bStar e
      rw [show (maskSpkEntry S bStar e).1.1 = e.1.1 from congrArg Prod.fst hf, hp]
    rw [h1, h2]

theorem findHonestBundleIdx_maskPqspkSk {S : Setup} (bStar : Fin S.N_spk_tot)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) :
    findHonestBundleIdx S (spkBundles.map (maskSpkEntry S bStar)) pk =
    findHonestBundleIdx S spkBundles pk := by
  unfold findHonestBundleIdx
  have hfind : (spkBundles.map (maskSpkEntry S bStar)).find? (fun (_, b) => b.pqspkPk == pk) =
      (spkBundles.find? (fun (_, b) => b.pqspkPk == pk)).map (maskSpkEntry S bStar) := by
    induction spkBundles with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, List.find?_cons, maskSpkEntry_pqspkPk]
      cases (e.2.pqspkPk == pk) <;> simp [ih]
  rw [hfind]
  cases spkBundles.find? (fun (_, b) => b.pqspkPk == pk) with
  | none => rfl
  | some e =>
    dsimp only [Option.map_some]
    have hf := maskSpkEntry_fst S bStar e
    rw [show (maskSpkEntry S bStar e).1.1 = e.1.1 from congrArg Prod.fst hf,
        show (maskSpkEntry S bStar e).1.2 = e.1.2 from congrArg Prod.snd hf]

theorem find_spkBundles_maskPqspkSk {S : Setup} (bStar : Fin S.N_spk_tot)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (key : Nat × Nat) :
    (spkBundles.map (maskSpkEntry S bStar)).find? (fun (idx, _) => idx == key) =
      (spkBundles.find? (fun (idx, _) => idx == key)).map (maskSpkEntry S bStar) := by
  induction spkBundles with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.find?_cons, maskSpkEntry_fst]
    cases (e.1 == key) <;> simp [ih]

theorem any_spkBundles_maskPqspkSk {S : Setup} (bStar : Fin S.N_spk_tot)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (key : Nat × Nat) :
    (spkBundles.map (maskSpkEntry S bStar)).any (fun (idx, _) => idx == key) =
      spkBundles.any (fun (idx, _) => idx == key) := by
  rw [List.any_map]
  exact List.any_congr rfl fun e => by simp [maskSpkEntry_fst]

theorem acceptKeysPreChecks_indep_pqspkSk (P : Primitives) (inp : AcceptKeysInput) (sk' : Bytes) :
    acceptKeysPreChecks P { inp with pqspkBSk := sk' } = acceptKeysPreChecks P inp := rfl

theorem allTestedCleanHndl_maskPqspkSk {S : Setup} (P : Primitives) (bStar : Fin S.N_spk_tot)
    (st : KeyIndState S) :
    allTestedCleanHndl P (maskPqspkSk S bStar st) = allTestedCleanHndl P st := by
  unfold allTestedCleanHndl SignalPqxdh.isKeyIndInitStillFresh SignalPqxdh.isKeyIndRespStillFresh
    SignalPqxdh.keyIndInitCorruptionClause maskPqspkSk
  rfl

/-- Invariant asserting that every honest `spkBundles` entry in `st` carries the pre-sampled KEM
keypair from `tbl.kemKeys`. -/
@[expose] def SpkTableInv (S : Setup) (tbl : HndlTables S) (st : KeyIndState S) : Prop :=
  ∀ x ∈ st.spkBundles,
    ∃ (hu : x.1.1 < S.N_id) (hj : x.1.2 < S.N_recv),
      x.2.pqspkPk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).1 ∧
      x.2.pqspkSk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).2

theorem SpkTableInv.empty (S : Setup) (tbl : HndlTables S) (secb : Bool) :
    SpkTableInv S tbl (KeyIndState.empty S secb) := by
  intro x hx; simp [KeyIndState.empty] at hx

/-- Combined step invariant for `hndlKemHybridImpl`. -/
@[expose] def KemHybInv (S : Setup) (tbl : HndlTables S) (used : ℕ) (st : KeyIndState S) : Prop :=
  StateLenInv S used st ∧ SpkTableInv S tbl st

/-! ## 2. Straight-line KEM IND-CCA2 reduction (`hndlKemCcaRed`) -/

/-- Initiator handler (`initiateOPK` / `initiateNoOPK`) for `hndlKemCcaRed`. -/
@[expose] def kemCcaInitStepPrim (S : Setup) (b : QueryBudget)
    (ekSks : Fin S.N_send_tot → Bytes) (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) (kVal : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + kemCcaSpec) (KeyIndResponse × KeyIndState S) :=
  if st.sessions.any (fun e => e.sid == sid) then
    pure (.noneResp, st)
  else
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => pure (.noneResp, st)
    | some (_, uEntry) =>
      koskBundleOkPrim (st.principals.take S.N_id) (st.spkBundles.take S.N_spk_tot)
        (st.opkEntries.take S.N_opk_tot) (st.advKeys.take b.q_total) bundle >>= fun okKosk =>
      if !okKosk then pure (.noneResp, st)
      else
        resolveSigPkPrim (st.principals.take S.N_id) bundle.ikB >>= fun sigPkB =>
        primChalQ (.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig) >>= fun vSpk =>
        primChalQ (.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) >>= fun vPq =>
        if !(vSpk && vPq) then pure (.noneResp, st)
        else
          let ekASk := ekSks sSlot
          let ekAPk := ekPks sSlot
          (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
           | some bIdx =>
             let idx := pairFlatIdx S bIdx sSlot
             match kemEncs idx with
             | none => pure none
             | some (ss0, ct) => pure (some (if idx.val < kVal then randSs idx else ss0, ct))
           | none =>
             embedUnifTo sampleCoins32 >>= fun kemCoins =>
             primChalQ (.kemEncaps bundle.pqspkB kemCoins)) >>= fun kemRes =>
          match kemRes with
          | none => pure (.noneResp, st)
          | some (ss, kemCt) =>
            primChalQ (.x25519 uEntry.secIKA0 bundle.spkB) >>= fun dh1 =>
            primChalQ (.x25519 ekASk bundle.ikB) >>= fun dh2 =>
            primChalQ (.x25519 ekASk bundle.spkB) >>= fun dh3 =>
            (match bundle.opkB? with
             | none => pure none
             | some (_, opkPk) => primChalQ (.x25519 ekASk opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
            primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)) >>= fun drKeyReal =>
            finishInitiatePrim S sid uEntry bundle ekASk ekAPk kemCt drKeyReal st

/-- Responder `acceptOPK` handler for `hndlKemCcaRed`. -/
@[expose] def kemCcaAcceptOpkStepPrim (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr)
    (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + kemCcaSpec) (KeyIndResponse × KeyIndState S) :=
  if !(hdr.spkId == UInt32.ofNat j.val &&
       hdr.pqspkId == UInt32.ofNat j.val &&
       hdr.opkId? == some (UInt32.ofNat o.val) &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    pure (.noneResp, st)
  else if st.usedRecvOPK.contains (kB.val, j.val, o.val) then
    pure (.noneResp, st)
  else
    koskSenderOkPrim (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk >>= fun okS =>
    if !okS then pure (.noneResp, st)
    else
      match st.principals.find? (fun (idx, _) => idx == kB.val),
            st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)),
            st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
      | some (_, kEntry), some (_, bEntry), some (_, oEntry) =>
        if oEntry.consumed then pure (.noneResp, st)
        else
          let (replayOk, usedTriples') :=
            checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
          let accInp : AcceptKeysInput := {
            ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
            spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
            opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
            trustedPeer := true, replayOk := replayOk, hdr := hdr }
          acceptKeysPreChecksPrim accInp >>= fun okPre =>
          if !okPre then pure (.noneResp, st)
          else
            let bIdx := spkFlatIdx S kB j
            (match findHonestCtSlotBelowPrecomp S kemEncs kVal bIdx hdr.kemCt with
             | some s => pure (some (randSs (pairFlatIdx S bIdx s)))
             | none =>
               if bIdx == bStar && hdr.kemCt == ctStar then pure (some ssStar)
               else if bIdx == bStar then chalQ (C := kemCcaSpec) (.decaps hdr.kemCt)
               else primChalQ (.kemDecaps bEntry.pqspkSk hdr.kemCt)) >>= fun ss? =>
            match ss? with
            | none => pure (.noneResp, st)
            | some ss =>
              primChalQ (.x25519 bEntry.spkSk hdr.ikAPk) >>= fun dh1 =>
              primChalQ (.x25519 kEntry.secIKA0 hdr.ekAPk) >>= fun dh2 =>
              primChalQ (.x25519 bEntry.spkSk hdr.ekAPk) >>= fun dh3 =>
              primChalQ (.x25519 oEntry.opkSk hdr.ekAPk) >>= fun dh4 =>
              primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 (some dh4) ss)) >>= fun drKey =>
              let opkEntries' := st.opkEntries.map (fun (idx, e) =>
                if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
              let st1 := { st with
                opkEntries := opkEntries',
                usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK,
                seenKyberBaseKeys := usedTriples' }
              findHonestPrincipalPrim (st.principals.take S.N_id) hdr.ikAPk >>= fun hp =>
              recordKeyIndRespPrim {
                sid := .recvOPK kB j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
                opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
                senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } st1 >>= fun st2 =>
              match hp with
              | some _ => pure (.acceptFreshResp, st2)
              | none   => pure (.drKeyResp drKey, st2)
      | _, _, _ => pure (.noneResp, st)

/-- Responder `acceptNoOPK` handler for `hndlKemCcaRed`. -/
@[expose] def kemCcaAcceptNoOpkStepPrim (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr)
    (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + kemCcaSpec) (KeyIndResponse × KeyIndState S) :=
  if !(hdr.spkId == UInt32.ofNat j.val &&
       hdr.pqspkId == UInt32.ofNat j.val &&
       hdr.opkId? == none &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    pure (.noneResp, st)
  else if st.usedRecvNoOPK.contains (kB.val, j.val, l.val) then
    pure (.noneResp, st)
  else
    koskSenderOkPrim (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk >>= fun okS =>
    if !okS then pure (.noneResp, st)
    else
      match st.principals.find? (fun (idx, _) => idx == kB.val),
            st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | some (_, kEntry), some (_, bEntry) =>
        let (replayOk, usedTriples') :=
          checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
        let accInp : AcceptKeysInput := {
          ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
          spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
          opkBSk? := none, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
          trustedPeer := true, replayOk := replayOk, hdr := hdr }
        acceptKeysPreChecksPrim accInp >>= fun okPre =>
        if !okPre then pure (.noneResp, st)
        else
          let bIdx := spkFlatIdx S kB j
          (match findHonestCtSlotBelowPrecomp S kemEncs kVal bIdx hdr.kemCt with
           | some s => pure (some (randSs (pairFlatIdx S bIdx s)))
           | none =>
             if bIdx == bStar && hdr.kemCt == ctStar then pure (some ssStar)
             else if bIdx == bStar then chalQ (C := kemCcaSpec) (.decaps hdr.kemCt)
             else primChalQ (.kemDecaps bEntry.pqspkSk hdr.kemCt)) >>= fun ss? =>
          match ss? with
          | none => pure (.noneResp, st)
          | some ss =>
            primChalQ (.x25519 bEntry.spkSk hdr.ikAPk) >>= fun dh1 =>
            primChalQ (.x25519 kEntry.secIKA0 hdr.ekAPk) >>= fun dh2 =>
            primChalQ (.x25519 bEntry.spkSk hdr.ekAPk) >>= fun dh3 =>
            primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 none ss)) >>= fun drKey =>
            let st1 := { st with
              usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK,
              seenKyberBaseKeys := usedTriples' }
            findHonestPrincipalPrim (st.principals.take S.N_id) hdr.ikAPk >>= fun hp =>
            recordKeyIndRespPrim {
              sid := .recvNoOPK kB j l, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
              opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
              senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } st1 >>= fun st2 =>
            match hp with
            | some _ => pure (.acceptFreshResp, st2)
            | none   => pure (.drKeyResp drKey, st2)
      | _, _ => pure (.noneResp, st)

/-- Per-query dispatch step for `hndlKemCcaRed`. -/
@[expose] def kemCcaStepPrim (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks : Fin S.N_send_tot → Bytes) (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + kemCcaSpec) (KeyIndResponse × KeyIndState S) :=
  match q with
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then pure (.noneResp, st)
    else kemCcaInitStepPrim S b ekSks ekPks kemEncs randSs kVal (.sendOPK u i) u
      (sendOpkFlatIdx S u i) bundle st
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then pure (.noneResp, st)
    else kemCcaInitStepPrim S b ekSks ekPks kemEncs randSs kVal (.sendNoOPK u i) u
      (sendNoOpkFlatIdx S u i) bundle st
  | .acceptOPK kB j o hdr =>
    kemCcaAcceptOpkStepPrim S b kemEncs randSs kVal bStar ctStar ssStar kB j o hdr st
  | .acceptNoOPK kB j l hdr =>
    kemCcaAcceptNoOpkStepPrim S b kemEncs randSs kVal bStar ctStar ssStar kB j l hdr st
  | q => commonStepPrim S kemKeys q st

/-- Body of `hndlKemCcaRed` for a fixed pair index `k : Fin (S.N_spk_tot * S.N_send_tot)`. -/
@[expose] def hndlKemCcaRedBody (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) (pkStar ctStar ssStar : Bytes) :
    OracleComp (PrimBaseSpec + kemCcaSpec) Bool :=
  let (bStar, _) := pairUnflat S k
  mapFinPrim S.N_spk_tot (fun _ => sampleKemKeyGenPrim (C := kemCcaSpec)) >>= fun kemKeysBase =>
  let kemKeys := Function.update kemKeysBase bStar (pkStar, ([] : Bytes))
  embedUnifTo (sampleFinVec S.N_send_tot sampleScalar32) >>= fun ekSks =>
  mapFinPrim S.N_send_tot (fun s => primChalQ (.x25519Base (ekSks s))) >>= fun ekPks =>
  embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32) >>= fun kemCoins =>
  mapFinPrim (S.N_spk_tot * S.N_send_tot) (fun idx =>
    if idx == k then pure (some (ssStar, ctStar))
    else
      let p := pairUnflat S idx
      primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx))) >>= fun kemEncs =>
  embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32) >>= fun randSs =>
  if hasBadPrecompTable S kemKeys ekPks kemEncs then
    embedUnifTo ($ᵗ Bool)
  else
    embedUnifTo ($ᵗ Bool) >>= fun secb =>
    runWithFuel (kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSs k.val bStar ctStar ssStar)
      A.run (KeyIndState.empty S secb) b.q_total >>= fun (b', finalSt) =>
    allTestedCleanHndlPrim finalSt >>= fun clean =>
    if !clean then embedUnifTo ($ᵗ Bool)
    else pure (b' == secb)

/-- Straight-line, non-rewinding KEM IND-CCA2 reduction for Hop 2. -/
@[expose] def hndlKemCcaRed (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : KemIndCcaAdv where
  run pkStar ctStar ssStar :=
    if hM : S.N_spk_tot * S.N_send_tot = 0 then
      embedUnifTo ($ᵗ Bool)
    else
      haveI : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
        hndlKemCcaRedBody S b A.1 k pkStar ctStar ssStar
  q_dec  := b.q_total
  q_prim := hndlRedPrimBudget S b

/-! ## 3. Query-budget compliance of `hndlKemCcaRed` -/

theorem kemCcaInitStepPrim_bounded (S : Setup) (b : QueryBudget)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) (kVal : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    IsPrimRightBounded
      (kemCcaInitStepPrim S b ekSks ekPks kemEncs randSs kVal sid u sSlot bundle st)
      (hndlStepPrimBudget S b) 0 := by
  unfold kemCcaInitStepPrim
  refine IsPrimRightBounded.ite _
    (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
    (fun _ => ?_)
  cases st.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
  | some p =>
    have hP : (st.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
    have hS : (st.spkBundles.take S.N_spk_tot).length ≤ S.N_spk_tot := List.length_take_le _ _
    have hO : (st.opkEntries.take S.N_opk_tot).length ≤ S.N_opk_tot := List.length_take_le _ _
    have hA : (st.advKeys.take b.q_total).length ≤ b.q_total := List.length_take_le _ _
    have hTail : ∀ (okKosk : Bool), IsPrimRightBounded
        (if !okKosk then pure (.noneResp, st)
         else
           resolveSigPkPrim (C := kemCcaSpec) (st.principals.take S.N_id) bundle.ikB >>= fun sigPkB =>
           primChalQ (.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig) >>= fun vSpk =>
           primChalQ (.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) >>= fun vPq =>
           if !(vSpk && vPq) then pure (.noneResp, st)
           else
             (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
              | some bIdx =>
                let idx := pairFlatIdx S bIdx sSlot
                match kemEncs idx with
                | none => pure none
                | some (ss0, ct) => pure (some (if idx.val < kVal then randSs idx else ss0, ct))
              | none =>
                embedUnifTo sampleCoins32 >>= fun kemCoins =>
                primChalQ (.kemEncaps bundle.pqspkB kemCoins)) >>= fun kemRes =>
             match kemRes with
             | none => pure (.noneResp, st)
             | some (ss, kemCt) =>
               primChalQ (.x25519 p.2.secIKA0 bundle.spkB) >>= fun dh1 =>
               primChalQ (.x25519 (ekSks sSlot) bundle.ikB) >>= fun dh2 =>
               primChalQ (.x25519 (ekSks sSlot) bundle.spkB) >>= fun dh3 =>
               (match bundle.opkB? with
                | none => pure none
                | some (_, opkPk) => primChalQ (.x25519 (ekSks sSlot) opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
               primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)) >>= fun drKeyReal =>
               finishInitiatePrim S sid p.2 bundle (ekSks sSlot) (ekPks sSlot) kemCt drKeyReal st)
        (4 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 14) 0 := fun okKosk => by
      refine IsPrimRightBounded.ite _
        (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl) (fun _ => ?_)
      have hKem : IsPrimRightBounded
          (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
           | some bIdx =>
             let idx := pairFlatIdx S bIdx sSlot
             match kemEncs idx with
             | none => pure none
             | some (ss0, ct) => pure (some (if idx.val < kVal then randSs idx else ss0, ct))
           | none =>
             embedUnifTo (C := kemCcaSpec) sampleCoins32 >>= fun kemCoins =>
             primChalQ (.kemEncaps bundle.pqspkB kemCoins)) 1 0 := by
        cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
        | some bIdx =>
          dsimp only
          cases kemEncs (pairFlatIdx S bIdx sSlot) with
          | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
          | some _ => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
        | none =>
          dsimp only
          simpa using (IsPrimRightBounded.embedUnif (C := kemCcaSpec) sampleCoins32).bind
            (p₂ := 1) (r₂ := 0) fun kemCoins =>
              IsPrimRightBounded.primQ (.kemEncaps bundle.pqspkB kemCoins)
      have hDh4 : IsPrimRightBounded
          (match bundle.opkB? with
           | none => pure (none : Option Bytes)
           | some (_, opkPk) => primChalQ (C := kemCcaSpec) (.x25519 (ekSks sSlot) opkPk) >>=
             fun dh4 => pure (some dh4)) 1 0 := by
        cases bundle.opkB? with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
        | some _ =>
          exact ((IsPrimRightBounded.primQ _).bind (p₂ := 0) (r₂ := 0) fun _ =>
            IsPrimRightBounded.pure _).mono (by omega) le_rfl
      have hAfterKem : ∀ kemRes : Option (Bytes × Bytes), IsPrimRightBounded
          (match kemRes with
           | none => pure (.noneResp, st)
           | some (ss, kemCt) =>
             primChalQ (C := kemCcaSpec) (.x25519 p.2.secIKA0 bundle.spkB) >>= fun dh1 =>
             primChalQ (.x25519 (ekSks sSlot) bundle.ikB) >>= fun dh2 =>
             primChalQ (.x25519 (ekSks sSlot) bundle.spkB) >>= fun dh3 =>
             (match bundle.opkB? with
              | none => pure none
              | some (_, opkPk) => primChalQ (.x25519 (ekSks sSlot) opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
             primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)) >>= fun drKeyReal =>
             finishInitiatePrim S sid p.2 bundle (ekSks sSlot) (ekPks sSlot) kemCt drKeyReal st)
          (3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 10) 0 := fun kemRes => by
        cases kemRes with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
        | some res =>
          exact ((IsPrimRightBounded.primQ _).bind fun _ =>
            (IsPrimRightBounded.primQ _).bind fun _ =>
            (IsPrimRightBounded.primQ _).bind fun _ =>
            hDh4.bind fun _ =>
            (IsPrimRightBounded.primQ _).bind fun _ =>
            finishInitiatePrim_bounded S sid p.2 bundle (ekSks sSlot) (ekPks sSlot) res.2 _ st).mono
            (by omega) le_rfl
      have hKemAll : IsPrimRightBounded _ (3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 11) 0 :=
        (hKem.bind hAfterKem).mono (by omega) le_rfl
      refine ((resolveSigPkPrim_bounded (st.principals.take S.N_id) bundle.ikB).bind fun _ =>
        (IsPrimRightBounded.primQ _).bind fun _ =>
        (IsPrimRightBounded.primQ _).bind fun _ =>
        IsPrimRightBounded.ite _
          (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
          (fun _ => hKemAll)).mono ?_ le_rfl
      omega
    refine ((koskBundleOkPrim_bounded (st.principals.take S.N_id) (st.spkBundles.take S.N_spk_tot)
      (st.opkEntries.take S.N_opk_tot) (st.advKeys.take b.q_total) bundle).bind hTail).mono
      ?_ le_rfl
    unfold hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
    omega

theorem kemCcaAcceptOpkStepPrim_bounded (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr)
    (st : KeyIndState S) :
    IsPrimRightBounded
      (kemCcaAcceptOpkStepPrim S b kemEncs randSs kVal bStar ctStar ssStar kB j o hdr st)
      (hndlStepPrimBudget S b) 1 := by
  unfold kemCcaAcceptOpkStepPrim
  refine IsPrimRightBounded.ite _
    (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
  refine IsPrimRightBounded.ite _
    (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
  have hP : (st.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
  have hA : (st.advKeys.take b.q_total).length ≤ b.q_total := List.length_take_le _ _
  refine ((koskSenderOkPrim_bounded (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk).bind
    (p₂ := S.N_id + 8 * S.N_send_tot + 12) (r₂ := 1) fun okS => ?_).mono ?_ (by omega)
  · refine IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    | some kP =>
      cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      | some bP =>
        cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
        | some oP =>
          refine IsPrimRightBounded.ite _
            (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
          refine ((acceptKeysPreChecksPrim_bounded _).bind
            (p₂ := S.N_id + 8 * S.N_send_tot + 7) (r₂ := 1) fun okPre => ?_).mono
            (by omega) (by omega)
          refine IsPrimRightBounded.ite _
            (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
          have hSs : IsPrimRightBounded
              (match findHonestCtSlotBelowPrecomp S kemEncs kVal (spkFlatIdx S kB j) hdr.kemCt with
               | some s => pure (some (randSs (pairFlatIdx S (spkFlatIdx S kB j) s)))
               | none =>
                 if spkFlatIdx S kB j == bStar && hdr.kemCt == ctStar then pure (some ssStar)
                 else if spkFlatIdx S kB j == bStar then chalQ (C := kemCcaSpec) (.decaps hdr.kemCt)
                 else primChalQ (.kemDecaps bP.2.pqspkSk hdr.kemCt)) 1 1 := by
            cases findHonestCtSlotBelowPrecomp S kemEncs kVal (spkFlatIdx S kB j) hdr.kemCt with
            | some _ => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
            | none =>
              refine IsPrimRightBounded.ite _
                (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
                (fun _ => IsPrimRightBounded.ite _
                  (fun _ => (IsPrimRightBounded.chalQ _).mono (Nat.zero_le _) le_rfl)
                  (fun _ => (IsPrimRightBounded.primQ _).mono le_rfl (Nat.zero_le _)))
          refine (hSs.bind (p₂ := S.N_id + 8 * S.N_send_tot + 6) (r₂ := 0) fun ss? => ?_).mono
            (by omega) (by omega)
          cases ss? with
          | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
          | some _ =>
            refine ((IsPrimRightBounded.primQ _).bind fun _ =>
              (IsPrimRightBounded.primQ _).bind fun _ =>
              (IsPrimRightBounded.primQ _).bind fun _ =>
              (IsPrimRightBounded.primQ _).bind fun _ =>
              (IsPrimRightBounded.primQ _).bind fun _ =>
              (findHonestPrincipalPrim_bounded (st.principals.take S.N_id) hdr.ikAPk).bind
                (p₂ := 8 * S.N_send_tot) (r₂ := 0) fun hp =>
              ((recordKeyIndRespPrim_bounded _ _).bind (p₂ := 0) (r₂ := 0) fun _ => by
                cases hp <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl).mono
              (by omega) le_rfl
  · unfold hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
    omega

theorem kemCcaAcceptNoOpkStepPrim_bounded (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr)
    (st : KeyIndState S) :
    IsPrimRightBounded
      (kemCcaAcceptNoOpkStepPrim S b kemEncs randSs kVal bStar ctStar ssStar kB j l hdr st)
      (hndlStepPrimBudget S b) 1 := by
  unfold kemCcaAcceptNoOpkStepPrim
  refine IsPrimRightBounded.ite _
    (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
  refine IsPrimRightBounded.ite _
    (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
  have hP : (st.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
  have hA : (st.advKeys.take b.q_total).length ≤ b.q_total := List.length_take_le _ _
  refine ((koskSenderOkPrim_bounded (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk).bind
    (p₂ := S.N_id + 8 * S.N_send_tot + 11) (r₂ := 1) fun okS => ?_).mono ?_ (by omega)
  · refine IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    | some kP =>
      cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      | some bP =>
        refine ((acceptKeysPreChecksPrim_bounded _).bind
          (p₂ := S.N_id + 8 * S.N_send_tot + 6) (r₂ := 1) fun okPre => ?_).mono
          (by omega) (by omega)
        refine IsPrimRightBounded.ite _
          (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
        have hSs : IsPrimRightBounded
            (match findHonestCtSlotBelowPrecomp S kemEncs kVal (spkFlatIdx S kB j) hdr.kemCt with
             | some s => pure (some (randSs (pairFlatIdx S (spkFlatIdx S kB j) s)))
             | none =>
               if spkFlatIdx S kB j == bStar && hdr.kemCt == ctStar then pure (some ssStar)
               else if spkFlatIdx S kB j == bStar then chalQ (C := kemCcaSpec) (.decaps hdr.kemCt)
               else primChalQ (.kemDecaps bP.2.pqspkSk hdr.kemCt)) 1 1 := by
          cases findHonestCtSlotBelowPrecomp S kemEncs kVal (spkFlatIdx S kB j) hdr.kemCt with
          | some _ => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
          | none =>
            refine IsPrimRightBounded.ite _
              (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
              (fun _ => IsPrimRightBounded.ite _
                (fun _ => (IsPrimRightBounded.chalQ _).mono (Nat.zero_le _) le_rfl)
                (fun _ => (IsPrimRightBounded.primQ _).mono le_rfl (Nat.zero_le _)))
        refine (hSs.bind (p₂ := S.N_id + 8 * S.N_send_tot + 5) (r₂ := 0) fun ss? => ?_).mono
          (by omega) (by omega)
        cases ss? with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
        | some _ =>
          refine ((IsPrimRightBounded.primQ _).bind fun _ =>
            (IsPrimRightBounded.primQ _).bind fun _ =>
            (IsPrimRightBounded.primQ _).bind fun _ =>
            (IsPrimRightBounded.primQ _).bind fun _ =>
            (findHonestPrincipalPrim_bounded (st.principals.take S.N_id) hdr.ikAPk).bind
              (p₂ := 8 * S.N_send_tot) (r₂ := 0) fun hp =>
            ((recordKeyIndRespPrim_bounded _ _).bind (p₂ := 0) (r₂ := 0) fun _ => by
              cases hp <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl).mono
            (by omega) le_rfl
  · unfold hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
    omega

theorem kemCcaStepPrim_bounded (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    IsPrimRightBounded
      (kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSs kVal bStar ctStar ssStar q st)
      (hndlStepPrimBudget S b) 1 := by
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [kemCcaStepPrim]
    exact IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
      (fun _ => (kemCcaInitStepPrim_bounded S b ekSks ekPks kemEncs randSs kVal
        (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle st).mono le_rfl (Nat.zero_le _))
  | initiateNoOPK u i bundle =>
    dsimp only [kemCcaStepPrim]
    exact IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
      (fun _ => (kemCcaInitStepPrim_bounded S b ekSks ekPks kemEncs randSs kVal
        (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle st).mono le_rfl (Nat.zero_le _))
  | acceptOPK kB j o hdr =>
    exact kemCcaAcceptOpkStepPrim_bounded S b kemEncs randSs kVal bStar ctStar ssStar kB j o hdr st
  | acceptNoOPK kB j l hdr =>
    exact kemCcaAcceptNoOpkStepPrim_bounded S b kemEncs randSs kVal bStar ctStar ssStar kB j l hdr st
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [kemCcaStepPrim]
    exact (commonStepPrim_bounded S kemKeys _ st).mono
      (by unfold hndlStepPrimBudget; omega) (Nat.zero_le _)

theorem hndlKemCcaRed_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (hndlKemCcaRed S b A).Bounded ∧
    (hndlKemCcaRed S b A).q_dec ≤ b.q_total ∧
    (hndlKemCcaRed S b A).q_prim ≤ hndlRedPrimBudget S b := by
  have hRun : ∀ pkStar ctStar ssStar,
      IsPrimRightBounded ((hndlKemCcaRed S b A).run pkStar ctStar ssStar)
        (hndlRedPrimBudget S b) b.q_total := by
    intro pkStar ctStar ssStar
    dsimp only [hndlKemCcaRed]
    split_ifs with hM
    · exact (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _)
    · have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      refine ((IsPrimRightBounded.embedUnif (sampleFin (S.N_spk_tot * S.N_send_tot))).bind
        (p₂ := hndlRedPrimBudget S b) (r₂ := b.q_total) fun k => ?_).mono (by omega) (by omega)
      unfold hndlKemCcaRedBody
      have hKeys : IsPrimRightBounded
          (mapFinPrim S.N_spk_tot (fun _ => sampleKemKeyGenPrim (C := kemCcaSpec)))
          S.N_spk_tot 0 := by
        simpa using mapFinPrim_bounded S.N_spk_tot
          (fun _ => sampleKemKeyGenPrim (C := kemCcaSpec)) 1 0 (fun _ => sampleKemKeyGenPrim_bounded)
      refine (hKeys.bind
        (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + (b.q_total + 1) * hndlStepPrimBudget S b)
        (r₂ := b.q_total) fun kemKeysBase => ?_).mono ?_ (by omega)
      · refine ((IsPrimRightBounded.embedUnif (sampleFinVec S.N_send_tot sampleScalar32)).bind
          (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + (b.q_total + 1) * hndlStepPrimBudget S b)
          (r₂ := b.q_total) fun ekSks => ?_).mono (by omega) (by omega)
        have hEks : IsPrimRightBounded
            (mapFinPrim S.N_send_tot (fun s : Fin S.N_send_tot =>
              primChalQ (C := kemCcaSpec) (.x25519Base (ekSks s))))
            S.N_send_tot 0 := by
          simpa using mapFinPrim_bounded S.N_send_tot
            (fun s : Fin S.N_send_tot => primChalQ (C := kemCcaSpec) (.x25519Base (ekSks s)))
            1 0 (fun s => IsPrimRightBounded.primQ _)
        refine (hEks.bind
          (p₂ := S.N_spk_tot * S.N_send_tot + (b.q_total + 1) * hndlStepPrimBudget S b)
          (r₂ := b.q_total) fun ekPks => ?_).mono (by omega) (by omega)
        refine ((IsPrimRightBounded.embedUnif
            (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)).bind
          (p₂ := S.N_spk_tot * S.N_send_tot + (b.q_total + 1) * hndlStepPrimBudget S b)
          (r₂ := b.q_total) fun kemCoins => ?_).mono (by omega) (by omega)
        have hEncs : IsPrimRightBounded
            (mapFinPrim (S.N_spk_tot * S.N_send_tot) (fun idx =>
              if idx == k then pure (some (ssStar, ctStar))
              else
                let p := pairUnflat S idx
                primChalQ (C := kemCcaSpec)
                  (.kemEncaps (Function.update kemKeysBase (pairUnflat S k).1 (pkStar, []) p.1).1
                    (kemCoins idx))))
            (S.N_spk_tot * S.N_send_tot) 0 := by
          simpa using mapFinPrim_bounded (S.N_spk_tot * S.N_send_tot)
            (fun idx =>
              if idx == k then pure (some (ssStar, ctStar))
              else
                let p := pairUnflat S idx
                primChalQ (C := kemCcaSpec)
                  (.kemEncaps (Function.update kemKeysBase (pairUnflat S k).1 (pkStar, []) p.1).1
                    (kemCoins idx)))
            1 0 (fun idx => IsPrimRightBounded.ite _
              (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
              (fun _ => IsPrimRightBounded.primQ _))
        refine (hEncs.bind
          (p₂ := (b.q_total + 1) * hndlStepPrimBudget S b) (r₂ := b.q_total) fun kemEncs => ?_).mono
          (by omega) (by omega)
        refine ((IsPrimRightBounded.embedUnif
            (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)).bind
          (p₂ := (b.q_total + 1) * hndlStepPrimBudget S b) (r₂ := b.q_total) fun randSs => ?_).mono
          (by omega) (by omega)
        refine IsPrimRightBounded.ite _
          (fun _ => (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _))
          (fun _ => ?_)
        refine ((IsPrimRightBounded.embedUnif ($ᵗ Bool)).bind
          (p₂ := (b.q_total + 1) * hndlStepPrimBudget S b) (r₂ := b.q_total) fun secb => ?_).mono
          (by omega) (by omega)
        have hRunFuel := runWithFuel_bounded
          (kemCcaStepPrim S b (Function.update kemKeysBase (pairUnflat S k).1 (pkStar, []))
            ekSks ekPks kemEncs randSs k.val (pairUnflat S k).1 ctStar ssStar)
          (hndlStepPrimBudget S b) 1
          (kemCcaStepPrim_bounded S b _ ekSks ekPks kemEncs randSs k.val (pairUnflat S k).1 ctStar ssStar)
          A.1.run (KeyIndState.empty S secb) b.q_total
        refine (hRunFuel.bind (p₂ := 4 * S.N_sess_tot) (r₂ := 0) fun res => ?_).mono ?_ ?_
        · refine ((allTestedCleanHndlPrim_bounded res.2).bind (p₂ := 0) (r₂ := 0) fun clean => ?_).mono
            (by omega) (by omega)
          exact IsPrimRightBounded.ite _
            (fun _ => IsPrimRightBounded.embedUnif ($ᵗ Bool))
            (fun _ => IsPrimRightBounded.pure _)
        · have h4 : 4 * S.N_sess_tot ≤ hndlStepPrimBudget S b := by
            unfold hndlStepPrimBudget; omega
          have hmul : (b.q_total + 1) * hndlStepPrimBudget S b =
              b.q_total * hndlStepPrimBudget S b + hndlStepPrimBudget S b := Nat.add_one_mul _ _
          omega
        · rw [Nat.mul_one]; omega
      · unfold hndlRedPrimBudget hndlStepPrimBudget; omega
  exact ⟨⟨fun pk ct ss => (hRun pk ct ss).2, fun pk ct ss => (hRun pk ct ss).1⟩, le_rfl, le_rfl⟩

/-! ## 4. Relational simulation soundness and exact step-by-step matching -/

/-- Relational stateless simulation soundness of `runWithFuel` up to a state projection
`proj : σ₂ → σ₁`. -/
theorem evalDistEq_simulateQ_runWithFuel_rel {ι ιC : Type} {C : OracleSpec.{0, 0} ιC}
    {spec : OracleSpec.{0, 0} ι} {σ₁ σ₂ : Type}
    (P : Primitives) (cImpl : QueryImpl C ProbComp)
    (proj : σ₂ → σ₁)
    (step : (q : ι) → σ₁ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ₁))
    (target : QueryImpl spec (StateT σ₂ ProbComp))
    (Inv : ℕ → σ₂ → Prop) (limit : ℕ)
    (hStep : ∀ used q s₂, used < limit → Inv used s₂ →
      simulateQ (primBaseImpl P + cImpl) (step q (proj s₂)) =ᵈ
        (fun p => (p.1, proj p.2)) <$> (target q).run s₂)
    (hPres : ∀ used q s₂, Inv used s₂ →
      ∀ p ∈ support ((target q).run s₂), Inv (used + 1) p.2)
    (oa : OracleComp (unifSpec + spec) Bool) (used fuel : ℕ)
    (hSum : used + fuel ≤ limit)
    (hQb : oa.IsQueryBoundP (fun q => isGameQuery q = true) fuel)
    (s₀ : σ₂) (hInv₀ : Inv used s₀) :
    simulateQ (primBaseImpl P + cImpl) (runWithFuel step oa (proj s₀) fuel) =ᵈ
      (fun p => (p.1, proj p.2)) <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + target)
          oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing used fuel s₀ with
  | pure b =>
    simp [runWithFuel_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hQb
    rcases q with uq | gq
    · rw [runWithFuel_query_inl_bind, simulateQ_bind, simulateQ_embedUnifTo]
      simp only [simulateQ_query_bind, StateT.run_bind, monadLift_self]
      change (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          simulateQ (primBaseImpl P + cImpl) (runWithFuel step (k u) (proj s₀) fuel)) =ᵈ
        (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          (fun p => (p.1, proj p.2)) <$>
            (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + target)
              (k u)).run s₀)
      refine evalDistEq_bind_right_of_mem_support _ fun u _ => ?_
      have hF : isGameQuery (ι := ι) (.inl uq) = false := rfl
      have hQb' : (k u).IsQueryBoundP (fun q => isGameQuery q = true) fuel := by
        simpa only [hF, Bool.false_eq_true, ↓reduceIte] using hQb.2 u
      exact ih u used fuel hSum hQb' s₀ hInv₀
    · rcases hQb with ⟨hFl | hPos, hK⟩
      · simp [isGameQuery] at hFl
      · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
        rw [runWithFuel_query_inr_bind, simulateQ_bind]
        simp only [simulateQ_query_bind, StateT.run_bind, map_bind]
        change (simulateQ (primBaseImpl P + cImpl) (step gq (proj s₀)) >>= fun p =>
            simulateQ (primBaseImpl P + cImpl) (runWithFuel step (k p.1) p.2 f)) =ᵈ
          ((target gq).run s₀ >>= fun p =>
            (fun r => (r.1, proj r.2)) <$>
              (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + target)
                (k p.1)).run p.2)
        refine ((hStep used gq s₀ (by omega) hInv₀).bind_left _).trans ?_
        rw [bind_map_left]
        refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
        have hT : isGameQuery (ι := ι) (.inr gq) = true := rfl
        have hQb' : (k p.1).IsQueryBoundP (fun q => isGameQuery q = true) f := by
          simpa only [hT, ↓reduceIte, Nat.succ_sub_one] using hK p.1
        exact ih p.1 (used + 1) f (by omega) hQb' p.2 (hPres used gq s₀ hInv₀ p hp)

private theorem maskPqspkSk_revealSpkSk_comm {S : Setup} (bStar : Fin S.N_spk_tot)
    (u : Fin S.N_id) (j : Fin S.N_recv) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) :
    (spkBundles.map (maskSpkEntry S bStar)).map (fun (idx, b) =>
      if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) =
    (spkBundles.map (fun (idx, b) =>
      if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))).map
      (maskSpkEntry S bStar) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  dsimp only [Function.comp_def]
  rw [maskSpkEntry_fst]
  unfold maskSpkEntry
  by_cases hlt : x.1.1 < S.N_id ∧ x.1.2 < S.N_recv
  · simp only [hlt]
    by_cases hidx : x.1 == (u.val, j.val)
    · simp only [hidx, ↓reduceIte]
      by_cases hb : spkFlatIdx S ⟨x.1.1, hlt.1⟩ ⟨x.1.2, hlt.2⟩ == bStar
      · simp [hb, hlt]
      · simp [hb, hlt]
    · simp only [hidx, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : spkFlatIdx S ⟨x.1.1, hlt.1⟩ ⟨x.1.2, hlt.2⟩ == bStar
      · simp [hb, hlt]
      · simp [hb, hlt]
  · by_cases hidx : x.1 == (u.val, j.val) <;> simp [hlt, hidx]

/-- Exact simulation of `commonStepPrim` against `hndlKemHybridImpl` up to `maskPqspkSk`. -/
theorem commonStepPrim_sim_hndlKemHybrid_mask {ι : Type} {C : OracleSpec.{0, 0} ι}
    {S : Setup} (P : Primitives) (cImpl : QueryImpl C ProbComp)
    (kVal : Nat) (tbl : HndlTables S) (bStar : Fin S.N_spk_tot)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (hPk : ∀ b, (kemKeys b).1 = (tbl.kemKeys b).1)
    (hSkNe : ∀ b, b ≠ bStar → (kemKeys b).2 = (tbl.kemKeys b).2)
    (hSkStar : (kemKeys bStar).2 = [])
    (q : KeyIndQuery S) (st : KeyIndState S)
    (hNonInitAcc : ∀ u i b, q ≠ .initiateOPK u i b)
    (hNonInitNo : ∀ u i b, q ≠ .initiateNoOPK u i b)
    (hNonAcc : ∀ k j o h, q ≠ .acceptOPK k j o h)
    (hNonAccNo : ∀ k j l h, q ≠ .acceptNoOPK k j l h) :
    simulateQ (primBaseImpl P + cImpl) (commonStepPrim S kemKeys q (maskPqspkSk S bStar st)) =
      (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
        (hndlKemHybridImpl S P kVal tbl q).run st := by
  cases q with
  | initPrin u =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl1KeyReal, maskPqspkSk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnifTo,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        map_bind, bind_assoc, pure_bind, map_pure]
      refine bind_congr fun sec => ?_
      rw [(SimPure.primQ (C := C) P (.x25519Base sec)).1 cImpl, pure_bind, simulateQ_pure]
      rfl
    · simp
  | corruptIK u =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl, maskPqspkSk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some e => simp only [simulateQ_pure, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
  | genSPK u j =>
    dsimp only [commonStepPrim, hndlKemHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hAnyEq : (maskPqspkSk S bStar st).spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) =
        st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) :=
      any_spkBundles_maskPqspkSk bStar st.spkBundles (u.val, j.val)
    rw [hAnyEq]
    cases st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change simulateQ (primBaseImpl P + cImpl)
          (match st.principals.find? (fun (idx, _) => idx == u.val) with
           | none => pure (KeyIndResponse.noneResp, maskPqspkSk S bStar st)
           | some (_, uEntry) => _) = _
      cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp
      | some pr =>
        simp only [simulateQ_bind, simulateQ_embedUnifTo, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, map_bind, bind_assoc, pure_bind, map_pure]
        refine bind_congr fun spkSk => ?_
        rw [(SimPure.primQ (C := C) P (.x25519Base spkSk)).1 cImpl, pure_bind]
        refine bind_congr fun rSpk => ?_
        rw [(SimPure.primQ (C := C) P _).1 cImpl, pure_bind]
        refine bind_congr fun rPq => ?_
        rw [(SimPure.primQ (C := C) P _).1 cImpl, pure_bind, simulateQ_pure]
        have hPkEq := hPk (spkFlatIdx S u j)
        have hHead : ((u.val, j.val), {
              spkSk := spkSk, spkPk := P.x25519Base spkSk,
              spkSig := P.sigSign pr.2.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk,
              pqspkSk := (kemKeys (spkFlatIdx S u j)).2,
              pqspkPk := (kemKeys (spkFlatIdx S u j)).1,
              pqspkSig := P.sigSign pr.2.secIKAsign (encodeKEM (kemKeys (spkFlatIdx S u j)).1) rPq }) =
            maskSpkEntry S bStar ((u.val, j.val), {
              spkSk := spkSk, spkPk := P.x25519Base spkSk,
              spkSig := P.sigSign pr.2.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk,
              pqspkSk := (tbl.kemKeys (spkFlatIdx S u j)).2,
              pqspkPk := (tbl.kemKeys (spkFlatIdx S u j)).1,
              pqspkSig := P.sigSign pr.2.secIKAsign (encodeKEM (tbl.kemKeys (spkFlatIdx S u j)).1) rPq }) := by
          unfold maskSpkEntry
          have hlt : u.val < S.N_id ∧ j.val < S.N_recv := ⟨u.isLt, j.isLt⟩
          simp only [hlt]
          by_cases hb : spkFlatIdx S u j = bStar
          · subst hb; simp [hPkEq, hSkStar]
          · have hbeq : (spkFlatIdx S u j == bStar) = false := beq_false_of_ne hb
            simp [hbeq, hPkEq, hSkNe _ hb]
        dsimp only [PrimSimBase.evalPrim]
        simp only [maskPqspkSk, List.map_cons, hPkEq, ← hHead]
    · simp
  | genOPK u j o =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl, maskPqspkSk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnifTo,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        map_bind, bind_assoc, pure_bind, map_pure]
      refine bind_congr fun opkSk => ?_
      rw [(SimPure.primQ (C := C) P (.x25519Base opkSk)).1 cImpl, pure_bind, simulateQ_pure]
      rfl
    · simp
  | testSession sid =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hTestEq : isKeyIndSessionTestable (maskPqspkSk S bStar st) sid =
        isKeyIndSessionTestable st sid := rfl
    rw [hTestEq]
    cases isKeyIndSessionTestable st sid
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [maskPqspkSk]
      cases st.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        simp only [simulateQ_pure, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
        rfl
      | none =>
        cases st.respSessions.find? (fun r => r.sid == sid) with
        | none => simp
        | some r =>
          simp only [simulateQ_pure, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
          rfl
  | roQuery _ =>
    simp [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl, maskPqspkSk]
  | revealDhSecrets =>
    have hSpkMap : (st.spkBundles.map (maskSpkEntry S bStar)).map (fun (_, b) => b.spkSk) =
        st.spkBundles.map (fun (_, b) => b.spkSk) := by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => maskSpkEntry_spkSk S bStar x
    simp [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl, maskPqspkSk, hSpkMap]
  | revealSessionKey sid =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl, maskPqspkSk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      cases hT : e.tested
      · simp only [hT, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, map_pure]
      · simp [hT]
    | none =>
      cases st.respSessions.find? (fun r => r.sid == sid) with
      | none => simp
      | some r =>
        cases hT : r.tested
        · simp only [hT, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, map_pure]
        · simp [hT]
  | registerKey sk =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl, registerAdvKey, maskPqspkSk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (sk.length != 32)
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
      rw [(SimPure.primQ (C := C) P (.x25519Base sk)).1 cImpl, pure_bind, simulateQ_pure]
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
      rfl
    · simp
  | revealSpkSk u j =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl, maskPqspkSk]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [find_spkBundles_maskPqspkSk]
    cases st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => simp
    | some e =>
      simp only [Option.map_some, simulateQ_pure, StateT.run_bind, StateT.run_set, StateT.run_pure,
        pure_bind, map_pure, maskSpkEntry_spkSk]
      congr 2
      congr 1
      exact maskPqspkSk_revealSpkSk_comm bStar u j st.spkBundles
  | initiateOPK u i b => exact absurd rfl (hNonInitAcc u i b)
  | initiateNoOPK u i b => exact absurd rfl (hNonInitNo u i b)
  | acceptOPK k j o h => exact absurd rfl (hNonAcc k j o h)
  | acceptNoOPK k j l h => exact absurd rfl (hNonAccNo k j l h)

/-- `finishInitiateProb` commutes with `maskPqspkSk`. -/
theorem finishInitiateProb_maskPqspkSk {S : Setup} (P : Primitives) (bStar : Fin S.N_spk_tot)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (st : KeyIndState S) :
    finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal (maskPqspkSk S bStar st) =
      (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
        finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st := by
  unfold finishInitiateProb
  have hProv := checkBundleProvenance_maskPqspkSk P bStar st bundle
  simp only [maskPqspkSk] at hProv ⊢
  rw [hProv]
  simp only [map_bind]
  refine bind_congr fun drKeyRand => ?_
  cases findHonestPrincipal P st.principals bundle.ikB <;> simp

/-- `recordKeyIndResp` commutes with `maskPqspkSk`. -/
theorem recordKeyIndResp_maskPqspkSk {S : Setup} (P : Primitives) (bStar : Fin S.N_spk_tot)
    (r : KeyIndRespEntry S) (st : KeyIndState S) :
    Prod.snd <$> (recordKeyIndResp S P r).run (maskPqspkSk S bStar st) =
      maskPqspkSk S bStar <$> (Prod.snd <$> (recordKeyIndResp S P r).run st) := by
  unfold recordKeyIndResp maskPqspkSk
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases st.sessions.find? (fun s => keyIndPartner P s r) <;>
    simp [StateT.run_monadLift, monadLift_self, StateT.run_set]

/-- Equivalence between `hndlKemHybridInitiate` and `finishInitiateProb` on its tail. -/
private theorem hndlKemHybridInitiate_tail_eq {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (st : KeyIndState S) :
    (do
      let ekAPk := P.x25519Base ekASk
      let hdr : HandshakeHdr := {
        ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
        opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
      let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
      let (spkHon, opkHon, pqspkHon) :=
        checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
      let sessEntry : KeyIndInitiatorEntry S := {
        sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
        peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
        peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
        pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
        drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
      let drKeyRand ← match keyIndPartnerRandKey? P st.respSessions sessEntry with
        | some dk => pure dk
        | none    => liftM sampleDRKey96
      set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
      match findHonestPrincipal P st.principals bundle.ikB with
      | some _ => return KeyIndResponse.hdrResp hdr
      | none   => return KeyIndResponse.initUnfreshResp drKeyReal hdr :
      StateT (KeyIndState S) ProbComp KeyIndResponse).run st =
    finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st := by
  unfold finishInitiateProb
  dsimp only
  cases keyIndPartnerRandKey? P st.respSessions _ with
  | some dk =>
    simp only [StateT.run_bind, StateT.run_set, pure_bind]
    cases findHonestPrincipal P st.principals bundle.ikB <;> rfl
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      bind_assoc, pure_bind]
    refine bind_congr fun dk => ?_
    cases findHonestPrincipal P st.principals bundle.ikB <;> rfl

private theorem recordKeyIndResp_preserves_spkBundles {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) (st : KeyIndState S) {p : PUnit × KeyIndState S}
    (hp : p ∈ support ((recordKeyIndResp S P r).run st)) :
    p.2.spkBundles = st.spkBundles := by
  unfold recordKeyIndResp at hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
  cases hfr : st.sessions.find? (fun s => keyIndPartner P s r) with
  | some _ =>
    simp only [hfr, StateT.run_set, mem_support_pure_iff] at hp
    rw [hp]
  | none =>
    simp only [hfr, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨_, _, hEq⟩
    rw [hEq]

/-- Step invariant preservation for `hndlKemHybridImpl`. -/
theorem hndlKemHybridImpl_preserves_inv {S : Setup} (P : Primitives) (kVal : Nat)
    (tbl : HndlTables S) (used : ℕ) (q : KeyIndQuery S) (st : KeyIndState S)
    (hInv : KemHybInv S tbl used st) :
    ∀ p ∈ support ((hndlKemHybridImpl S P kVal tbl q).run st),
      KemHybInv S tbl (used + 1) p.2 := by
  rcases hInv with ⟨hLen, hSpk⟩
  have hMono : KemHybInv S tbl (used + 1) st := ⟨hLen.mono (Nat.le_succ used), hSpk⟩
  have hInit : ∀ (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
      (bundle : PreKeyBundleInput) (hSlot : (sendSlotIdx sid).isSome = true),
      ∀ p ∈ support ((hndlKemHybridInitiate S P kVal tbl sid u sSlot bundle).run st),
        KemHybInv S tbl (used + 1) p.2 := by
    intro sid u sSlot bundle hSlot p hp
    unfold hndlKemHybridInitiate at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hAny : st.sessions.any (fun e => e.sid == sid)
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp
      cases hPrin : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [hPrin, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
      | some uP =>
        simp only [hPrin] at hp
        cases hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
        · simp only [hKosk, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
          subst hp; exact hMono
        · simp only [hKosk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          cases hSig : (P.sigVerify (resolveSigPk P st.principals bundle.ikB)
              (encodeEC bundle.spkB) bundle.spkSig &&
              P.sigVerify (resolveSigPk P st.principals bundle.ikB)
                (encodeKEM bundle.pqspkB) bundle.pqspkSig)
          · simp only [hSig, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
            subst hp; exact hMono
          · simp only [hSig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
            have hFin : ∀ ss kemCt,
                p ∈ support (finishInitiateProb S P sid uP.2 bundle (tbl.ekSks sSlot) kemCt
                  (P.hkdfDerive96 (buildSecrets (P.x25519 uP.2.secIKA0 bundle.spkB)
                    (P.x25519 (tbl.ekSks sSlot) bundle.ikB) (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                    (bundle.opkB?.map fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk) ss)) st) →
                KemHybInv S tbl (used + 1) p.2 := by
              intro ss kemCt hp'
              refine ⟨stateLenInv_finishInitiateProb hLen hSlot hAny hp', ?_⟩
              unfold finishInitiateProb at hp'
              simp only [mem_support_bind_iff] at hp'
              rcases hp' with ⟨dk, _, hp'⟩
              cases hFp : findHonestPrincipal P st.principals bundle.ikB <;>
                (simp only [hFp, mem_support_pure_iff] at hp'; subst hp'; exact hSpk)
            cases hHon : findHonestBundleIdx S st.spkBundles bundle.pqspkB with
            | some bIdx =>
              simp only [hHon] at hp
              cases hEnc : P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S bIdx sSlot)) with
              | none =>
                simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
              | some res =>
                simp only [hEnc] at hp
                change p ∈ support ((do
                  let ekAPk := P.x25519Base (tbl.ekSks sSlot)
                  let hdr : HandshakeHdr := {
                    ikAPk := uP.2.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
                    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := res.2 }
                  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
                  let (spkHon, opkHon, pqspkHon) :=
                    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
                  let sessEntry : KeyIndInitiatorEntry S := {
                    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
                    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                    peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
                    pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
                    drKeyReal := P.hkdfDerive96 (buildSecrets (P.x25519 uP.2.secIKA0 bundle.spkB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.ikB) (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                      (bundle.opkB?.map fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk)
                      (if (pairFlatIdx S bIdx sSlot).val < kVal then tbl.randSs (pairFlatIdx S bIdx sSlot) else res.1)),
                    drKeyRand := P.hkdfDerive96 (buildSecrets (P.x25519 uP.2.secIKA0 bundle.spkB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.ikB) (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                      (bundle.opkB?.map fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk)
                      (if (pairFlatIdx S bIdx sSlot).val < kVal then tbl.randSs (pairFlatIdx S bIdx sSlot) else res.1)),
                    hdr := hdr, tested := false }
                  let drKeyRand ← match keyIndPartnerRandKey? P st.respSessions sessEntry with
                    | some dk => pure dk
                    | none    => liftM sampleDRKey96
                  set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
                  match findHonestPrincipal P st.principals bundle.ikB with
                  | some _ => return KeyIndResponse.hdrResp hdr
                  | none   => return KeyIndResponse.initUnfreshResp sessEntry.drKeyReal hdr :
                  StateT (KeyIndState S) ProbComp KeyIndResponse).run st) at hp
                rw [hndlKemHybridInitiate_tail_eq] at hp
                exact hFin _ _ hp
            | none =>
              simp only [hHon, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                bind_assoc, pure_bind, mem_support_bind_iff] at hp
              rcases hp with ⟨coins, _, hp⟩
              cases hEnc : P.kemEncaps bundle.pqspkB coins with
              | none =>
                simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hp
                subst hp; exact hMono
              | some res =>
                simp only [hEnc] at hp
                change p ∈ support ((do
                  let ekAPk := P.x25519Base (tbl.ekSks sSlot)
                  let hdr : HandshakeHdr := {
                    ikAPk := uP.2.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
                    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := res.2 }
                  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
                  let (spkHon, opkHon, pqspkHon) :=
                    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
                  let sessEntry : KeyIndInitiatorEntry S := {
                    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
                    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                    peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
                    pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
                    drKeyReal := P.hkdfDerive96 (buildSecrets (P.x25519 uP.2.secIKA0 bundle.spkB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.ikB) (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                      (bundle.opkB?.map fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk) res.1),
                    drKeyRand := P.hkdfDerive96 (buildSecrets (P.x25519 uP.2.secIKA0 bundle.spkB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.ikB) (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                      (bundle.opkB?.map fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk) res.1),
                    hdr := hdr, tested := false }
                  let drKeyRand ← match keyIndPartnerRandKey? P st.respSessions sessEntry with
                    | some dk => pure dk
                    | none    => liftM sampleDRKey96
                  set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
                  match findHonestPrincipal P st.principals bundle.ikB with
                  | some _ => return KeyIndResponse.hdrResp hdr
                  | none   => return KeyIndResponse.initUnfreshResp sessEntry.drKeyReal hdr :
                  StateT (KeyIndState S) ProbComp KeyIndResponse).run st) at hp
                rw [hndlKemHybridInitiate_tail_eq] at hp
                exact hFin _ _ hp
    · simp only [hAny, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
  cases q with
  | initiateOPK u i bundle =>
    intro p hp
    dsimp only [hndlKemHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hOpk : bundle.opkB?.isNone
    · simp only [hOpk, Bool.false_eq_true, ↓reduceIte] at hp
      exact hInit (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle (by simp [sendSlotIdx]) p hp
    · simp only [hOpk, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
  | initiateNoOPK u i bundle =>
    intro p hp
    dsimp only [hndlKemHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hOpk : bundle.opkB?.isSome
    · simp only [hOpk, Bool.false_eq_true, ↓reduceIte] at hp
      exact hInit (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle (by simp [sendSlotIdx]) p hp
    · simp only [hOpk, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
  | acceptOPK kB j o hdr =>
    intro p hp
    dsimp only [hndlKemHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp with hHdr hUsed hKosk
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
    · cases hP : st.principals.find? (fun (idx, _) => idx == kB.val) with
        | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
        | some kP =>
          simp only [hP] at hp
          cases hB : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
          | none => simp only [hB, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
          | some bP =>
            simp only [hB] at hp
            cases hO : st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
            | none => simp only [hO, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
            | some oP =>
              simp only [hO] at hp
              cases hCons : oP.2.consumed
              · simp only [hCons, Bool.false_eq_true, ↓reduceIte] at hp
                split_ifs at hp with hPre
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp
                  subst hp; exact hMono
                · have hTail : ∀ ss,
                      p ∈ support ((do
                        let dh1 := P.x25519 bP.2.spkSk hdr.ikAPk
                        let dh2 := P.x25519 kP.2.secIKA0 hdr.ekAPk
                        let dh3 := P.x25519 bP.2.spkSk hdr.ekAPk
                        let dh4 := P.x25519 oP.2.opkSk hdr.ekAPk
                        let drKey := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 (some dh4) ss)
                        let opkEntries' := st.opkEntries.map (fun (idx, e) =>
                          if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true })
                          else (idx, e))
                        let st1 : KeyIndState S := {
                          st with
                          opkEntries := opkEntries'
                          usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK
                          seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                            kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                        set st1
                        let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
                        recordKeyIndResp S P {
                          sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                          opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                          senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
                        match findHonestPrincipal P st.principals hdr.ikAPk with
                        | some _ => return KeyIndResponse.acceptFreshResp
                        | none   => return KeyIndResponse.drKeyResp drKey :
                        StateT (KeyIndState S) ProbComp KeyIndResponse).run st) →
                      KemHybInv S tbl (used + 1) p.2 := by
                    intro ss hp'
                    simp only [StateT.run_bind, StateT.run_set, pure_bind, mem_support_bind_iff] at hp'
                    rcases hp' with ⟨⟨_, st2⟩, hRec, hp'⟩
                    have hNotUsed : st.usedRecvOPK.contains (kB.val, j.val, o.val) = false :=
                      Bool.eq_false_iff.mpr hUsed
                    have hLen2 := stateLenInv_acceptOPK_tail kB j o _ _ rfl hLen hNotUsed (st' := st2)
                      (by rw [map_eq_bind_pure_comp, mem_support_bind_iff]
                          exact ⟨((), st2), hRec, by simp⟩)
                    have hSpk2 : st2.spkBundles = st.spkBundles :=
                      recordKeyIndResp_preserves_spkBundles P _ _ hRec
                    cases hFp : findHonestPrincipal P st.principals hdr.ikAPk <;>
                      (simp only [hFp, StateT.run_pure, mem_support_pure_iff] at hp'; subst hp';
                       exact ⟨hLen2, fun x hx => hSpk x (hSpk2 ▸ hx)⟩)
                  cases hSlot : findHonestCtSlotBelow S P tbl kVal (spkFlatIdx S kB j) hdr.kemCt with
                  | some s =>
                    simp only [hSlot] at hp
                    exact hTail _ hp
                  | none =>
                    simp only [hSlot] at hp
                    cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                    | none => simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
                    | some ss =>
                      simp only [hDec] at hp
                      exact hTail ss hp
              · simp only [hCons, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
                subst hp; exact hMono
  | acceptNoOPK kB j l hdr =>
    intro p hp
    dsimp only [hndlKemHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp with hHdr hUsed hKosk
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
    · cases hP : st.principals.find? (fun (idx, _) => idx == kB.val) with
        | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
        | some kP =>
          simp only [hP] at hp
          cases hB : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
          | none => simp only [hB, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
          | some bP =>
            simp only [hB] at hp
            split_ifs at hp with hPre
            · simp only [StateT.run_pure, mem_support_pure_iff] at hp
              subst hp; exact hMono
            · have hTail : ∀ ss,
                  p ∈ support ((do
                    let dh1 := P.x25519 bP.2.spkSk hdr.ikAPk
                    let dh2 := P.x25519 kP.2.secIKA0 hdr.ekAPk
                    let dh3 := P.x25519 bP.2.spkSk hdr.ekAPk
                    let drKey := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 none ss)
                    let st1 : KeyIndState S := {
                      st with
                      usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK
                      seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                        kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                    set st1
                    let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
                    recordKeyIndResp S P {
                      sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                      opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
                    match findHonestPrincipal P st.principals hdr.ikAPk with
                    | some _ => return KeyIndResponse.acceptFreshResp
                    | none   => return KeyIndResponse.drKeyResp drKey :
                    StateT (KeyIndState S) ProbComp KeyIndResponse).run st) →
                  KemHybInv S tbl (used + 1) p.2 := by
                intro ss hp'
                simp only [StateT.run_bind, StateT.run_set, pure_bind, mem_support_bind_iff] at hp'
                rcases hp' with ⟨⟨_, st2⟩, hRec, hp'⟩
                have hNotUsed : st.usedRecvNoOPK.contains (kB.val, j.val, l.val) = false :=
                  Bool.eq_false_iff.mpr hUsed
                have hLen2 := stateLenInv_acceptNoOPK_tail kB j l _ _ rfl hLen hNotUsed (st' := st2)
                  (by rw [map_eq_bind_pure_comp, mem_support_bind_iff]
                      exact ⟨((), st2), hRec, by simp⟩)
                have hSpk2 : st2.spkBundles = st.spkBundles :=
                  recordKeyIndResp_preserves_spkBundles P _ _ hRec
                cases hFp : findHonestPrincipal P st.principals hdr.ikAPk <;>
                  (simp only [hFp, StateT.run_pure, mem_support_pure_iff] at hp'; subst hp';
                   exact ⟨hLen2, fun x hx => hSpk x (hSpk2 ▸ hx)⟩)
              cases hSlot : findHonestCtSlotBelow S P tbl kVal (spkFlatIdx S kB j) hdr.kemCt with
              | some s =>
                simp only [hSlot] at hp
                exact hTail _ hp
              | none =>
                simp only [hSlot] at hp
                cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                | none => simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
                | some ss =>
                  simp only [hDec] at hp
                  exact hTail ss hp
  | genSPK u j =>
    intro p hp
    dsimp only [hndlKemHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hAny : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp
      cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [hFind, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
      | some pr =>
        simp only [hFind, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, pure_bind, mem_support_bind_iff,
          mem_support_pure_iff] at hp
        rcases hp with ⟨spkSk, _, rSpk, _, rPq, _, rfl⟩
        refine ⟨?_, ?_⟩
        · refine { hLen.mono (Nat.le_succ used) with
            spks_lt := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨u.isLt, j.isLt⟩
              · exact hLen.spks_lt x hx
            spks_nd := ?_ }
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hMem => ?_, hLen.spks_nd⟩
          rcases List.mem_map.mp hMem with ⟨e, he, heEq⟩
          have hT : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) = true :=
            List.any_eq_true.mpr ⟨e, he, by simp [heEq]⟩
          rw [hAny] at hT; exact Bool.false_ne_true hT
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨u.isLt, j.isLt, rfl, rfl⟩
          · exact hSpk x hx
    · simp only [hAny, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
  | revealSpkSk u j =>
    intro p hp
    dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hf : st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => simp only [hf, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hMono
    | some bE =>
      simp only [hf, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp
      subst hp
      have hFst : (st.spkBundles.map (fun (idx, b) =>
          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))).map Prod.fst =
          st.spkBundles.map Prod.fst := by
        rw [List.map_map]; refine List.map_congr_left fun x _ => ?_
        dsimp only [Function.comp_def]; split_ifs <;> rfl
      refine ⟨{ hLen.mono (Nat.le_succ used) with
          spks_lt := fun x hx => by
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            split_ifs <;> exact hLen.spks_lt y hy
          spks_nd := hFst ▸ hLen.spks_nd }, ?_⟩
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      split_ifs <;> exact hSpk y hy
  | initPrin u =>
    intro p hp
    have hEqSpk : (hndlKemHybridImpl S P kVal tbl (.initPrin u)).run st =
        simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.initPrin u) st) ∧
        ∀ r ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.initPrin u) st)),
          r.2.spkBundles = st.spkBundles := by
      constructor
      · dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl1KeyReal, commonStepPrim]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases hAny : st.principals.any (fun (idx, _) => idx == u.val)
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
            simulateQ_bind, simulateQ_embedUnifTo]
          refine bind_congr fun sec => ?_
          rw [(SimPure.primQ (C := fun (_ : Unit) => Unit) P (.x25519Base sec)).1 dummyUnitImpl,
            pure_bind, simulateQ_pure]
          rfl
        · simp
      · intro r hr
        dsimp only [commonStepPrim] at hr
        cases hAny : st.principals.any (fun (idx, _) => idx == u.val)
        · simp only [hAny, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            simulateQ_embedUnifTo, mem_support_bind_iff] at hr
          rcases hr with ⟨_, _, _, _, hr⟩
          simp only [simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl
        · simp only [hAny, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl
    rw [hEqSpk.1] at hp
    refine ⟨stateLenInv_commonStep hLen (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp, ?_⟩
    have hSpkEq := hEqSpk.2 p hp
    intro x hx; exact hSpk x (hSpkEq ▸ hx)
  | corruptIK u =>
    intro p hp
    have hEqSpk : (hndlKemHybridImpl S P kVal tbl (.corruptIK u)).run st =
        simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.corruptIK u) st) ∧
        ∀ r ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.corruptIK u) st)),
          r.2.spkBundles = st.spkBundles := by
      constructor
      · dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl, commonStepPrim]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases st.principals.find? (fun (idx, _) => idx == u.val) <;> simp
      · intro r hr
        dsimp only [commonStepPrim] at hr
        cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) <;>
          (simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl)
    rw [hEqSpk.1] at hp
    refine ⟨stateLenInv_commonStep hLen (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp, ?_⟩
    have hSpkEq := hEqSpk.2 p hp
    intro x hx; exact hSpk x (hSpkEq ▸ hx)
  | genOPK u j o =>
    intro p hp
    have hEqSpk : (hndlKemHybridImpl S P kVal tbl (.genOPK u j o)).run st =
        simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.genOPK u j o) st) ∧
        ∀ r ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.genOPK u j o) st)),
          r.2.spkBundles = st.spkBundles := by
      constructor
      · dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl, commonStepPrim]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases hAny : st.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val))
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
            simulateQ_bind, simulateQ_embedUnifTo]
          refine bind_congr fun sk => ?_
          rw [(SimPure.primQ (C := fun (_ : Unit) => Unit) P (.x25519Base sk)).1 dummyUnitImpl,
            pure_bind, simulateQ_pure]
          rfl
        · simp
      · intro r hr
        dsimp only [commonStepPrim] at hr
        cases hAny : st.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val))
        · simp only [hAny, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            simulateQ_embedUnifTo, mem_support_bind_iff] at hr
          rcases hr with ⟨_, _, _, _, hr⟩
          simp only [simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl
        · simp only [hAny, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl
    rw [hEqSpk.1] at hp
    refine ⟨stateLenInv_commonStep hLen (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp, ?_⟩
    have hSpkEq := hEqSpk.2 p hp
    intro x hx; exact hSpk x (hSpkEq ▸ hx)
  | testSession sid =>
    intro p hp
    have hEqSpk : (hndlKemHybridImpl S P kVal tbl (.testSession sid)).run st =
        simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.testSession sid) st) ∧
        ∀ r ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.testSession sid) st)),
          r.2.spkBundles = st.spkBundles := by
      constructor
      · dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl, commonStepPrim]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases hT : isKeyIndSessionTestable st sid
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases st.sessions.find? (fun e => e.sid == sid) with
          | some _ => simp
          | none => cases st.respSessions.find? (fun r => r.sid == sid) <;> simp
      · intro r hr
        dsimp only [commonStepPrim] at hr
        cases hT : isKeyIndSessionTestable st sid
        · simp only [hT, Bool.not_false, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hr
          subst hr; rfl
        · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
          cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
          | some _ => simp only [hf1, simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl
          | none =>
            simp only [hf1] at hr
            cases hf2 : st.respSessions.find? (fun r => r.sid == sid) <;>
              (simp only [hf2, simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl)
    rw [hEqSpk.1] at hp
    refine ⟨stateLenInv_commonStep hLen (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp, ?_⟩
    have hSpkEq := hEqSpk.2 p hp
    intro x hx; exact hSpk x (hSpkEq ▸ hx)
  | roQuery secrets =>
    intro p hp
    simp only [hndlKemHybridImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind, Bool.not_false, ↓reduceIte, mem_support_pure_iff] at hp
    subst hp; exact hMono
  | revealDhSecrets =>
    intro p hp
    simp only [hndlKemHybridImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff] at hp
    subst hp; exact hMono
  | revealSessionKey sid =>
    intro p hp
    have hEqSpk : (hndlKemHybridImpl S P kVal tbl (.revealSessionKey sid)).run st =
        simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.revealSessionKey sid) st) ∧
        ∀ r ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.revealSessionKey sid) st)),
          r.2.spkBundles = st.spkBundles := by
      constructor
      · dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl, commonStepPrim]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases st.sessions.find? (fun e => e.sid == sid) with
        | some e => cases hT : e.tested <;> simp [hT, StateT.run_set, StateT.run_pure, StateT.run_map]
        | none =>
          cases st.respSessions.find? (fun r => r.sid == sid) with
          | none => simp
          | some r => cases hT : r.tested <;> simp [hT, StateT.run_set, StateT.run_pure, StateT.run_map]
      · intro r hr
        dsimp only [commonStepPrim] at hr
        cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
        | some e =>
          simp only [hf1] at hr
          cases ht : e.tested <;>
            (simp only [ht, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hr;
             subst hr; rfl)
        | none =>
          simp only [hf1] at hr
          cases hf2 : st.respSessions.find? (fun r => r.sid == sid) with
          | none => simp only [hf2, simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl
          | some e =>
            simp only [hf2] at hr
            cases ht : e.tested <;>
              (simp only [ht, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hr;
               subst hr; rfl)
    rw [hEqSpk.1] at hp
    refine ⟨stateLenInv_commonStep hLen (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp, ?_⟩
    have hSpkEq := hEqSpk.2 p hp
    intro x hx; exact hSpk x (hSpkEq ▸ hx)
  | registerKey sk =>
    intro p hp
    have hEqSpk : (hndlKemHybridImpl S P kVal tbl (.registerKey sk)).run st =
        simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.registerKey sk) st) ∧
        ∀ r ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
          (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys (.registerKey sk) st)),
          r.2.spkBundles = st.spkBundles := by
      constructor
      · dsimp only [hndlKemHybridImpl, pqxdhKeyIndImpl, registerAdvKey, commonStepPrim]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases hLen : (sk.length != 32)
        · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
          rw [(SimPure.primQ (C := fun (_ : Unit) => Unit) P (.x25519Base sk)).1 dummyUnitImpl,
            pure_bind, simulateQ_pure]
          rfl
        · simp
      · intro r hr
        dsimp only [commonStepPrim] at hr
        cases hLen : (sk.length != 32)
        · simp only [hLen, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            mem_support_bind_iff] at hr
          rcases hr with ⟨_, _, hr⟩
          simp only [simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl
        · simp only [hLen, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hr; subst hr; rfl
    rw [hEqSpk.1] at hp
    refine ⟨stateLenInv_commonStep hLen (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hp, ?_⟩
    have hSpkEq := hEqSpk.2 p hp
    intro x hx; exact hSpk x (hSpkEq ▸ hx)

private theorem finishInitiateProb_eq_stateT_match {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (st : KeyIndState S) :
    finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st =
      (let ekAPk := P.x25519Base ekASk
       let hdr : HandshakeHdr := {
         ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
         opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
       let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
       let (spkHon, opkHon, pqspkHon) :=
         checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
       let sessEntry : KeyIndInitiatorEntry S := {
         sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
         peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
         peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
         pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
         drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
       (match keyIndPartnerRandKey? P st.respSessions sessEntry with
        | some drKeyRand => do
          set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
          match findHonestPrincipal P st.principals bundle.ikB with
          | some _ => pure (KeyIndResponse.hdrResp hdr)
          | none   => pure (KeyIndResponse.initUnfreshResp drKeyReal hdr)
        | none => do
          let drKeyRand ← liftM sampleDRKey96
          set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
          match findHonestPrincipal P st.principals bundle.ikB with
          | some _ => pure (KeyIndResponse.hdrResp hdr)
          | none   => pure (KeyIndResponse.initUnfreshResp drKeyReal hdr) :
        StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
  unfold finishInitiateProb
  dsimp only
  cases keyIndPartnerRandKey? P st.respSessions _ with
  | some dk =>
    simp only [StateT.run_bind, StateT.run_set, pure_bind]
    cases findHonestPrincipal P st.principals bundle.ikB <;> rfl
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      bind_assoc, pure_bind]
    refine bind_congr fun dk => ?_
    cases findHonestPrincipal P st.principals bundle.ikB <;> rfl

set_option maxHeartbeats 600000 in
/-- Step simulation of `kemCcaInitStepPrim` against `hndlKemHybridInitiate` (parametrized by
`bChal : Bool`, targeting hybrid `k.val` when `bChal = true` and `k.val + 1` when `bChal = false`). -/
private theorem kemCcaInitStepPrim_sim_mask {S : Setup} (P : Primitives)
    (b : QueryBudget) (tbl : HndlTables S) (k : Fin (S.N_spk_tot * S.N_send_tot))
    (bChal : Bool) (ss0 ctStar : Bytes)
    (hEncStar : kemEncAt P tbl (pairUnflat S k).1 (pairUnflat S k).2 = some (ss0, ctStar))
    (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s))
    (hEncNe : ∀ idx : Fin (S.N_spk_tot * S.N_send_tot), idx ≠ k →
      kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2)
    (hEncEq : kemEncs k = some (if bChal then ss0 else tbl.randSs k, ctStar))
    (decImpl : QueryImpl kemCcaSpec ProbComp)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput)
    (used : ℕ) (hUsed : used ≤ b.q_total) (st : KeyIndState S) (hInv : KemHybInv S tbl used st) :
    simulateQ (primBaseImpl P + decImpl)
      (kemCcaInitStepPrim S b tbl.ekSks ekPks kemEncs tbl.randSs k.val sid u sSlot bundle
        (maskPqspkSk S (pairUnflat S k).1 st)) =
      (fun p => (p.1, maskPqspkSk S (pairUnflat S k).1 p.2)) <$>
        (hndlKemHybridInitiate S P (if bChal then k.val else k.val + 1) tbl sid u sSlot bundle).run st := by
  let bStar := (pairUnflat S k).1
  have hLenM : StateLenInv S used (maskPqspkSk S bStar st) := maskPqspkSk_stateLenInv bStar hInv.1
  have hLenA : (maskPqspkSk S bStar st).advKeys.length ≤ b.q_total :=
    hLenM.adv_len.trans hUsed
  unfold kemCcaInitStepPrim hndlKemHybridInitiate
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  change simulateQ (primBaseImpl P + decImpl)
      (if st.sessions.any (fun e => e.sid == sid) then pure (KeyIndResponse.noneResp, maskPqspkSk S bStar st) else _) = _
  cases hAny : st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [maskPqspkSk]
    cases hPrin : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some uP =>
      simp only [simulateQ_bind]
      have hSpkTake : (st.spkBundles.map (maskSpkEntry S bStar)).length ≤ S.N_spk_tot := by
        simpa [maskPqspkSk] using hLenM.spks_len
      rw [List.take_of_length_le hInv.1.prins_len, List.take_of_length_le hSpkTake,
        List.take_of_length_le hInv.1.opks_len, List.take_of_length_le (hInv.1.adv_len.trans hUsed)]
      rw [(koskBundleOkPrim_simPure P _ _ _ _ bundle).1 decImpl, pure_bind]
      have hKoskEq : koskBundleOk P st.principals (st.spkBundles.map (maskSpkEntry S bStar))
          st.opkEntries st.advKeys bundle =
          koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle :=
        koskBundleOk_maskPqspkSk P bStar st bundle
      rw [hKoskEq]
      cases hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
        rw [(resolveSigPkPrim_simPure P _ bundle.ikB).1 decImpl, pure_bind,
          (SimPure.primQ P _).1 decImpl, pure_bind,
          (SimPure.primQ P _).1 decImpl, pure_bind]
        dsimp only [evalPrim]
        by_cases hSig : (P.sigVerify (resolveSigPk P st.principals bundle.ikB)
            (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB)
              (encodeKEM bundle.pqspkB) bundle.pqspkSig) = false
        · simp [hSig]
        · have hSigT : (P.sigVerify (resolveSigPk P st.principals bundle.ikB)
              (encodeEC bundle.spkB) bundle.spkSig &&
              P.sigVerify (resolveSigPk P st.principals bundle.ikB)
                (encodeKEM bundle.pqspkB) bundle.pqspkSig) = true :=
            Bool.eq_true_of_not_eq_false hSig
          simp only [hSigT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
          rw [findHonestBundleIdx_maskPqspkSk]
          have hTailSim : ∀ ss kemCt,
              simulateQ (primBaseImpl P + decImpl)
                (primChalQ (C := kemCcaSpec) (.x25519 uP.2.secIKA0 bundle.spkB) >>= fun dh1 =>
                 primChalQ (.x25519 (tbl.ekSks sSlot) bundle.ikB) >>= fun dh2 =>
                 primChalQ (.x25519 (tbl.ekSks sSlot) bundle.spkB) >>= fun dh3 =>
                 (match bundle.opkB? with
                  | none => pure none
                  | some (_, opkPk) => primChalQ (.x25519 (tbl.ekSks sSlot) opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
                 primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)) >>= fun drKeyReal =>
                 finishInitiatePrim S sid uP.2 bundle (tbl.ekSks sSlot) (ekPks sSlot) kemCt drKeyReal
                   (maskPqspkSk S bStar st)) =
              (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
                finishInitiateProb S P sid uP.2 bundle (tbl.ekSks sSlot) kemCt
                  (P.hkdfDerive96 (buildSecrets (P.x25519 uP.2.secIKA0 bundle.spkB)
                    (P.x25519 (tbl.ekSks sSlot) bundle.ikB) (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                    (bundle.opkB?.map fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk) ss)) st := by
            intro ss kemCt
            rw [simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
              simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
              simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind]
            have hDh4 : simulateQ (primBaseImpl P + decImpl)
                (match bundle.opkB? with
                 | none => pure (none : Option Bytes)
                 | some (_, opkPk) => primChalQ (C := kemCcaSpec) (.x25519 (tbl.ekSks sSlot) opkPk) >>=
                   fun dh4 => pure (some dh4)) =
                pure (bundle.opkB?.map fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk) := by
              cases bundle.opkB? with
              | none => simp
              | some p =>
                rw [simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind, simulateQ_pure]
                rfl
            rw [simulateQ_bind, hDh4, pure_bind,
              simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind]
            rw [(finishInitiatePrim_simProb P sid uP.2 bundle (tbl.ekSks sSlot) (ekPks sSlot)
              kemCt (hEk sSlot) _ (maskPqspkSk S bStar st) hLenM).1 decImpl]
            exact finishInitiateProb_maskPqspkSk P bStar sid uP.2 bundle (tbl.ekSks sSlot) kemCt _ st
          cases hHon : findHonestBundleIdx S st.spkBundles bundle.pqspkB with
          | none =>
            dsimp only
            simp only [simulateQ_bind, simulateQ_embedUnifTo, StateT.run_bind,
              StateT.run_monadLift, monadLift_self, map_bind, bind_assoc]
            refine bind_congr fun coins => ?_
            rw [(SimPure.primQ (C := kemCcaSpec) P (.kemEncaps bundle.pqspkB coins)).1 decImpl,
              pure_bind]
            dsimp only [evalPrim]
            cases hEnc : P.kemEncaps bundle.pqspkB coins with
            | none => simp [hEnc]
            | some res =>
              rcases res with ⟨ss0, ct⟩
              simp only [hEnc, pure_bind]
              exact (hTailSim ss0 ct).trans (congrArg _ (finishInitiateProb_eq_stateT_match P sid uP.2 bundle (tbl.ekSks sSlot) ct _ st))
          | some bIdx =>
            dsimp only
            have hBundlePk : bundle.pqspkB = (tbl.kemKeys bIdx).1 := by
              unfold findHonestBundleIdx at hHon
              cases hFindB : st.spkBundles.find? (fun (_, b) => b.pqspkPk == bundle.pqspkB) with
              | none => simp [hFindB] at hHon
              | some x =>
                simp only [hFindB] at hHon
                have hMem := List.mem_of_find?_eq_some hFindB
                have hPred := List.find?_some hFindB
                have hPkEq : x.2.pqspkPk = bundle.pqspkB := beq_iff_eq.mp hPred
                obtain ⟨hu, hj, hTablePk, _⟩ := hInv.2 x hMem
                have hlt : x.1.1 < S.N_id ∧ x.1.2 < S.N_recv := ⟨hu, hj⟩
                split_ifs at hHon with h
                · injection hHon with hHon
                  rw [← hPkEq, hTablePk, hHon]
                · exact absurd hlt h
            let idx := pairFlatIdx S bIdx sSlot
            have hEncReal : P.kemEncaps bundle.pqspkB (tbl.kemCoins idx) =
                kemEncAt P tbl bIdx sSlot := by
              unfold kemEncAt; rw [hBundlePk]
            rw [hEncReal]
            by_cases hIdx : idx = k
            · have hPair : bIdx = (pairUnflat S k).1 ∧ sSlot = (pairUnflat S k).2 := by
                have h1 : pairUnflat S idx = pairUnflat S k := congrArg (pairUnflat S) hIdx
                rw [pairUnflat_pairFlatIdx] at h1
                exact Prod.ext_iff.mp h1
              have hAt : kemEncAt P tbl bIdx sSlot = some (ss0, ctStar) := by
                rw [hPair.1, hPair.2]; exact hEncStar
              have hRedEnc : kemEncs idx = some (if bChal then ss0 else tbl.randSs k, ctStar) := by
                rw [hIdx]; exact hEncEq
              rw [hRedEnc, hAt]
              have hLtFalse : ¬ (pairFlatIdx S bIdx sSlot).val < k.val := by
                change ¬ idx.val < k.val; rw [hIdx]; omega
              cases bChal
              · have hLtTrue : (pairFlatIdx S bIdx sSlot).val < k.val + 1 := by
                  change idx.val < k.val + 1; rw [hIdx]; omega
                simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, pure_bind,
                  hLtFalse, hLtTrue]
                have hRandEq : tbl.randSs (pairFlatIdx S bIdx sSlot) = tbl.randSs k :=
                  congrArg tbl.randSs hIdx
                rw [hRandEq]
                exact (hTailSim (tbl.randSs k) ctStar).trans (congrArg _ (finishInitiateProb_eq_stateT_match P sid uP.2 bundle (tbl.ekSks sSlot) ctStar _ st))
              · simp only [↓reduceIte, simulateQ_pure, pure_bind, hLtFalse]
                exact (hTailSim ss0 ctStar).trans (congrArg _ (finishInitiateProb_eq_stateT_match P sid uP.2 bundle (tbl.ekSks sSlot) ctStar _ st))
            · have hRedEnc : kemEncs idx = kemEncAt P tbl bIdx sSlot := by
                have h1 := hEncNe idx hIdx
                rwa [pairUnflat_pairFlatIdx] at h1
              rw [hRedEnc]
              cases hAt : kemEncAt P tbl bIdx sSlot with
              | none => simp
              | some res =>
                simp only [simulateQ_pure, pure_bind]
                have hNeVal : idx.val ≠ k.val := fun hv => hIdx (Fin.ext hv)
                have hIff : (idx.val < (if bChal then k.val else k.val + 1)) ↔ (idx.val < k.val) := by
                  cases bChal
                  · simp; omega
                  · simp
                have hSsEq : (if idx.val < k.val then tbl.randSs idx else res.1) =
                    (if idx.val < (if bChal then k.val else k.val + 1) then tbl.randSs idx else res.1) := by
                  by_cases hlt : idx.val < k.val
                  · simp [hlt, hIff.mpr hlt]
                  · simp [hlt, mt hIff.mp hlt]
                rw [hSsEq]
                exact (hTailSim _ res.2).trans (congrArg _ (finishInitiateProb_eq_stateT_match P sid uP.2 bundle (tbl.ekSks sSlot) res.2 _ st))
  · simp [StateT.run_pure]; rfl

/-- Shared decapsulation-branch match for `acceptOPK` / `acceptNoOPK` in `hndlKemCcaRed`. -/
private theorem kemCcaAccept_ss_match {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) (bChal : Bool)
    (ss0 ctStar : Bytes)
    (hNoCt : hasCtCollision P tbl = false)
    (hEncStar : kemEncAt P tbl (pairUnflat S k).1 (pairUnflat S k).2 = some (ss0, ctStar))
    (hDecStar : bChal = true → P.kemDecaps (tbl.kemKeys (pairUnflat S k).1).2 ctStar = some ss0)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hCt : ∀ b s, (kemEncs (pairFlatIdx S b s)).map Prod.snd = kemCtAt P tbl b s)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (bEntry : SpkBundleEntry)
    (hBEntrySk : bEntry.pqspkSk = (tbl.kemKeys (spkFlatIdx S kB j)).2)
    (hdr : HandshakeHdr) (hCtLen : hdr.kemCt.length = kyberCtLen) :
    let bStar := (pairUnflat S k).1
    let skStar := (tbl.kemKeys bStar).2
    let ssStar := if bChal then ss0 else tbl.randSs k
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)
    let bEntryRed := (maskSpkEntry S bStar ((kB.val, j.val), bEntry)).2
    simulateQ (primBaseImpl P + decImpl)
      (match findHonestCtSlotBelowPrecomp S kemEncs k.val (spkFlatIdx S kB j) hdr.kemCt with
       | some s => pure (some (tbl.randSs (pairFlatIdx S (spkFlatIdx S kB j) s)))
       | none =>
         if spkFlatIdx S kB j == bStar && hdr.kemCt == ctStar then pure (some ssStar)
         else if spkFlatIdx S kB j == bStar then chalQ (C := kemCcaSpec) (.decaps hdr.kemCt)
         else primChalQ (.kemDecaps bEntryRed.pqspkSk hdr.kemCt)) =
    pure (match findHonestCtSlotBelow S P tbl (if bChal then k.val else k.val + 1)
            (spkFlatIdx S kB j) hdr.kemCt with
          | some s => some (tbl.randSs (pairFlatIdx S (spkFlatIdx S kB j) s))
          | none   => P.kemDecaps bEntry.pqspkSk hdr.kemCt) := by
  intro bStar skStar ssStar decImpl bEntryRed
  rw [findHonestCtSlotBelowPrecomp_eq P tbl kemEncs hCt]
  have hCtStarAt : kemCtAt P tbl bStar (pairUnflat S k).2 = some ctStar := by
    unfold kemCtAt; rw [hEncStar]; rfl
  have hkVal : (pairFlatIdx S bStar (pairUnflat S k).2).val = k.val :=
    congrArg Fin.val (pairFlatIdx_pairUnflat S k)
  by_cases hb : spkFlatIdx S kB j = bStar
  · by_cases hct : hdr.kemCt = ctStar
    · have hLtNone : findHonestCtSlotBelow S P tbl k.val (spkFlatIdx S kB j) hdr.kemCt = none := by
        rw [hb, hct, ← hkVal]
        exact findHonestCtSlotBelow_lt_of_kemCtAt hNoCt hCtStarAt
      rw [hLtNone]
      have hBeq : (spkFlatIdx S kB j == bStar && hdr.kemCt == ctStar) = true := by
        simp [hb, hct]
      simp only [hBeq, ↓reduceIte, simulateQ_pure]
      cases bChal
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hSuccSome : findHonestCtSlotBelow S P tbl (k.val + 1) (spkFlatIdx S kB j) hdr.kemCt =
            some (pairUnflat S k).2 := by
          rw [hb, hct, ← hkVal]
          exact findHonestCtSlotBelow_succ_of_kemCtAt hNoCt hCtStarAt
        rw [hSuccSome]
        dsimp only [ssStar]
        simp only [Bool.false_eq_true, ↓reduceIte, hb]
        rw [pairFlatIdx_pairUnflat]
      · simp only [↓reduceIte, hLtNone]
        have hDec := hDecStar rfl
        rw [hBEntrySk, hb, hct, hDec]
        rfl
    · have hSlotEq : findHonestCtSlotBelow S P tbl (if bChal then k.val else k.val + 1)
          (spkFlatIdx S kB j) hdr.kemCt =
          findHonestCtSlotBelow S P tbl k.val (spkFlatIdx S kB j) hdr.kemCt := by
        cases bChal
        · simp only [Bool.false_eq_true, ↓reduceIte, hb, ← hkVal]
          exact findHonestCtSlotBelow_succ_of_ne_ct hCtStarAt hct
        · rfl
      rw [hSlotEq]
      cases findHonestCtSlotBelow S P tbl k.val (spkFlatIdx S kB j) hdr.kemCt with
      | some s => simp
      | none =>
        have hBeq1 : (spkFlatIdx S kB j == bStar && hdr.kemCt == ctStar) = false := by
          simp [hb, beq_false_of_ne hct]
        have hBeq2 : (spkFlatIdx S kB j == bStar) = true := by simp [hb]
        dsimp only
        simp only [hBeq1, Bool.false_eq_true, ↓reduceIte]
        simp only [hBeq2, ↓reduceIte]
        rw [simulateQ_chalQ P decImpl (.decaps hdr.kemCt)]
        dsimp only [decImpl]
        have hCond : (hdr.kemCt == ctStar || hdr.kemCt.length != kyberCtLen) = false := by
          simp [beq_false_of_ne hct, hCtLen]
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        rw [hBEntrySk, hb]
  · have hSlotEq : findHonestCtSlotBelow S P tbl (if bChal then k.val else k.val + 1)
        (spkFlatIdx S kB j) hdr.kemCt =
        findHonestCtSlotBelow S P tbl k.val (spkFlatIdx S kB j) hdr.kemCt := by
      cases bChal
      · simp only [Bool.false_eq_true, ↓reduceIte, ← hkVal]
        exact findHonestCtSlotBelow_succ_of_ne_bundle hb
      · rfl
    rw [hSlotEq]
    cases findHonestCtSlotBelow S P tbl k.val (spkFlatIdx S kB j) hdr.kemCt with
    | some s => simp
    | none =>
      have hBeq2 : (spkFlatIdx S kB j == bStar) = false := beq_false_of_ne hb
      simp only [hBeq2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [(SimPure.primQ P _).1 decImpl]
      have hSkRed : bEntryRed.pqspkSk = bEntry.pqspkSk :=
        maskSpkEntry_pqspkSk_of_ne S bStar kB j bEntry hb
      rw [hSkRed]
      rfl

set_option maxHeartbeats 800000 in
/-- Full per-query step simulation for `kemCcaStepPrim` against `hndlKemHybridImpl`. -/
private theorem kemCcaStepPrim_sim_mask {S : Setup} (P : Primitives) (b : QueryBudget)
    (tbl : HndlTables S) (k : Fin (S.N_spk_tot * S.N_send_tot)) (bChal : Bool)
    (ss0 ctStar : Bytes)
    (hNoBad : badHndlTable P tbl = false)
    (hEncStar : kemEncAt P tbl (pairUnflat S k).1 (pairUnflat S k).2 = some (ss0, ctStar))
    (hDecStar : bChal = true → P.kemDecaps (tbl.kemKeys (pairUnflat S k).1).2 ctStar = some ss0)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hPk : ∀ bIdx, (kemKeys bIdx).1 = (tbl.kemKeys bIdx).1)
    (hSkNe : ∀ bIdx, bIdx ≠ (pairUnflat S k).1 → (kemKeys bIdx).2 = (tbl.kemKeys bIdx).2)
    (hSkStar : (kemKeys (pairUnflat S k).1).2 = [])
    (hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s))
    (hEncNe : ∀ idx : Fin (S.N_spk_tot * S.N_send_tot), idx ≠ k →
      kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2)
    (hEncEq : kemEncs k = some (if bChal then ss0 else tbl.randSs k, ctStar))
    (used : ℕ) (hUsed : used ≤ b.q_total) (q : KeyIndQuery S) (st : KeyIndState S)
    (hInv : KemHybInv S tbl used st) :
    let bStar := (pairUnflat S k).1
    let skStar := (tbl.kemKeys bStar).2
    let ssStar := if bChal then ss0 else tbl.randSs k
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)
    simulateQ (primBaseImpl P + decImpl)
      (kemCcaStepPrim S b kemKeys tbl.ekSks ekPks kemEncs tbl.randSs k.val bStar ctStar ssStar q
        (maskPqspkSk S bStar st)) =
      (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
        (hndlKemHybridImpl S P (if bChal then k.val else k.val + 1) tbl q).run st := by
  intro bStar skStar ssStar decImpl
  have hNoCt : hasCtCollision P tbl = false := ((badHndlTable_eq_false_iff P tbl).mp hNoBad).2.2
  have hCt : ∀ bIdx sSlot, (kemEncs (pairFlatIdx S bIdx sSlot)).map Prod.snd =
      kemCtAt P tbl bIdx sSlot := by
    intro bIdx sSlot
    by_cases hIdx : pairFlatIdx S bIdx sSlot = k
    · rw [hIdx, hEncEq]
      have hPair : bIdx = (pairUnflat S k).1 ∧ sSlot = (pairUnflat S k).2 := by
        have h1 : pairUnflat S (pairFlatIdx S bIdx sSlot) = pairUnflat S k :=
          congrArg (pairUnflat S) hIdx
        rw [pairUnflat_pairFlatIdx] at h1
        exact Prod.ext_iff.mp h1
      unfold kemCtAt
      rw [hPair.1, hPair.2, hEncStar]; rfl
    · have h1 := hEncNe (pairFlatIdx S bIdx sSlot) hIdx
      rw [pairUnflat_pairFlatIdx] at h1
      unfold kemCtAt; rw [h1]
  have hLenM : StateLenInv S used (maskPqspkSk S bStar st) := maskPqspkSk_stateLenInv bStar hInv.1
  have hLenA : (maskPqspkSk S bStar st).advKeys.length ≤ b.q_total := hLenM.adv_len.trans hUsed
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [kemCcaStepPrim, hndlKemHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact kemCcaInitStepPrim_sim_mask P b tbl k bChal ss0 ctStar hEncStar ekPks kemEncs
        hEk hEncNe hEncEq decImpl (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle used hUsed st hInv
    · simp
  | initiateNoOPK u i bundle =>
    dsimp only [kemCcaStepPrim, hndlKemHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact kemCcaInitStepPrim_sim_mask P b tbl k bChal ss0 ctStar hEncStar ekPks kemEncs
        hEk hEncNe hEncEq decImpl (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle used hUsed st hInv
    · simp
  | acceptOPK kB j o hdr =>
    dsimp only [kemCcaStepPrim, kemCcaAcceptOpkStepPrim, hndlKemHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    change simulateQ (primBaseImpl P + decImpl)
        (if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
              hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 &&
              hdr.ekAPk.length == 32) then pure (KeyIndResponse.noneResp, maskPqspkSk S bStar st)
         else if st.usedRecvOPK.contains (kB.val, j.val, o.val) then pure (KeyIndResponse.noneResp, maskPqspkSk S bStar st)
         else _) = _
    cases hHdr : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 &&
        hdr.ekAPk.length == 32))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hUsedO : st.usedRecvOPK.contains (kB.val, j.val, o.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
        rw [List.take_of_length_le hLenM.prins_len, List.take_of_length_le hLenA]
        rw [(koskSenderOkPrim_simPure P _ _ hdr.ikAPk).1 decImpl, pure_bind]
        change simulateQ (primBaseImpl P + decImpl)
            (if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then _ else _) = _
        cases hKosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          dsimp only [maskPqspkSk]
          rw [find_spkBundles_maskPqspkSk]
          cases hP : st.principals.find? (fun (idx, _) => idx == kB.val) with
          | none => simp
          | some kP =>
            cases hB : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none => simp
            | some bP =>
              cases hO : st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
              | none => simp
              | some oP =>
                simp only [Option.map_some]
                cases hCons : oP.2.consumed
                · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
                  rw [(acceptKeysPreChecksPrim_simPure P _).1 decImpl, pure_bind]
                  have hKeyEq : bP.1 = (kB.val, j.val) := by simpa using List.find?_some hB
                  have hBEntrySk : bP.2.pqspkSk = (tbl.kemKeys (spkFlatIdx S kB j)).2 := by
                    obtain ⟨hu, hj, _, hsk⟩ := hInv.2 bP (List.mem_of_find?_eq_some hB)
                    have h1 : (⟨bP.1.1, hu⟩ : Fin S.N_id) = kB := Fin.ext (congrArg Prod.fst hKeyEq)
                    have h2 : (⟨bP.1.2, hj⟩ : Fin S.N_recv) = j := Fin.ext (congrArg Prod.snd hKeyEq)
                    rw [hsk, h1, h2]
                  have hPreEq : acceptKeysPreChecks P {
                        ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk,
                        spkBSk := (maskSpkEntry S bStar bP).2.spkSk,
                        spkBPk := (maskSpkEntry S bStar bP).2.spkPk,
                        opkBSk? := some oP.2.opkSk,
                        pqspkBSk := (maskSpkEntry S bStar bP).2.pqspkSk,
                        pqspkBPk := (maskSpkEntry S bStar bP).2.pqspkPk,
                        trustedPeer := true,
                        replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val
                          hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                        hdr := hdr } =
                      acceptKeysPreChecks P {
                        ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk,
                        spkBSk := bP.2.spkSk, spkBPk := bP.2.spkPk,
                        opkBSk? := some oP.2.opkSk,
                        pqspkBSk := bP.2.pqspkSk, pqspkBPk := bP.2.pqspkPk,
                        trustedPeer := true,
                        replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val
                          hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                        hdr := hdr } := by
                    simp only [maskSpkEntry_spkSk, maskSpkEntry_spkPk, maskSpkEntry_pqspkPk]
                    rfl
                  rw [hPreEq]
                  cases hPre : acceptKeysPreChecks P _
                  · simp
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
                    have hCtLen : hdr.kemCt.length = kyberCtLen := by
                      unfold acceptKeysPreChecks at hPre
                      simp only [Bool.and_eq_true, beq_iff_eq] at hPre
                      exact hPre.2
                    have hMaskEq : (maskSpkEntry S bStar bP).2.pqspkSk =
                        (maskSpkEntry S bStar ((kB.val, j.val), bP.2)).2.pqspkSk := by
                      cases bP with
                      | mk fst snd => dsimp only at hKeyEq; rw [hKeyEq]
                    rw [hMaskEq,
                      kemCcaAccept_ss_match P tbl k bChal ss0 ctStar hNoCt hEncStar hDecStar
                        kemEncs hCt kB j bP.2 hBEntrySk hdr hCtLen,
                      pure_bind]
                    have hTail : ∀ ss,
                        simulateQ (primBaseImpl P + decImpl)
                          (primChalQ (C := kemCcaSpec) (.x25519 (maskSpkEntry S bStar bP).2.spkSk hdr.ikAPk) >>= fun dh1 =>
                           primChalQ (.x25519 kP.2.secIKA0 hdr.ekAPk) >>= fun dh2 =>
                           primChalQ (.x25519 (maskSpkEntry S bStar bP).2.spkSk hdr.ekAPk) >>= fun dh3 =>
                           primChalQ (.x25519 oP.2.opkSk hdr.ekAPk) >>= fun dh4 =>
                           primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 (some dh4) ss)) >>= fun drKey =>
                           let opkEntries' := (maskPqspkSk S bStar st).opkEntries.map (fun (idx, e) =>
                             if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
                           let st1 := { maskPqspkSk S bStar st with
                             opkEntries := opkEntries',
                             usedRecvOPK := (kB.val, j.val, o.val) :: (maskPqspkSk S bStar st).usedRecvOPK,
                             seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                               kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                           findHonestPrincipalPrim st.principals hdr.ikAPk >>= fun hp =>
                           recordKeyIndRespPrim {
                             sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk,
                             spkPk := (maskSpkEntry S bStar bP).2.spkPk,
                             opkPk? := some oP.2.opkPk, pqspkPk := (maskSpkEntry S bStar bP).2.pqspkPk,
                             hdr := hdr, senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } st1 >>= fun st2 =>
                           match hp with
                           | some _ => pure (.acceptFreshResp, st2)
                           | none   => pure (.drKeyResp drKey, st2)) =
                        (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
                          ((do
                            let dh1 := P.x25519 bP.2.spkSk hdr.ikAPk
                            let dh2 := P.x25519 kP.2.secIKA0 hdr.ekAPk
                            let dh3 := P.x25519 bP.2.spkSk hdr.ekAPk
                            let dh4 := P.x25519 oP.2.opkSk hdr.ekAPk
                            let drKey := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 (some dh4) ss)
                            let opkEntries' := st.opkEntries.map (fun (idx, e) =>
                              if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
                            let st1 : KeyIndState S := {
                              st with
                              opkEntries := opkEntries'
                              usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK
                              seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                                kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                            set st1
                            let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
                            recordKeyIndResp S P {
                              sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                              opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                              senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
                            match findHonestPrincipal P st.principals hdr.ikAPk with
                            | some _ => return KeyIndResponse.acceptFreshResp
                            | none   => return KeyIndResponse.drKeyResp drKey :
                            StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
                      intro ss
                      rw [simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
                        simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
                        simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
                        simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
                        simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
                        simulateQ_bind,
                        (findHonestPrincipalPrim_simPure P _ hdr.ikAPk).1 decImpl, pure_bind,
                        simulateQ_bind]
                      dsimp only [evalPrim]
                      simp only [maskSpkEntry_spkSk, maskSpkEntry_spkPk, maskSpkEntry_pqspkPk]
                      let st1Unmasked : KeyIndState S := { st with
                        opkEntries := st.opkEntries.map (fun (idx, e) =>
                          if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                        usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK,
                        seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                          kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                      have hSt1 : { maskPqspkSk S bStar st with
                          opkEntries := (maskPqspkSk S bStar st).opkEntries.map (fun (idx, e) =>
                            if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                          usedRecvOPK := (kB.val, j.val, o.val) :: (maskPqspkSk S bStar st).usedRecvOPK,
                          seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                            kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 } =
                        maskPqspkSk S bStar st1Unmasked := rfl
                      have hSessLen1 : (maskPqspkSk S bStar st1Unmasked).sessions.length ≤ S.N_send_tot :=
                        hLenM.sess_len
                      rw [hSt1, (recordKeyIndRespPrim_simProb P _ (maskPqspkSk S bStar st1Unmasked) hSessLen1).1 decImpl,
                        recordKeyIndResp_maskPqspkSk P bStar]
                      simp only [StateT.run_bind, StateT.run_set, pure_bind, map_bind, bind_map_left]
                      cases findHonestPrincipal P st.principals hdr.ikAPk <;>
                        simp [StateT.run_pure, map_eq_bind_pure_comp, st1Unmasked]
                    cases findHonestCtSlotBelow S P tbl (if bChal then k.val else k.val + 1)
                        (spkFlatIdx S kB j) hdr.kemCt with
                    | some s => dsimp only; exact hTail _
                    | none =>
                      dsimp only
                      cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                      | none => simp
                      | some ss => dsimp only; exact hTail ss
                · simp
      · simp
    · simp
  | acceptNoOPK kB j l hdr =>
    dsimp only [kemCcaStepPrim, kemCcaAcceptNoOpkStepPrim, hndlKemHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    change simulateQ (primBaseImpl P + decImpl)
        (if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
              hdr.opkId? == none && hdr.ikAPk.length == 32 &&
              hdr.ekAPk.length == 32) then pure (KeyIndResponse.noneResp, maskPqspkSk S bStar st)
         else if st.usedRecvNoOPK.contains (kB.val, j.val, l.val) then pure (KeyIndResponse.noneResp, maskPqspkSk S bStar st)
         else _) = _
    cases hHdr : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == none && hdr.ikAPk.length == 32 &&
        hdr.ekAPk.length == 32))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hUsedL : st.usedRecvNoOPK.contains (kB.val, j.val, l.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
        rw [List.take_of_length_le hLenM.prins_len, List.take_of_length_le hLenA]
        rw [(koskSenderOkPrim_simPure P _ _ hdr.ikAPk).1 decImpl, pure_bind]
        change simulateQ (primBaseImpl P + decImpl)
            (if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then _ else _) = _
        cases hKosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          dsimp only [maskPqspkSk]
          rw [find_spkBundles_maskPqspkSk]
          cases hP : st.principals.find? (fun (idx, _) => idx == kB.val) with
          | none => simp
          | some kP =>
            cases hB : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none => simp
            | some bP =>
              simp only [Option.map_some, simulateQ_bind]
              rw [(acceptKeysPreChecksPrim_simPure P _).1 decImpl, pure_bind]
              have hKeyEq : bP.1 = (kB.val, j.val) := by simpa using List.find?_some hB
              have hBEntrySk : bP.2.pqspkSk = (tbl.kemKeys (spkFlatIdx S kB j)).2 := by
                obtain ⟨hu, hj, _, hsk⟩ := hInv.2 bP (List.mem_of_find?_eq_some hB)
                have h1 : (⟨bP.1.1, hu⟩ : Fin S.N_id) = kB := Fin.ext (congrArg Prod.fst hKeyEq)
                have h2 : (⟨bP.1.2, hj⟩ : Fin S.N_recv) = j := Fin.ext (congrArg Prod.snd hKeyEq)
                rw [hsk, h1, h2]
              have hPreEq : acceptKeysPreChecks P {
                    ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk,
                    spkBSk := (maskSpkEntry S bStar bP).2.spkSk,
                    spkBPk := (maskSpkEntry S bStar bP).2.spkPk,
                    opkBSk? := none,
                    pqspkBSk := (maskSpkEntry S bStar bP).2.pqspkSk,
                    pqspkBPk := (maskSpkEntry S bStar bP).2.pqspkPk,
                    trustedPeer := true,
                    replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val
                      hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                    hdr := hdr } =
                  acceptKeysPreChecks P {
                    ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk,
                    spkBSk := bP.2.spkSk, spkBPk := bP.2.spkPk,
                    opkBSk? := none,
                    pqspkBSk := bP.2.pqspkSk, pqspkBPk := bP.2.pqspkPk,
                    trustedPeer := true,
                    replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val
                      hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                    hdr := hdr } := by
                simp only [maskSpkEntry_spkSk, maskSpkEntry_spkPk, maskSpkEntry_pqspkPk]
                rfl
              rw [hPreEq]
              cases hPre : acceptKeysPreChecks P _
              · simp
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
                have hCtLen : hdr.kemCt.length = kyberCtLen := by
                  unfold acceptKeysPreChecks at hPre
                  simp only [Bool.and_eq_true, beq_iff_eq] at hPre
                  exact hPre.2
                have hMaskEq : (maskSpkEntry S bStar bP).2.pqspkSk =
                    (maskSpkEntry S bStar ((kB.val, j.val), bP.2)).2.pqspkSk := by
                  cases bP with
                  | mk fst snd => dsimp only at hKeyEq; rw [hKeyEq]
                rw [hMaskEq,
                  kemCcaAccept_ss_match P tbl k bChal ss0 ctStar hNoCt hEncStar hDecStar
                    kemEncs hCt kB j bP.2 hBEntrySk hdr hCtLen,
                  pure_bind]
                have hTail : ∀ ss,
                    simulateQ (primBaseImpl P + decImpl)
                      (primChalQ (C := kemCcaSpec) (.x25519 (maskSpkEntry S bStar bP).2.spkSk hdr.ikAPk) >>= fun dh1 =>
                       primChalQ (.x25519 kP.2.secIKA0 hdr.ekAPk) >>= fun dh2 =>
                       primChalQ (.x25519 (maskSpkEntry S bStar bP).2.spkSk hdr.ekAPk) >>= fun dh3 =>
                       primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 none ss)) >>= fun drKey =>
                       let st1 := { maskPqspkSk S bStar st with
                         usedRecvNoOPK := (kB.val, j.val, l.val) :: (maskPqspkSk S bStar st).usedRecvNoOPK,
                         seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                           kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                       findHonestPrincipalPrim st.principals hdr.ikAPk >>= fun hp =>
                       recordKeyIndRespPrim {
                         sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk,
                         spkPk := (maskSpkEntry S bStar bP).2.spkPk,
                         opkPk? := none, pqspkPk := (maskSpkEntry S bStar bP).2.pqspkPk,
                         hdr := hdr, senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } st1 >>= fun st2 =>
                       match hp with
                       | some _ => pure (.acceptFreshResp, st2)
                       | none   => pure (.drKeyResp drKey, st2)) =
                    (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
                      ((do
                        let dh1 := P.x25519 bP.2.spkSk hdr.ikAPk
                        let dh2 := P.x25519 kP.2.secIKA0 hdr.ekAPk
                        let dh3 := P.x25519 bP.2.spkSk hdr.ekAPk
                        let drKey := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 none ss)
                        let st1 : KeyIndState S := {
                          st with
                          usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK
                          seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                            kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                        set st1
                        let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
                        recordKeyIndResp S P {
                          sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                          opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                          senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
                        match findHonestPrincipal P st.principals hdr.ikAPk with
                        | some _ => return KeyIndResponse.acceptFreshResp
                        | none   => return KeyIndResponse.drKeyResp drKey :
                        StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
                  intro ss
                  rw [simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
                    simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
                    simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
                    simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
                    simulateQ_bind,
                    (findHonestPrincipalPrim_simPure P _ hdr.ikAPk).1 decImpl, pure_bind,
                    simulateQ_bind]
                  dsimp only [evalPrim]
                  simp only [maskSpkEntry_spkSk, maskSpkEntry_spkPk, maskSpkEntry_pqspkPk]
                  let st1Unmasked : KeyIndState S := { st with
                    usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK,
                    seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                      kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }
                  have hSt1 : { maskPqspkSk S bStar st with
                      usedRecvNoOPK := (kB.val, j.val, l.val) :: (maskPqspkSk S bStar st).usedRecvNoOPK,
                      seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys
                        kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 } =
                    maskPqspkSk S bStar st1Unmasked := rfl
                  have hSessLen1 : (maskPqspkSk S bStar st1Unmasked).sessions.length ≤ S.N_send_tot :=
                    hLenM.sess_len
                  rw [hSt1, (recordKeyIndRespPrim_simProb P _ (maskPqspkSk S bStar st1Unmasked) hSessLen1).1 decImpl,
                    recordKeyIndResp_maskPqspkSk P bStar]
                  simp only [StateT.run_bind, StateT.run_set, pure_bind, map_bind, bind_map_left]
                  cases findHonestPrincipal P st.principals hdr.ikAPk <;>
                    simp [StateT.run_pure, map_eq_bind_pure_comp, st1Unmasked]
                cases findHonestCtSlotBelow S P tbl (if bChal then k.val else k.val + 1)
                    (spkFlatIdx S kB j) hdr.kemCt with
                | some s => dsimp only; exact hTail _
                | none =>
                  dsimp only
                  cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                  | none => simp
                  | some ss => dsimp only; exact hTail ss
      · simp
    · simp
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [kemCcaStepPrim]
    exact commonStepPrim_sim_hndlKemHybrid_mask P decImpl (if bChal then k.val else k.val + 1)
      tbl bStar kemKeys hPk hSkNe hSkStar _ st
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)

/-! ## 5. Full Hop 2 theorem (`hop2_kemCca_bound`) -/

private theorem evalDistEq_bind_bind_swap {α β γ : Type}
    (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ) :
    (mx >>= fun a => my >>= fun b => f a b) =ᵈ (my >>= fun b => mx >>= fun a => f a b) := by
  let : MeasurableSpace γ := ⊤
  let : DiscreteMeasurableSpace γ := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap mx my f)

/-- Fixed-table simulation of `hndlKemCcaRedBody` against `hndlKemHybridExpAt`. -/
private theorem evalDistEq_hndlKemCcaRedBody_at_tbl {S : Setup} (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (k : Fin (S.N_spk_tot * S.N_send_tot))
    (bChal : Bool) (ss0 ctStar : Bytes)
    (kemKeysBase : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks : Fin S.N_send_tot → Bytes)
    (kemCoinsBase : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (randSsBase : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (pkStar skStar rStar ss1 : Bytes)
    (hEncStar0 : P.kemEncaps pkStar rStar = some (ss0, ctStar))
    (hDecStar : bChal = true → P.kemDecaps skStar ctStar = some ss0) :
    let bStar := (pairUnflat S k).1
    let tbl : HndlTables S := {
      kemKeys  := Function.update kemKeysBase bStar (pkStar, skStar)
      ekSks    := ekSks
      kemCoins := Function.update kemCoinsBase k rStar
      randSs   := Function.update randSsBase k ss1 }
    let kemKeys := Function.update kemKeysBase bStar (pkStar, ([] : Bytes))
    let ekPks := fun s => P.x25519Base (ekSks s)
    let ssStar := if bChal then ss0 else ss1
    let kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes) := fun idx =>
      if idx == k then some (ssStar, ctStar)
      else let p := pairUnflat S idx; P.kemEncaps (kemKeys p.1).1 (kemCoinsBase idx)
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)
    simulateQ (primBaseImpl P + decImpl)
      (if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
       else
         embedUnifTo ($ᵗ Bool) >>= fun secb =>
         runWithFuel (kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val bStar ctStar ssStar)
           A.1.run (KeyIndState.empty S secb) b.q_total >>= fun (b', finalSt) =>
         allTestedCleanHndlPrim finalSt >>= fun clean =>
         if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb)) =ᵈ
    hndlKemHybridExpAt S P (if bChal then k.val else k.val + 1) A.1 tbl := by
  intro bStar tbl kemKeys ekPks ssStar kemEncs decImpl
  have hPk : ∀ bIdx, (kemKeys bIdx).1 = (tbl.kemKeys bIdx).1 := by
    intro bIdx
    dsimp only [kemKeys, tbl]
    by_cases h : bIdx = bStar
    · subst h; simp
    · simp [Function.update, h]
  have hSkNe : ∀ bIdx, bIdx ≠ bStar → (kemKeys bIdx).2 = (tbl.kemKeys bIdx).2 := by
    intro bIdx hne
    dsimp only [kemKeys, tbl]
    simp [Function.update, hne]
  have hSkStar : (kemKeys bStar).2 = [] := by
    dsimp only [kemKeys]; simp
  have hSkTblStar : (tbl.kemKeys bStar).2 = skStar := by
    dsimp only [tbl]; simp
  have hEncStar : kemEncAt P tbl bStar (pairUnflat S k).2 = some (ss0, ctStar) := by
    unfold kemEncAt
    dsimp only [tbl]
    rw [Function.update_self, pairFlatIdx_pairUnflat, Function.update_self]
    exact hEncStar0
  have hEncNe : ∀ idx : Fin (S.N_spk_tot * S.N_send_tot), idx ≠ k →
      kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2 := by
    intro idx hne
    dsimp only [kemEncs, kemEncAt, tbl]
    have hbeq : (idx == k) = false := beq_false_of_ne hne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, pairFlatIdx_pairUnflat]
    rw [hPk (pairUnflat S idx).1, Function.update_of_ne hne]
  have hEncEq : kemEncs k = some (if bChal then ss0 else tbl.randSs k, ctStar) := by
    dsimp only [kemEncs, ssStar, tbl]
    simp
  have hCt : ∀ bIdx sSlot, (kemEncs (pairFlatIdx S bIdx sSlot)).map Prod.snd =
      kemCtAt P tbl bIdx sSlot := by
    intro bIdx sSlot
    by_cases hIdx : pairFlatIdx S bIdx sSlot = k
    · rw [hIdx, hEncEq]
      have hPair : bIdx = bStar ∧ sSlot = (pairUnflat S k).2 := by
        have h1 : pairUnflat S (pairFlatIdx S bIdx sSlot) = pairUnflat S k :=
          congrArg (pairUnflat S) hIdx
        rw [pairUnflat_pairFlatIdx] at h1
        exact Prod.ext_iff.mp h1
      unfold kemCtAt; rw [hPair.1, hPair.2, hEncStar]; rfl
    · have h1 := hEncNe (pairFlatIdx S bIdx sSlot) hIdx
      rw [pairUnflat_pairFlatIdx] at h1
      unfold kemCtAt; rw [h1]
  have hBadEq : hasBadPrecompTable S kemKeys ekPks kemEncs = badHndlTable P tbl :=
    hasBadPrecompTable_eq_of_pk_ct P tbl kemKeys ekPks kemEncs hPk (fun _ => rfl) hCt
  -- Note: `kemCcaStepPrim` only reads `randSsBase` at indices `idx` with `idx.val < k.val`,
  -- where `idx ≠ k` and thus `randSsBase idx = tbl.randSs idx`!
  have hRandEq : ∀ q st,
      kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val bStar ctStar ssStar q st =
      kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs tbl.randSs k.val bStar ctStar ssStar q st := by
    intro q st
    have hSub : ∀ (idx : Fin (S.N_spk_tot * S.N_send_tot)), idx.val < k.val →
        randSsBase idx = tbl.randSs idx := fun idx hlt => by
      have hne : idx ≠ k := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
      dsimp only [tbl]; rw [Function.update_of_ne hne]
    have hInitEq : ∀ sid u sSlot bundle,
        kemCcaInitStepPrim S b ekSks ekPks kemEncs randSsBase k.val sid u sSlot bundle st =
        kemCcaInitStepPrim S b ekSks ekPks kemEncs tbl.randSs k.val sid u sSlot bundle st := by
      intro sid u sSlot bundle
      unfold kemCcaInitStepPrim
      split_ifs with h2
      · rfl
      · cases st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => rfl
        | some _ =>
          refine bind_congr fun okKosk => ?_
          split_ifs with h3
          · rfl
          · refine bind_congr fun sigPkB => bind_congr fun vSpk => bind_congr fun vPq => ?_
            split_ifs with h4
            · rfl
            · refine congrArg (fun x => x >>= _) ?_
              cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
              | none => rfl
              | some bIdx =>
                dsimp only
                cases kemEncs (pairFlatIdx S bIdx sSlot) with
                | none => rfl
                | some res =>
                  by_cases hlt : (pairFlatIdx S bIdx sSlot).val < k.val
                  · simp [hlt, hSub _ hlt]
                  · simp [hlt]
    cases q with
    | initiateOPK u i bundle =>
      dsimp only [kemCcaStepPrim]
      split_ifs with h1
      · rfl
      · exact hInitEq _ u _ bundle
    | initiateNoOPK u i bundle =>
      dsimp only [kemCcaStepPrim]
      split_ifs with h1
      · rfl
      · exact hInitEq _ u _ bundle
    | acceptOPK kB j o hdr =>
      dsimp only [kemCcaStepPrim, kemCcaAcceptOpkStepPrim]
      cases h1 : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
          hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 &&
          hdr.ekAPk.length == 32))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : st.usedRecvOPK.contains (kB.val, j.val, o.val)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine bind_congr fun okS => ?_
          cases h3 : !okS
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases st.principals.find? (fun (idx, _) => idx == kB.val) with
            | none => rfl
            | some _ =>
              cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
              | none => rfl
              | some _ =>
                cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
                | none => rfl
                | some oP =>
                  dsimp only
                  cases h4 : oP.2.consumed
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    refine bind_congr fun okPre => ?_
                    cases h5 : !okPre
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      refine congrArg (fun x => x >>= _) ?_
                      cases hf : findHonestCtSlotBelowPrecomp S kemEncs k.val (spkFlatIdx S kB j) hdr.kemCt with
                      | none => rfl
                      | some s =>
                        dsimp only
                        rw [findHonestCtSlotBelowPrecomp_eq P tbl kemEncs hCt] at hf
                        have hlt := (findHonestCtSlotBelow_eq_some_imp hf).1
                        rw [hSub _ hlt]
                    · simp only [↓reduceIte]
                  · simp only [↓reduceIte]
          · simp only [↓reduceIte]
        · simp only [↓reduceIte]
      · simp only [↓reduceIte]
    | acceptNoOPK kB j l hdr =>
      dsimp only [kemCcaStepPrim, kemCcaAcceptNoOpkStepPrim]
      cases h1 : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
          hdr.opkId? == none && hdr.ikAPk.length == 32 &&
          hdr.ekAPk.length == 32))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : st.usedRecvNoOPK.contains (kB.val, j.val, l.val)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine bind_congr fun okS => ?_
          cases h3 : !okS
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases st.principals.find? (fun (idx, _) => idx == kB.val) with
            | none => rfl
            | some _ =>
              cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
              | none => rfl
              | some _ =>
                dsimp only
                refine bind_congr fun okPre => ?_
                cases h5 : !okPre
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine congrArg (fun x => x >>= _) ?_
                  cases hf : findHonestCtSlotBelowPrecomp S kemEncs k.val (spkFlatIdx S kB j) hdr.kemCt with
                  | none => rfl
                  | some s =>
                    dsimp only
                    rw [findHonestCtSlotBelowPrecomp_eq P tbl kemEncs hCt] at hf
                    have hlt := (findHonestCtSlotBelow_eq_some_imp hf).1
                    rw [hSub _ hlt]
                · simp only [↓reduceIte]
          · simp only [↓reduceIte]
        · simp only [↓reduceIte]
      · simp only [↓reduceIte]
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
    | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ => rfl
  unfold hndlKemHybridExpAt hndlKemHybridExpCoreAt
  rw [hBadEq]
  cases hBad : badHndlTable P tbl
  · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnifTo]
    refine evalDistEq_bind_right_of_mem_support _ fun secb _ => ?_
    have hStepFun :
        kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val bStar ctStar ssStar =
        kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs tbl.randSs k.val bStar ctStar ssStar := by
      funext q st; exact hRandEq q st
    rw [hStepFun]
    have hDecStar' : bChal = true → P.kemDecaps (tbl.kemKeys bStar).2 ctStar = some ss0 := by
      rw [hSkTblStar]; exact hDecStar
    have hFuel := evalDistEq_simulateQ_runWithFuel_rel P decImpl (maskPqspkSk S bStar)
      (kemCcaStepPrim S b kemKeys tbl.ekSks ekPks kemEncs tbl.randSs k.val bStar ctStar ssStar)
      (hndlKemHybridImpl S P (if bChal then k.val else k.val + 1) tbl)
      (KemHybInv S tbl) b.q_total
      (fun used q st hLt hI => by
        have hStep := kemCcaStepPrim_sim_mask P b tbl k bChal ss0 ctStar hBad hEncStar hDecStar'
          kemKeys ekPks kemEncs hPk hSkNe hSkStar (fun _ => rfl) hEncNe hEncEq
          used (Nat.le_of_lt hLt) q st hI
        have hStep' :
            simulateQ (primBaseImpl P + decImpl)
              (kemCcaStepPrim S b kemKeys tbl.ekSks ekPks kemEncs tbl.randSs k.val bStar ctStar ssStar q
                (maskPqspkSk S bStar st)) =
            (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
              (hndlKemHybridImpl S P (if bChal then k.val else k.val + 1) tbl q).run st := by
          simpa only [hSkTblStar, ssStar, tbl, bStar, decImpl, Function.update_self] using hStep
        rw [hStep'])
      (fun used q st hI p hp =>
        hndlKemHybridImpl_preserves_inv P (if bChal then k.val else k.val + 1) tbl used q st hI p hp)
      A.1.run 0 b.q_total (by omega) A.2.2.2.2.1 (KeyIndState.empty S secb)
      ⟨stateLenInv_empty S secb 0, SpkTableInv.empty S tbl secb⟩
    rw [maskPqspkSk_empty] at hFuel
    refine (hFuel.bind_left _).trans ?_
    rw [bind_map_left]
    refine evalDistEq_bind_right_of_mem_support _ fun res hRes => ?_
    have hFinalInv : KemHybInv S tbl b.q_total res.2 := by
      have hSup := PrimSimBase.support_simulateQ_of_inv_mono
        (hndlKemHybridImpl S P (if bChal then k.val else k.val + 1) tbl)
        (KemHybInv S tbl)
        (fun hle ⟨hL, hS⟩ => ⟨hL.mono hle, hS⟩)
        (fun used q st hI p hp =>
          hndlKemHybridImpl_preserves_inv P (if bChal then k.val else k.val + 1) tbl used q st hI p hp)
        A.1.run 0 b.q_total A.2.2.2.2.1 (KeyIndState.empty S secb)
        ⟨stateLenInv_empty S secb 0, SpkTableInv.empty S tbl secb⟩
        res hRes
      simpa only [Nat.zero_add] using hSup
    have hLenM := maskPqspkSk_stateLenInv bStar hFinalInv.1
    dsimp only
    rw [(allTestedCleanHndlPrim_simPure P (maskPqspkSk S bStar res.2) hLenM.sess_len hLenM.resp_len).1 decImpl,
      pure_bind, allTestedCleanHndl_maskPqspkSk]
    cases allTestedCleanHndl P res.2
    · simp [simulateQ_embedUnifTo]
    · simp
  · simp [simulateQ_embedUnifTo]

/-- Expands `simulateQ` of `hndlKemCcaRedBody` for fixed `(k, pkStar, skStar, rStar, ss0, ctStar, ss1)`
into pure table draws followed by the `if hasBadPrecompTable ...` body. -/
private theorem simulateQ_hndlKemCcaRedBody {S : Setup} (P : Primitives) (b : QueryBudget)
    (A : KeyIndAdversary S) (k : Fin (S.N_spk_tot * S.N_send_tot))
    (pkStar skStar ctStar ssStar : Bytes) :
    let bStar := (pairUnflat S k).1
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)
    simulateQ (primBaseImpl P + decImpl) (hndlKemCcaRedBody S b A k pkStar ctStar ssStar) =
    (sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
     let kemKeys := Function.update kemKeysBase bStar (pkStar, ([] : Bytes))
     sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
     let ekPks := fun s => P.x25519Base (ekSks s)
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
     let kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes) := fun idx =>
       if idx == k then some (ssStar, ctStar)
       else let p := pairUnflat S idx; P.kemEncaps (kemKeys p.1).1 (kemCoins idx)
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSs =>
     simulateQ (primBaseImpl P + decImpl)
       (if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
        else
          embedUnifTo ($ᵗ Bool) >>= fun secb =>
          runWithFuel (kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSs k.val bStar ctStar ssStar)
            A.run (KeyIndState.empty S secb) b.q_total >>= fun (b', finalSt) =>
          allTestedCleanHndlPrim finalSt >>= fun clean =>
          if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))) := by
  intro bStar decImpl
  unfold hndlKemCcaRedBody
  rw [simulateQ_bind,
    (mapFinPrim_simProb_const P S.N_spk_tot sampleKemKeyGenPrim (sampleKemKeyGen P)
      (sampleKemKeyGenPrim_simProb P)).1 decImpl]
  refine bind_congr fun kemKeysBase => ?_
  rw [simulateQ_bind, simulateQ_embedUnifTo]
  refine bind_congr fun ekSks => ?_
  rw [simulateQ_bind,
    (mapFinPrim_simPure P S.N_send_tot _ (fun s => P.x25519Base (ekSks s))
      (fun s => SimPure.primQ P _)).1 decImpl, pure_bind,
    simulateQ_bind, simulateQ_embedUnifTo]
  refine bind_congr fun kemCoins => ?_
  have hEncSim : SimPure (C := kemCcaSpec) P
      (mapFinPrim (S.N_spk_tot * S.N_send_tot) (fun idx =>
        if idx == k then pure (some (ssStar, ctStar))
        else
          let p := pairUnflat S idx
          primChalQ (.kemEncaps (Function.update kemKeysBase bStar (pkStar, []) p.1).1 (kemCoins idx))))
      (fun idx =>
        if idx == k then some (ssStar, ctStar)
        else
          let p := pairUnflat S idx
          P.kemEncaps (Function.update kemKeysBase bStar (pkStar, []) p.1).1 (kemCoins idx)) :=
    mapFinPrim_simPure P _ _ _ fun idx => by
      by_cases h : idx == k
      · simp only [h, ↓reduceIte]; exact SimPure.pure P _
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact SimPure.primQ P _
  rw [simulateQ_bind, hEncSim.1 decImpl, pure_bind, simulateQ_bind, simulateQ_embedUnifTo]

/-- Repackages `(seedStar, rStar, ss1)` plus i.i.d. remaining table draws as `sampleHndlTables S P`
via `evalDist_sampleFinVec_split_at`. -/
private theorem evalDistEq_split_sampleHndlTables {S : Setup} (P : Primitives)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) (f : HndlTables S → ProbComp Bool) :
    (sampleKemKeyGen P >>= fun (pkStar, skStar) =>
     sampleCoins32 >>= fun rStar =>
     sampleBytes32 >>= fun ss1 =>
     sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
     sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
     f { kemKeys  := Function.update kemKeysBase (pairUnflat S k).1 (pkStar, skStar)
         ekSks    := ekSks
         kemCoins := Function.update kemCoinsBase k rStar
         randSs   := Function.update randSsBase k ss1 }) =ᵈ
    (sampleHndlTables S P >>= f) := by
  let bStar := (pairUnflat S k).1
  have s0 : (sampleKemKeyGen P >>= fun kp =>
      sampleCoins32 >>= fun rStar =>
      sampleBytes32 >>= fun ss1 =>
      sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
      sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
      f { kemKeys  := Function.update kemKeysBase bStar kp
          ekSks    := ekSks
          kemCoins := Function.update kemCoinsBase k rStar
          randSs   := Function.update randSsBase k ss1 }) =ᵈ
    (sampleKemKeyGen P >>= fun kp =>
      sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
      sampleCoins32 >>= fun rStar =>
      sampleBytes32 >>= fun ss1 =>
      sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
      f { kemKeys  := Function.update kemKeysBase bStar kp
          ekSks    := ekSks
          kemCoins := Function.update kemCoinsBase k rStar
          randSs   := Function.update randSsBase k ss1 }) := by
    refine evalDistEq_bind_right_of_mem_support _ fun kp _ => ?_
    have h1 : (sampleCoins32 >>= fun rStar =>
        sampleBytes32 >>= fun ss1 =>
        sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
        sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
        sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
        f { kemKeys := Function.update kemKeysBase bStar kp, ekSks := ekSks,
            kemCoins := Function.update kemCoinsBase k rStar,
            randSs := Function.update randSsBase k ss1 }) =ᵈ
      (sampleCoins32 >>= fun rStar =>
        sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
        sampleBytes32 >>= fun ss1 =>
        sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
        sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
        f { kemKeys := Function.update kemKeysBase bStar kp, ekSks := ekSks,
            kemCoins := Function.update kemCoinsBase k rStar,
            randSs := Function.update randSsBase k ss1 }) :=
      evalDistEq_bind_right_of_mem_support _ fun rStar _ =>
        evalDistEq_bind_bind_swap sampleBytes32 (sampleFinVec S.N_spk_tot (sampleKemKeyGen P)) _
    exact h1.trans (evalDistEq_bind_bind_swap sampleCoins32 (sampleFinVec S.N_spk_tot (sampleKemKeyGen P)) _)
  have s1 : (sampleKemKeyGen P >>= fun kp =>
      sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
      sampleCoins32 >>= fun rStar =>
      sampleBytes32 >>= fun ss1 =>
      sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
      f { kemKeys  := Function.update kemKeysBase bStar kp
          ekSks    := ekSks
          kemCoins := Function.update kemCoinsBase k rStar
          randSs   := Function.update randSsBase k ss1 }) =ᵈ
    (sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
      sampleCoins32 >>= fun rStar =>
      sampleBytes32 >>= fun ss1 =>
      sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
      f { kemKeys  := kemKeys
          ekSks    := ekSks
          kemCoins := Function.update kemCoinsBase k rStar
          randSs   := Function.update randSsBase k ss1 }) := by
    have hSplitK := (evalDist_sampleFinVec_split_at (sampleKemKeyGen P) bStar).symm
    have hK := hSplitK.bind_left (fun kemKeys =>
      sampleCoins32 >>= fun rStar =>
      sampleBytes32 >>= fun ss1 =>
      sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
      f { kemKeys  := kemKeys, ekSks := ekSks,
          kemCoins := Function.update kemCoinsBase k rStar,
          randSs   := Function.update randSsBase k ss1 })
    simpa only [bind_assoc, pure_bind] using hK
  have s2 : (sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
      sampleCoins32 >>= fun rStar =>
      sampleBytes32 >>= fun ss1 =>
      sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
      f { kemKeys  := kemKeys, ekSks := ekSks,
          kemCoins := Function.update kemCoinsBase k rStar,
          randSs   := Function.update randSsBase k ss1 }) =ᵈ
    (sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
      sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
      sampleCoins32 >>= fun rStar =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
      sampleBytes32 >>= fun ss1 =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
      f { kemKeys  := kemKeys, ekSks := ekSks,
          kemCoins := Function.update kemCoinsBase k rStar,
          randSs   := Function.update randSsBase k ss1 }) := by
    refine evalDistEq_bind_right_of_mem_support _ fun kemKeys _ => ?_
    have h1 : (sampleCoins32 >>= fun rStar =>
        sampleBytes32 >>= fun ss1 =>
        sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
        sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
        f { kemKeys := kemKeys, ekSks := ekSks,
            kemCoins := Function.update kemCoinsBase k rStar,
            randSs := Function.update randSsBase k ss1 }) =ᵈ
      (sampleCoins32 >>= fun rStar =>
        sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        sampleBytes32 >>= fun ss1 =>
        sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
        sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
        f { kemKeys := kemKeys, ekSks := ekSks,
            kemCoins := Function.update kemCoinsBase k rStar,
            randSs := Function.update randSsBase k ss1 }) :=
      evalDistEq_bind_right_of_mem_support _ fun rStar _ =>
        evalDistEq_bind_bind_swap sampleBytes32 (sampleFinVec S.N_send_tot sampleScalar32) _
    have h2 := h1.trans (evalDistEq_bind_bind_swap sampleCoins32 (sampleFinVec S.N_send_tot sampleScalar32) _)
    refine h2.trans (evalDistEq_bind_right_of_mem_support _ fun ekSks _ =>
      evalDistEq_bind_right_of_mem_support _ fun rStar _ =>
        evalDistEq_bind_bind_swap sampleBytes32 (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32) _)
  refine (s0.trans (s1.trans s2)).trans ?_
  unfold sampleHndlTables
  simp only [bind_assoc, pure_bind]
  refine evalDistEq_bind_right_of_mem_support _ fun kemKeys _ => ?_
  refine evalDistEq_bind_right_of_mem_support _ fun ekSks _ => ?_
  have hSplitC := (evalDist_sampleFinVec_split_at sampleCoins32 k).symm
  have hC := hSplitC.bind_left (fun kemCoins =>
    sampleBytes32 >>= fun ss1 =>
    sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
    f { kemKeys  := kemKeys, ekSks := ekSks, kemCoins := kemCoins,
        randSs   := Function.update randSsBase k ss1 })
  simp only [bind_assoc, pure_bind] at hC
  refine hC.trans ?_
  refine evalDistEq_bind_right_of_mem_support _ fun kemCoins _ => ?_
  have hSplitR := (evalDist_sampleFinVec_split_at sampleBytes32 k).symm
  have hR := hSplitR.bind_left (fun randSs =>
    f { kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins, randSs := randSs })
  simpa only [bind_assoc, pure_bind] using hR

/-- **Hop 2 (`KemIndCca` + `KemDeltaCorrect`):** Replaces every real KEM shared secret on honest
PQSPK bundles (`H_0`) with independent uniform 32-byte shared secrets (`H_M`,
`M = S.N_spk_tot * S.N_send_tot`) via the single straight-line non-rewinding reduction
`hndlKemCcaRed S b A`. -/
theorem hop2_kemCca_bound (S : Setup) (P : Primitives) (δ : ℝ≥0∞)
    (hWf : WellFormedKemδ P) (hCorr : KemDeltaCorrect P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[hndlKemHybridExp S P 0 A.1].boolDist
      𝒟[hndlKemHybridExp S P (S.N_spk_tot * S.N_send_tot) A.1] ≤
      ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) *
        (KemIndCca P (hndlKemCcaRed S b A) + δ) := by
  by_cases hM : S.N_spk_tot * S.N_send_tot = 0
  · rw [hM]; simp
  · have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
    let M := S.N_spk_tot * S.N_send_tot
    -- Challenge-branch experiments conditioned on uniform index `k : Fin M`.
    let R : Bool → Fin M → ProbComp Bool := fun bChal k =>
      sampleRandom64 >>= fun seedStar =>
      let (pkStar, skStar) := P.kemKeyGen seedStar
      sampleCoins32 >>= fun rStar =>
      match P.kemEncaps pkStar rStar with
      | none => $ᵗ Bool
      | some (ss0, ctStar) =>
        sampleBytes32 >>= fun ss1 =>
        let ssStar := if bChal then ss0 else ss1
        let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
          if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)
        simulateQ (primBaseImpl P + decImpl) (hndlKemCcaRedBody S b A.1 k pkStar ctStar ssStar)
    -- Step 1: Identify `KemIndCca P (hndlKemCcaRed S b A)` with
    -- `𝒟[sampleFin M >>= R true].boolDist 𝒟[sampleFin M >>= R false]`.
    have hExpEq : kemIndCcaExp P (hndlKemCcaRed S b A) =ᵈ
        (do
          let bChal ← ($ᵗ Bool : ProbComp Bool)
          let z ← if bChal then (sampleFin (S.N_spk_tot * S.N_send_tot) >>= R true)
                  else (sampleFin (S.N_spk_tot * S.N_send_tot) >>= R false)
          pure (z == bChal)) := by
      unfold kemIndCcaExp hndlKemCcaRed
      simp only [hM, ↓reduceDIte]
      refine evalDistEq_bind_right_of_mem_support _ fun bChal _ => ?_
      have hBranch :
          (sampleKemKeyGen P >>= fun (pk, sk) =>
           sampleCoins32 >>= fun r =>
           match P.kemEncaps pk r with
           | some (ss0, ctStar) =>
             sampleBytes32 >>= fun ss1 =>
             let ssStar := if bChal then ss0 else ss1
             let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
               if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps sk ct)
             simulateQ (primBaseImpl P + decImpl)
               (embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
                hndlKemCcaRedBody S b A.1 k pk ctStar ssStar) >>= fun b' =>
             pure (b' == bChal)
           | _ => ($ᵗ Bool : ProbComp Bool)) =ᵈ
          ((sampleFin (S.N_spk_tot * S.N_send_tot) >>= R bChal) >>= fun z => pure (z == bChal)) := by
        unfold sampleKemKeyGen
        simp only [bind_assoc, pure_bind]
        have hInner : ∀ seedStar ∈ support sampleRandom64, ∀ rStar ∈ support sampleCoins32,
            (match P.kemEncaps (P.kemKeyGen seedStar).1 rStar with
             | some (ss0, ctStar) =>
               sampleBytes32 >>= fun ss1 =>
               let ssStar := if bChal then ss0 else ss1
               let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
                 if ct == ctStar || ct.length != kyberCtLen then pure none
                 else pure (P.kemDecaps (P.kemKeyGen seedStar).2 ct)
               simulateQ (primBaseImpl P + decImpl)
                 (embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
                  hndlKemCcaRedBody S b A.1 k (P.kemKeyGen seedStar).1 ctStar ssStar) >>= fun b' =>
               pure (b' == bChal)
             | _ => ($ᵗ Bool : ProbComp Bool)) =ᵈ
            (sampleFin (S.N_spk_tot * S.N_send_tot) >>= fun k =>
             match P.kemEncaps (P.kemKeyGen seedStar).1 rStar with
             | none => ($ᵗ Bool : ProbComp Bool) >>= fun z => pure (z == bChal)
             | some (ss0, ctStar) =>
               sampleBytes32 >>= fun ss1 =>
               let ssStar := if bChal then ss0 else ss1
               let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
                 if ct == ctStar || ct.length != kyberCtLen then pure none
                 else pure (P.kemDecaps (P.kemKeyGen seedStar).2 ct)
               simulateQ (primBaseImpl P + decImpl)
                 (hndlKemCcaRedBody S b A.1 k (P.kemKeyGen seedStar).1 ctStar ssStar) >>= fun z =>
               pure (z == bChal)) := by
          intro seedStar _ rStar hrStar
          have hPkLen : (P.kemKeyGen seedStar).1.length = 1568 :=
            (hWf.kemKeyGen_valid seedStar).1
          have hRLen : rStar.length = 32 := length_of_mem_support_sampleCoins32 hrStar
          have hSome := hWf.kemEncaps_isSome _ _ hPkLen hRLen
          cases hEnc : P.kemEncaps (P.kemKeyGen seedStar).1 rStar with
          | none => simp [hEnc] at hSome
          | some res =>
            simp only [simulateQ_bind, simulateQ_embedUnifTo, bind_assoc]
            exact evalDistEq_bind_bind_swap sampleBytes32 (sampleFin M) _
        refine (evalDistEq_bind_right_of_mem_support _ fun seedStar hSeed =>
          evalDistEq_bind_right_of_mem_support _ fun rStar hR => hInner seedStar hSeed rStar hR).trans ?_
        refine (evalDistEq_bind_right_of_mem_support _ fun seedStar _ =>
          evalDistEq_bind_bind_swap sampleCoins32 (sampleFin M) _).trans ?_
        refine (evalDistEq_bind_bind_swap sampleRandom64 (sampleFin M) _).trans ?_
        refine evalDistEq_bind_right_of_mem_support _ fun k _ => ?_
        dsimp only [R]
        simp only [bind_assoc]
        refine evalDistEq_bind_right_of_mem_support _ fun seedStar _ => ?_
        refine evalDistEq_bind_right_of_mem_support _ fun rStar _ => ?_
        cases P.kemEncaps (P.kemKeyGen seedStar).1 rStar with
        | none => rfl
        | some res => simp only [bind_assoc]; rfl
      cases bChal
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢
        exact hBranch
      · simp only [↓reduceIte] at hBranch ⊢
        exact hBranch
    have hCcaEq : KemIndCca P (hndlKemCcaRed S b A) =
        𝒟[sampleFin M >>= R true].boolDist 𝒟[sampleFin M >>= R false] := by
      unfold KemIndCca
      rw [hExpEq.evalDist_eq]
      exact boolBias_bind_uniformBool_beq_eq_boolDist (sampleFin M >>= R true) (sampleFin M >>= R false)
    -- Step 2: Exact match for `bChal = false`: `𝒟[R false k] = 𝒟[hndlKemHybridExp S P (k.val + 1) A.1]`.
    have hFalse : ∀ k : Fin M, 𝒟[R false k] = 𝒟[hndlKemHybridExp S P (k.val + 1) A.1] := by
      intro k
      apply EvalDistEq.evalDist_eq
      dsimp only [R]
      have hStep1 :
          (sampleRandom64 >>= fun seedStar =>
           let (pkStar, skStar) := P.kemKeyGen seedStar
           sampleCoins32 >>= fun rStar =>
           match P.kemEncaps pkStar rStar with
           | none => $ᵗ Bool
           | some (ss0, ctStar) =>
             sampleBytes32 >>= fun ss1 =>
             let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
               if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)
             simulateQ (primBaseImpl P + decImpl) (hndlKemCcaRedBody S b A.1 k pkStar ctStar ss1)) =ᵈ
          (sampleKemKeyGen P >>= fun (pkStar, skStar) =>
           sampleCoins32 >>= fun rStar =>
           sampleBytes32 >>= fun ss1 =>
           sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
           sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
           sampleFinVec M sampleCoins32 >>= fun kemCoinsBase =>
           sampleFinVec M sampleBytes32 >>= fun randSsBase =>
           hndlKemHybridExpAt S P (k.val + 1) A.1
             { kemKeys  := Function.update kemKeysBase (pairUnflat S k).1 (pkStar, skStar)
               ekSks    := ekSks
               kemCoins := Function.update kemCoinsBase k rStar
               randSs   := Function.update randSsBase k ss1 }) := by
        unfold sampleKemKeyGen
        simp only [bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun seedStar _ => ?_
        refine evalDistEq_bind_right_of_mem_support _ fun rStar hrStar => ?_
        have hSome := hWf.kemEncaps_isSome _ _ (hWf.kemKeyGen_valid seedStar).1
          (length_of_mem_support_sampleCoins32 hrStar)
        cases hEnc : P.kemEncaps (P.kemKeyGen seedStar).1 rStar with
        | none => simp [hEnc] at hSome
        | some res =>
          refine evalDistEq_bind_right_of_mem_support _ fun ss1 _ => ?_
          rw [simulateQ_hndlKemCcaRedBody]
          refine evalDistEq_bind_right_of_mem_support _ fun kemKeysBase _ => ?_
          refine evalDistEq_bind_right_of_mem_support _ fun ekSks _ => ?_
          refine evalDistEq_bind_right_of_mem_support _ fun kemCoinsBase _ => ?_
          refine evalDistEq_bind_right_of_mem_support _ fun randSsBase _ => ?_
          have hAt := evalDistEq_hndlKemCcaRedBody_at_tbl P b A k false res.1 res.2
            kemKeysBase ekSks kemCoinsBase randSsBase
            (P.kemKeyGen seedStar).1 (P.kemKeyGen seedStar).2 rStar ss1 hEnc
            (fun h => Bool.false_ne_true h |>.elim)
          simpa only [Bool.false_eq_true, ↓reduceIte] using hAt
      exact hStep1.trans (evalDistEq_split_sampleHndlTables P k (hndlKemHybridExpAt S P (k.val + 1) A.1))
    -- Step 3: δ-match for `bChal = true`: `𝒟[hndlKemHybridExp S P k.val A.1].boolDist 𝒟[R true k] ≤ δ`.
    have hTrue : ∀ k : Fin M,
        𝒟[hndlKemHybridExp S P k.val A.1].boolDist 𝒟[R true k] ≤ δ := by
      intro k
      let sampPair : ProbComp (Bytes × Bytes) :=
        sampleRandom64 >>= fun seedStar => sampleCoins32 >>= fun rStar => pure (seedStar, rStar)
      let fHyb : Bytes × Bytes → ProbComp Bool := fun (seedStar, rStar) =>
        let (pkStar, skStar) := P.kemKeyGen seedStar
        sampleBytes32 >>= fun ss1 =>
        sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
        sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        sampleFinVec M sampleCoins32 >>= fun kemCoinsBase =>
        sampleFinVec M sampleBytes32 >>= fun randSsBase =>
        hndlKemHybridExpAt S P k.val A.1
          { kemKeys  := Function.update kemKeysBase (pairUnflat S k).1 (pkStar, skStar)
            ekSks    := ekSks
            kemCoins := Function.update kemCoinsBase k rStar
            randSs   := Function.update randSsBase k ss1 }
      let fRed : Bytes × Bytes → ProbComp Bool := fun (seedStar, rStar) =>
        let (pkStar, skStar) := P.kemKeyGen seedStar
        match P.kemEncaps pkStar rStar with
        | none => $ᵗ Bool
        | some (ss0, ctStar) =>
          sampleBytes32 >>= fun ss1 =>
          let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
            if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)
          simulateQ (primBaseImpl P + decImpl) (hndlKemCcaRedBody S b A.1 k pkStar ctStar ss0)
      have hEqHyb : hndlKemHybridExp S P k.val A.1 =ᵈ (sampPair >>= fHyb) := by
        refine (evalDistEq_split_sampleHndlTables P k (hndlKemHybridExpAt S P k.val A.1)).symm.trans ?_
        unfold sampleKemKeyGen
        simp only [sampPair, fHyb, bind_assoc, pure_bind]
        rfl
      have hEqRed : R true k =ᵈ (sampPair >>= fRed) := by
        simp only [R, sampPair, fRed, bind_assoc, pure_bind, ↓reduceIte]
        rfl
      rw [hEqHyb.evalDist_eq, hEqRed.evalDist_eq]
      have hCouple := boolDist_bind_le_of_eq_outside_bad sampPair fHyb fRed
        (fun p => kemHonestExchangeFails P p.1 p.2) (fun p hp hOk => by
          simp only [sampPair, mem_support_bind_iff, mem_support_pure_iff] at hp
          rcases hp with ⟨seedStar, _, rStar, hrStar, rfl⟩
          have hSome := hWf.kemEncaps_isSome _ _ (hWf.kemKeyGen_valid seedStar).1
            (length_of_mem_support_sampleCoins32 hrStar)
          dsimp only [fHyb, fRed]
          cases hEnc : P.kemEncaps (P.kemKeyGen seedStar).1 rStar with
          | none => simp [hEnc] at hSome
          | some res =>
            have hDecStar : P.kemDecaps (P.kemKeyGen seedStar).2 res.2 = some res.1 := by
              unfold kemHonestExchangeFails at hOk
              rw [hEnc] at hOk
              simpa [decide_eq_false_iff_not] using hOk
            refine evalDistEq_bind_right_of_mem_support _ fun ss1 _ => ?_
            rw [simulateQ_hndlKemCcaRedBody]
            refine evalDistEq_bind_right_of_mem_support _ fun kemKeysBase _ => ?_
            refine evalDistEq_bind_right_of_mem_support _ fun ekSks _ => ?_
            refine evalDistEq_bind_right_of_mem_support _ fun kemCoinsBase _ => ?_
            refine evalDistEq_bind_right_of_mem_support _ fun randSsBase _ => ?_
            have hAt := evalDistEq_hndlKemCcaRedBody_at_tbl P b A k true res.1 res.2
              kemKeysBase ekSks kemCoinsBase randSsBase
              (P.kemKeyGen seedStar).1 (P.kemKeyGen seedStar).2 rStar ss1 hEnc
              (fun _ => hDecStar)
            simp only [↓reduceIte] at hAt
            exact hAt.symm)
      refine hCouple.trans ?_
      have hPrEq : (sampPair >>= fun p => pure (kemHonestExchangeFails P p.1 p.2)) =
          (do let seed ← sampleRandom64; let r ← sampleCoins32; pure (kemHonestExchangeFails P seed r)) := by
        simp [sampPair]
      rw [hPrEq]
      exact hCorr
    -- Step 4: Apply uniform-index hybrid telescope.
    have hTele := boolDist_uniformAvg_telescope M (fun i => hndlKemHybridExp S P i A.1)
      (R true) (R false) δ hTrue hFalse
    rwa [← hCcaEq] at hTele

end Computational.Proofs.Hndl.Pqxdh.Hop2KemCca



