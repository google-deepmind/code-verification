/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf and aEnc appear in shared WF/slice signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import SessionCompileParams/SessionSimHoles/SessCongrW appear in public slice signatures
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.ToMapsCongr

/-!
# Shared L2 Session Slice Witness Interfaces, `WFits`, and `SessionRAMLinkWAbs` (`Session/LinkSlices`)

**Not trusted.** Provides the zero-conflict 4-way slice assembly contract across `SC2`, `SC3`, `AR`,
and `SC4` for closing Lemma 2 (`SessionSecureAbstract`) and its shared L3/Main Session link:

1. **Query-guarded `AdvEqW` congruence metatheorem (`ImplWFitOn`, `advEqW_of_allGameQueries`) (§1)**:
   when `AllGameQueries Q_in X'` and `AdvEqW WFit X X'` hold (and `WFit t (dflt t)` holds on the
   default fallback answer), any `CoinUnif` stateful challenger `impl` only needs to preserve `Inv`
   and emit `WFit` answers **on queries satisfying `Q_in t`** (`ImplWFitOn Q_in`), proved via a
   sticky `bad : Bool` query-guard coupling.
2. **Layered intermediate query-bit-length caps (`sessionClassesAbs`) & `SessPresQueryFit` (§2)**:
   intersects `LinkInst.sessionClasses` with `AllGameQueriesFit` caps across `.f8`, `.df`, `.fs`,
   `.pub`, and `.slot` (`sessQueryMax*`), proving `1024 * w * (sessQueryMaxSlot ℓ n + 36 * ℓ + 2 ^ 25) < 2 ^ w`
   under `RAMWordWindow w`, `ℓ < 10 ^ 6`, and `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`.
3. **Concrete shared cross-lane `WFits` components (`sharedWF_fs`, `sharedWF_f8`, `sharedWF_df`) (§3)**:
   `sharedWF_fs` (agreed across `SC2`, `SC3`, `AR`) and `sharedWF_f8` (agreed across `SC3`, `AR`,
   including lossless `PartyState.vR` `∀ k > s.tcur, s.vR k = none` on `.cr`), with unconditional
   `none`-fallback lemmas (`sharedWF_fs_none`, `sharedWF_f8_none`, `sharedWF_df_none`).
4. **Abstract no-`.ok` link bundles (`SessionRAMLinkWAbs`, `SessionLinkHolesAbs`) & 4-slice combiner (§4–5)**:
   drops the dead/oversized uniform-`n` `.ok` (`boundHoles`) field, threads `ℓ < 10 ^ 6` and
   `2 * (q + 1) + 25002 < 2 ^ 32`, and combines `SpkOuterCoinSlice` (`SC4`), `FsSlice` (`SC2`),
   `Fig8Slice` (`SC3`), `OuterDFSlice` (`AR`), `SessPresNatFitRest` (`SC2`), and `SessPresQueryFit`
   (`SC4`) into `SessionLinkHolesAbs` and `SessionRAMLinkWAbs`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes Fig8Maps FsMaps SessAdv SessionMaps idsOf
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_fs)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SessPrimArgs SessionRAMFamily SlotG fsQ
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (AllGameQueriesFit BitCodec LawfulBitCodec OracleRangeCodec RAMWidthOK
  RAMWordWindow)
open ReductionDsl (FSAEADTag SMTag SMTagDF Sig Ty fig8SmIface fig8SmIfaceDF fsaeadHeaderIface)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.ClassesInst (Classes.inter SessPres.inter qbClasses
  qbClasses_adv qbClasses_refuse qbClasses_sessPres)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (Fig8RedParams OuterDFRedParams compileFig8Reds
  compileOuterDF)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (Fig8UnliftSimHoles
  OuterDFUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8DFAnsBack fig8DFOfQ fig8DFToQ
  fig8AnsBack fig8OfQ fig8ToQ fsHdrAnsBack fsHdrOfQ fsHdrToQ)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCompileCodeR compileFsRAMRedsR)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstSimRW)
open Computational.Proofs.WordRAM.Session.LinkInst (SessionFamilyParams
 SessionSimHoles compileSessionFamily compileSessionReds natFitClasses pos_of_ramWordWindow
 sessionClasses sessionClasses_adv sessionClasses_refuse)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes Fig8AgreeW Fig8CongrW
  FsAgreeW FsCongrW ImplWFit PrgEq SessAgreeW SessCongrW SessPres WFits advCoin wireGameFit)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (fig8ChallSim_pres_natFit
  fig8PrivRedB_pres_natFit fsPubRed_pres_natFit fsSlotSaltRed_pres_natFit fsSlotWireRed_pres_natFit
  outerChallSimDF_pres_natFit)
open Computational.Proofs.WordRAM.Session.SpkCompile (OuterCoinRedParams OuterCoinSimHoles
  SpkRedParams SpkSimHoles)
open Computational.Proofs.WordRAM.Session.ToMapsCongr (sessCongr_of_toMaps)

namespace Computational.Proofs.WordRAM.Session.LinkSlices

/-! ## 1. Query-guarded `AdvEqW` congruence metatheorem (`ImplWFitOn`, `advEqW_of_allGameQueries`) -/

section QueryGuardCongr

/-- `ImplWFit` restricted to game queries satisfying `Q_in`: when an adversary `X'` satisfies
`AllGameQueries Q_in X'` and `AdvEqW WFit X X'`, `advEqW_of_allGameQueries` upgrades `ImplWFitOn`
to full stateful distributional agreement without requiring `impl` to preserve `Inv` on out-of-class
queries `¬ Q_in t`. -/
structure ImplWFitOn {ι : Type} {W : OracleSpec ι}
    (Q_in : W.Domain → Prop) (WFit : ∀ t : W.Domain, W.Range t → Prop) {σ : Type}
    (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop) : Prop where
  coin_inv : ∀ (u : ℕ) (s : σ), Inv s →
    ∀ p ∈ support ((impl (.inl u)).run s), Inv p.2
  chal_fit_on : ∀ (t : W.Domain), Q_in t → ∀ (s : σ), Inv s →
    ∀ p ∈ support ((impl (.inr t)).run s), WFit t p.1 ∧ Inv p.2

open Classical in
/-- Sticky `bad : Bool` query-guarded wrapper around `impl`: behaves identically to `impl` while
`bad = false` and incoming game queries satisfy `Q_in`, and latches `bad = true` returning `dflt t`
without mutating `s` on the first out-of-class query. -/
@[expose] noncomputable def queryGuardImpl {ι : Type} {W : OracleSpec ι}
    (Q_in : W.Domain → Prop) (dflt : (t : W.Domain) → W.Range t) {σ : Type}
    (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + W) (StateT (σ × Bool) ProbComp) where
  toFun
  | .inl u => StateT.mk fun sb => (fun p => (p.1, (p.2, sb.2))) <$> (impl (.inl u)).run sb.1
  | .inr t => StateT.mk fun sb =>
      if !sb.2 && decide (Q_in t) then
        (fun p => (p.1, (p.2, false))) <$> (impl (.inr t)).run sb.1
      else
        pure (dflt t, (sb.1, true))

open Classical in
private theorem queryGuardImpl_coinUnif {ι : Type} {W : OracleSpec ι}
    (Q_in : W.Domain → Prop) (dflt : (t : W.Domain) → W.Range t) {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} (hc : CoinUnif (advCoin W) impl) :
    CoinUnif (advCoin W) (queryGuardImpl Q_in dflt impl) := by
  intro n ⟨s, bad⟩
  have hL : (simulateQ (queryGuardImpl Q_in dflt impl) (advCoin W n)).run (s, bad) =
      (fun p => (p.1, (p.2, bad))) <$> (impl (.inl n)).run s := by
    simp [advCoin, queryGuardImpl]
  have hR : (simulateQ impl (advCoin W n)).run s = (impl (.inl n)).run s := by
    simp [advCoin]
  rw [hL]
  have h1 := (hc n s).map (fun p : unifSpec.Range n × σ => (p.1, (p.2, bad)))
  have h2 : (fun p : unifSpec.Range n × σ => (p.1, (p.2, bad))) <$>
      ((fun u => (u, s)) <$> $[0..n]) = (fun u => (u, (s, bad))) <$> $[0..n] := by
    rw [Functor.map_map]
  rw [hR, h2] at h1
  exact h1

open Classical in
private theorem queryGuardImpl_wfit {ι : Type} {W : OracleSpec ι}
    {Q_in : W.Domain → Prop} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (dflt : (t : W.Domain) → W.Range t) (hdflt : ∀ t, WFit t (dflt t)) {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFitOn Q_in WFit impl Inv) :
    ImplWFit WFit (queryGuardImpl Q_in dflt impl) (fun sb => Inv sb.1) where
  coin_inv u := fun ⟨s, bad⟩ hs p hp => by
    change p ∈ support ((fun q => (q.1, (q.2, bad))) <$> (impl (.inl u)).run s) at hp
    rw [support_map, Set.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hFit.coin_inv u s hs q hq
  chal_fit t := fun ⟨s, bad⟩ hs p hp => by
    change p ∈ support (if (!bad && decide (Q_in t)) = true then
        (fun q => (q.1, (q.2, false))) <$> (impl (.inr t)).run s
      else pure (dflt t, (s, true))) at hp
    split_ifs at hp with hcond
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rw [support_map, Set.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hFit.chal_fit_on t hcond.2 s hs q hq
    · rw [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨hdflt t, hs⟩

open Classical in
private theorem queryGuardImpl_true_sticky {ι : Type} {W : OracleSpec ι}
    (Q_in : W.Domain → Prop) (dflt : (t : W.Domain) → W.Range t) {σ α : Type}
    (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + W) α) :
    ∀ (s : σ) (z : α × (σ × Bool)),
      z ∈ support ((simulateQ (queryGuardImpl Q_in dflt impl) oa).run (s, true)) →
        z.2.2 = true := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro s z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
  | query_bind qy k ih =>
      intro s z hz
      rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff] at hz
      obtain ⟨⟨u, s1, b1⟩, hu, hz⟩ := hz
      rcases qy with n | t
      · change (u, (s1, b1)) ∈ support ((fun q => (q.1, (q.2, true))) <$> (impl (.inl n)).run s)
          at hu
        rw [support_map, Set.mem_image] at hu
        obtain ⟨q, -, hqeq⟩ := hu
        cases hqeq
        exact ih q.1 q.2 z hz
      · have hG : (queryGuardImpl Q_in dflt impl (.inr t)).run (s, true) =
            pure (dflt t, (s, true)) := by
          simp [queryGuardImpl]
        rw [hG, support_pure, Set.mem_singleton_iff] at hu
        cases hu
        exact ih (dflt t) s z hz

open Classical in
private theorem queryGuardImpl_eq_of_allGameQueries {ι : Type} {W : OracleSpec ι}
    (Q_in : W.Domain → Prop) (dflt : (t : W.Domain) → W.Range t) {σ α : Type}
    (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + W) α) (hQ : AllGameQueries Q_in oa) :
    ∀ s : σ,
      (simulateQ (queryGuardImpl Q_in dflt impl) oa).run (s, false) =
        (fun p : α × σ => (p.1, (p.2, false))) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro s
      simp [simulateQ_pure, StateT.run_pure]
  | query_bind qy k ih =>
      intro s
      rcases qy with n | t
      · change ∀ r, AllGameQueries Q_in (k r) at hQ
        have hG : (queryGuardImpl Q_in dflt impl (.inl n)).run (s, false) =
            (fun q => (q.1, (q.2, false))) <$> (impl (.inl n)).run s := rfl
        rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, hG, bind_map_left,
          simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
        exact bind_congr fun p => ih p.1 (hQ p.1) p.2
      · change Q_in t ∧ ∀ r, AllGameQueries Q_in (k r) at hQ
        obtain ⟨ht, hcont⟩ := hQ
        have hG : (queryGuardImpl Q_in dflt impl (.inr t)).run (s, false) =
            (fun q => (q.1, (q.2, false))) <$> (impl (.inr t)).run s := by
          change (if (!false && decide (Q_in t)) = true then _ else _) = _
          simp [ht]
        rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, hG, bind_map_left,
          simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
        exact bind_congr fun p => ih p.1 (hcont p.1) p.2

private theorem probComp_support_nonempty {β : Type} (mx : ProbComp β) :
    ∃ x, x ∈ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind n k ih =>
      obtain ⟨x, hx⟩ := ih 0
      refine ⟨x, ?_⟩
      rw [mem_support_bind_iff]
      exact ⟨0, by simp, hx⟩

open Classical in
private theorem queryGuardImpl_eq_of_no_bad {ι : Type} {W : OracleSpec ι}
    (Q_in : W.Domain → Prop) (dflt : (t : W.Domain) → W.Range t) {σ α : Type}
    (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + W) α) :
    ∀ s : σ,
      (∀ z ∈ support ((simulateQ (queryGuardImpl Q_in dflt impl) oa).run (s, false)),
        z.2.2 = false) →
      (simulateQ (queryGuardImpl Q_in dflt impl) oa).run (s, false) =
        (fun p : α × σ => (p.1, (p.2, false))) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro s _
      simp [simulateQ_pure, StateT.run_pure]
  | query_bind qy k ih =>
      intro s hNoBad
      rcases qy with n | t
      · have hG : (queryGuardImpl Q_in dflt impl (.inl n)).run (s, false) =
            (fun q => (q.1, (q.2, false))) <$> (impl (.inl n)).run s := rfl
        rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, hG, bind_map_left,
          simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
        refine bind_congr_of_forall_mem_support _ fun p hp => ih p.1 p.2 fun z hz => hNoBad z ?_
        rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, hG, bind_map_left,
          mem_support_bind_iff]
        exact ⟨p, hp, hz⟩
      · have ht : Q_in t := by
          by_contra hnt
          have hG0 : (queryGuardImpl Q_in dflt impl (.inr t)).run (s, false) =
              pure (dflt t, (s, true)) := by
            change (if (!false && decide (Q_in t)) = true then _ else _) = _
            simp [hnt]
          obtain ⟨z, hz⟩ := probComp_support_nonempty
            ((simulateQ (queryGuardImpl Q_in dflt impl) (k (dflt t))).run (s, true))
          have htrue := queryGuardImpl_true_sticky Q_in dflt impl (k (dflt t)) s z hz
          have hmem : z ∈ support
              ((simulateQ (queryGuardImpl Q_in dflt impl)
                (liftM ((unifSpec + W).query (.inr t)) >>= k)).run (s, false)) := by
            rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, hG0, pure_bind]
            exact hz
          have hfalse := hNoBad z hmem
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse
        have hG : (queryGuardImpl Q_in dflt impl (.inr t)).run (s, false) =
            (fun q => (q.1, (q.2, false))) <$> (impl (.inr t)).run s := by
          change (if (!false && decide (Q_in t)) = true then _ else _) = _
          simp [ht]
        rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, hG, bind_map_left,
          simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
        refine bind_congr_of_forall_mem_support _ fun p hp => ih p.1 p.2 fun z hz => hNoBad z ?_
        rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, hG, bind_map_left,
          mem_support_bind_iff]
        exact ⟨p, hp, hz⟩

/-- **Query-guarded `AdvEqW` transfer (`ImplWFitOn` → stateful `=ᵈ`):**
when `AllGameQueries Q_in X'` and `AdvEqW WFit X X'` hold and `dflt` satisfies `WFit`, any
`CoinUnif` challenger `impl` satisfying `ImplWFitOn Q_in WFit impl Inv` (checked **only** on `Q_in`
queries!) yields `(simulateQ impl X).run s₀ =ᵈ (simulateQ impl X').run s₀`. -/
theorem advEqW_of_allGameQueries {ι : Type} {W : OracleSpec ι}
    {Q_in : W.Domain → Prop} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (dflt : (t : W.Domain) → W.Range t) (hdflt : ∀ t, WFit t (dflt t))
    {α σ : Type} {X X' : OracleComp (unifSpec + W) α}
    (hQ : AllGameQueries Q_in X') (hEq : AdvEqW WFit X X')
    (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop)
    (hc : CoinUnif (advCoin W) impl) (hFit : ImplWFitOn Q_in WFit impl Inv)
    (s₀ : σ) (hs₀ : Inv s₀) :
    (simulateQ impl X).run s₀ =ᵈ (simulateQ impl X').run s₀ := by
  classical
  let implG := queryGuardImpl Q_in dflt impl
  have hDistG : (simulateQ implG X).run (s₀, false) =ᵈ (simulateQ implG X').run (s₀, false) :=
    hEq (σ × Bool) implG (fun sb => Inv sb.1)
      (queryGuardImpl_coinUnif Q_in dflt hc)
      (queryGuardImpl_wfit dflt hdflt hFit)
      (s₀, false) hs₀
  have hRhsEq : (simulateQ implG X').run (s₀, false) =
      (fun p : α × σ => (p.1, (p.2, false))) <$> (simulateQ impl X').run s₀ :=
    queryGuardImpl_eq_of_allGameQueries Q_in dflt impl X' hQ s₀
  have hPrZeroRhs : Pr{let z ← (simulateQ implG X').run (s₀, false)}[z.2.2 = true] = 0 := by
    rw [OracleComp.prEvent_eq_zero_iff]
    intro z hz
    rw [hRhsEq, support_map, Set.mem_image] at hz
    obtain ⟨p, -, rfl⟩ := hz
    intro hc0
    exact Bool.noConfusion hc0
  have hPrZeroLhs : Pr{let z ← (simulateQ implG X).run (s₀, false)}[z.2.2 = true] = 0 :=
    (hDistG.prEvent_eq (fun z => z.2.2 = true)).trans hPrZeroRhs
  have hNoBadLhs : ∀ z ∈ support ((simulateQ implG X).run (s₀, false)), z.2.2 = false := by
    intro z hz
    have hnot := (OracleComp.prEvent_eq_zero_iff _ _).mp hPrZeroLhs z hz
    cases hb : z.2.2
    · rfl
    · exact absurd hb hnot
  have hLhsEq : (simulateQ implG X).run (s₀, false) =
      (fun p : α × σ => (p.1, (p.2, false))) <$> (simulateQ impl X).run s₀ :=
    queryGuardImpl_eq_of_no_bad Q_in dflt impl X s₀ hNoBadLhs
  rw [hLhsEq, hRhsEq] at hDistG
  have hMap := hDistG.map (fun z : α × (σ × Bool) => (z.1, z.2.1))
  have hId : ∀ M : ProbComp (α × σ),
      (fun z : α × (σ × Bool) => (z.1, z.2.1)) <$>
        ((fun p : α × σ => (p.1, (p.2, false))) <$> M) = M := fun M => by
    rw [Functor.map_map]
    exact id_map M
  rw [hId, hId] at hMap
  exact hMap

open Classical in
/-- Answer-clamping `QueryImpl` replacing any non-`WF_G` game answer with `dflt t`. -/
@[expose] noncomputable def clampAnsImpl {κ : Type} {G : OracleSpec κ}
    (dflt : (t : G.Domain) → G.Range t)
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) :
    QueryImpl (unifSpec + G) (OracleComp (unifSpec + G)) where
  toFun
  | .inl u => (query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _)
  | .inr t =>
      (fun y => if WF_G t y then y else dflt t) <$>
        (query (spec := unifSpec + G) (.inr t) : OracleComp (unifSpec + G) _)

open Classical in
/-- Clamp all game answers seen by `oa` to `WF_G` (falling back to `default` outside `WF_G`). -/
@[expose] noncomputable def clampAnsWF {κ : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] (WF_G : ∀ t : G.Domain, G.Range t → Prop)
    {α : Type} (oa : OracleComp (unifSpec + G) α) : OracleComp (unifSpec + G) α :=
  simulateQ (clampAnsImpl (fun _ => default) WF_G) oa

open Classical in
private theorem simulateQ_clampAnsWF_eq_of_implWFit {κ α σ : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop)
    {impl : QueryImpl (unifSpec + G) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WF_G impl Inv)
    (oa : OracleComp (unifSpec + G) α) {s : σ} (hs : Inv s) :
    (simulateQ impl oa).run s = (simulateQ impl (clampAnsWF WF_G oa)).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind q mx ih =>
      rcases q with u | t
      · have hRhs : simulateQ (clampAnsImpl (G := G) (fun _ => default) WF_G)
            (liftM ((unifSpec + G).query (.inl u)) >>= mx) =
            (liftM ((unifSpec + G).query (.inl u)) >>= fun v => clampAnsWF WF_G (mx v)) := by
          rw [simulateQ_bind, simulateQ_spec_query]; rfl
        rw [clampAnsWF, hRhs, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        refine bind_congr_of_forall_mem_support _ fun p hp => ?_
        have hInv' : Inv p.2 := hFit.coin_inv u s hs p hp
        exact ih p.1 hInv'
      · have hRhs : simulateQ (clampAnsImpl (G := G) (fun _ => default) WF_G)
            (liftM ((unifSpec + G).query (.inr t)) >>= mx) =
            (((fun y => if WF_G t y then y else default) <$>
              liftM ((unifSpec + G).query (.inr t))) >>= fun v => clampAnsWF WF_G (mx v)) := by
          rw [simulateQ_bind, simulateQ_spec_query]; rfl
        rw [clampAnsWF, hRhs, bind_map_left,
          simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        refine bind_congr_of_forall_mem_support _ fun p hp => ?_
        obtain ⟨hW, hInv'⟩ := hFit.chal_fit t s hs p hp
        simp only [hW, ↓reduceIte]
        exact ih p.1 hInv'

/-- `clampAnsWF WF_G oa` is `AdvEqW WF_G`-equivalent to `oa` (their runs against any
`ImplWFit WF_G` challenger are syntactically equal in `ProbComp`). -/
theorem advEqW_clampAnsWF {κ α : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) (oa : OracleComp (unifSpec + G) α) :
    AdvEqW WF_G oa (clampAnsWF WF_G oa) := by
  intro σ impl Inv _ hFit s₀ hs₀
  rw [simulateQ_clampAnsWF_eq_of_implWFit WF_G hFit oa hs₀]

open Classical in
/-- `clampAnsWF` preserves `IsQueryBoundP · P m` for any decidable query predicate `P` (including
both `(· matches Sum.inr _)` and `MakesAtMostQueries`). -/
theorem isQueryBoundP_clampAnsWF {κ α : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop)
    {P : (unifSpec + G).Domain → Prop} [DecidablePred P]
    (hCoin : ∀ u, ¬ P (.inl u))
    {oa : OracleComp (unifSpec + G) α} {m : ℕ}
    (hq : IsQueryBoundP oa P m) :
    IsQueryBoundP (clampAnsWF WF_G oa) P m := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => simp [clampAnsWF]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hq
      rcases q with u | t
      · have hC : clampAnsImpl (G := G) (fun _ => default) WF_G (.inl u) =
            liftM ((unifSpec + G).query (.inl u)) := rfl
        rw [clampAnsWF, simulateQ_bind, simulateQ_spec_query, hC]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (hCoin u), fun v => ih v (by simpa [hCoin u] using hq.2 v)⟩
      · have hC : clampAnsImpl (G := G) (fun _ => default) WF_G (.inr t) =
            (liftM ((unifSpec + G).query (.inr t)) >>=
              fun y => pure (if WF_G t y then y else default)) := by
          simp [clampAnsImpl, map_eq_bind_pure_comp]
        rw [clampAnsWF, simulateQ_bind, simulateQ_spec_query, hC, bind_assoc]
        simp only [pure_bind]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨hq.1, fun y => ih _ (hq.2 _)⟩

end QueryGuardCongr

/-! ## 2. Layered intermediate query-bit-length caps (`sessionClassesAbs`) & `SessPresQueryFit` -/

/-- Send-query (`.tr` / `.ch`) bit-length cap (`36 * ℓ + 2 ^ 20`) on `Fig8G` and `Fig8DFG`. -/
@[expose] def sessSendMaxF8 (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20

/-- Send-query (`.tr` / `.ch`) bit-length cap (`36 * ℓ + 2 ^ 20 + 2 ^ 16`) on `FsG`. -/
@[expose] def sessSendMaxFs (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20 + 2 ^ 16

/-- Send-query (`.tr` / `.ch`) bit-length cap (`36 * ℓ + 2 ^ 20 + 2 * 2 ^ 16`) on `FsPubG`. -/
@[expose] def sessSendMaxPub (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20 + 2 * 2 ^ 16

/-- Encrypt-query (`.enc`) bit-length cap (`36 * ℓ + 2 ^ 20 + 3 * 2 ^ 16`) on `SlotG`. -/
@[expose] def sessSendMaxSlot (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20 + 3 * 2 ^ 16

/-- Receive/corrupt query bit-length cap (`2 * n + 36 * ℓ + 2 ^ 22`) on `Fig8G` and `Fig8DFG`. -/
@[expose] def sessQueryMaxF8 (ℓ n : ℕ) : ℕ := 2 * n + 36 * ℓ + 2 ^ 22

/-- Receive/corrupt query bit-length cap (`2 * n + 36 * ℓ + 2 ^ 22 + 2 ^ 16`) on `FsG`. -/
@[expose] def sessQueryMaxFs (ℓ n : ℕ) : ℕ := 2 * n + 36 * ℓ + 2 ^ 22 + 2 ^ 16

/-- Receive/corrupt query bit-length cap (`4 * n + 72 * ℓ + 2 ^ 24`) on `FsPubG` (`pubRed` extracts
`lPubOf protoSignalCodec c.2` from `c`'s `SignalMessage` protobuf while keeping `c`, so
`|encode q_pub| ≤ 2 * |encode q_fs| + 512 ≤ 4 * n + 72 * ℓ + 2 ^ 24`). -/
@[expose] def sessQueryMaxPub (ℓ n : ℕ) : ℕ := 4 * n + 72 * ℓ + 2 ^ 24

/-- Decrypt query bit-length cap (`4 * n + 72 * ℓ + 2 ^ 24 + 2 ^ 16`) on `SlotG`. -/
@[expose] def sessQueryMaxSlot (ℓ n : ℕ) : ℕ := 4 * n + 72 * ℓ + 2 ^ 24 + 2 ^ 16

/-- Under `RAMWordWindow w` (`64 ≤ w ≤ 192`), `ℓ < 10 ^ 6`, and
`RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, `sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16`
fits in `< 2 ^ w` with a `1024 * w` factor of headroom (proved via a `7/8 + 1/8` split of `2 ^ w`,
since `1024 * 4 * 8 = 32768 ≤ 7 * 6145 = 43015` and
`8 * 1024 * 192 * (120 * 10 ^ 6 + 2 ^ 26) < 2 ^ 64`). -/
theorem sessQueryMaxSlot_fits_headroom48 {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w := by
  unfold RAMWidthOK at hW
  have hlt : Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w := by omega
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hlt
  have hSub : 3 * (n + 1) ≤ (q + 2 + 1) * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (by omega)
  have hTimeGe : 3072 * (n + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax MainSecurity.RAMBound.ramTime MainSecurity.RAMBound.ramQueryIOK
    omega
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hPart1 : (1024 * w * (4 * n)) * 8 ≤
      7 * ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) := by
    nlinarith
  have hPart2Le : 1024 * w * (120 * ℓ + 2 ^ 24 + 2 ^ 16 + 2 ^ 25 + 2 ^ 16) ≤
      1024 * 192 * (120 * 10 ^ 6 + 2 ^ 24 + 2 ^ 16 + 2 ^ 25 + 2 ^ 16) := by
    refine Nat.mul_le_mul (by omega) ?_
    have : 2 ^ 24 + 2 ^ 16 + 2 ^ 25 + 2 ^ 16 = 50462720 := by norm_num
    have : 10 ^ 6 = 1000000 := by norm_num
    omega
  have hPart2W : (1024 * w * (120 * ℓ + 2 ^ 24 + 2 ^ 16 + 2 ^ 25 + 2 ^ 16)) * 8 < 2 ^ w :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (Nat.mul_le_mul_right 8 hPart2Le) (by norm_num))
      (Nat.pow_le_pow_right (by decide) hw64)
  clear hPart2Le
  have hSplit : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) =
      1024 * w * (4 * n) + 1024 * w * (120 * ℓ + 2 ^ 24 + 2 ^ 16 + 2 ^ 25 + 2 ^ 16) := by
    unfold sessQueryMaxSlot; ring
  rw [hSplit]
  have hSum8 :
      (1024 * w * (4 * n) + 1024 * w * (120 * ℓ + 2 ^ 24 + 2 ^ 16 + 2 ^ 25 + 2 ^ 16)) * 8 <
      7 * 2 ^ w + 2 ^ w := by
    linarith
  linarith

theorem sessQueryMaxSlot_fits_headroom {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    1024 * w * (sessQueryMaxSlot ℓ n + 36 * ℓ + 2 ^ 25) < 2 ^ w := by
  have h := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hle : sessQueryMaxSlot ℓ n + 36 * ℓ + 2 ^ 25 ≤
      sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (1024 * w) hle) h

/-- Per-tag query bit-length predicate on `Fig8G Pt ℓ`: `.tr`/`.ch` capped at `sessSendMaxF8 ℓ`
(`n`-independent), `.dl`/`.ij`/`.cr` capped at `sessQueryMaxF8 ℓ n`. -/
@[expose] def fig8QueryFit {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) : (Fig8G Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl _))) => (BitCodec.encode q).length ≤ sessSendMaxF8 ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxF8 ℓ n

/-- Per-tag query bit-length predicate on `Fig8DFG Pt ℓ`: `.tr`/`.ch` capped at `sessSendMaxF8 ℓ`,
other tags capped at `sessQueryMaxF8 ℓ n`. -/
@[expose] def fig8DFQueryFit {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) : (Fig8DFG Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl (.inl _)))) => (BitCodec.encode q).length ≤ sessSendMaxF8 ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxF8 ℓ n

/-- Per-tag query bit-length predicate on `FsG Pt ℓ`: `.tr`/`.ch` capped at `sessSendMaxFs ℓ`
(`+ 2 ^ 16` above `sessSendMaxF8`), other tags capped at `sessQueryMaxFs ℓ n`. -/
@[expose] def fsQueryFit {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) : (FsG Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl (.inl _)))) => (BitCodec.encode q).length ≤ sessSendMaxFs ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxFs ℓ n

/-- Per-tag query bit-length predicate on `FsPubG Pt ℓ`: `.tr`/`.ch` capped at `sessSendMaxPub ℓ`
(`+ 2 * 2 ^ 16` above `sessSendMaxF8`), other tags capped at `sessQueryMaxPub ℓ n`. -/
@[expose] def pubQueryFit {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) : (FsPubG Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl (.inl _)))) => (BitCodec.encode q).length ≤ sessSendMaxPub ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxPub ℓ n

/-- Per-tag query bit-length predicate on `SlotG Pt ℓ`: `.enc` capped at `sessSendMaxSlot ℓ`
(`+ 3 * 2 ^ 16` above `sessSendMaxF8`), `.dec` capped at `sessQueryMaxSlot ℓ n`. -/
@[expose] def slotQueryFit {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) : (SlotG Pt ℓ).Domain → Prop
  | q@(.inl _) => (BitCodec.encode q).length ≤ sessSendMaxSlot ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxSlot ℓ n

private theorem allGameQueries_imp_fit {κ : Type} {G : OracleSpec κ} [BitCodec G.Domain]
    {P : G.Domain → Prop} {B : ℕ} (hP : ∀ q, P q → (BitCodec.encode q).length ≤ B)
    {α : Type} {oa : OracleComp (unifSpec + G) α} (h : AllGameQueries P oa) :
    AllGameQueriesFit B oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind q mx ih =>
      rcases q with u | t
      · exact fun v => ih v (h v)
      · exact ⟨hP t h.1, fun v => ih v (h.2 v)⟩

theorem fig8QueryFit_imp_allGameQueriesFit {Pt : Type} [BitCodec Pt] {ℓ n : ℕ} {α : Type}
    {oa : OracleComp (unifSpec + Fig8G Pt ℓ) α} (h : AllGameQueries (fig8QueryFit ℓ n) oa) :
    AllGameQueriesFit (sessQueryMaxF8 ℓ n) oa :=
  allGameQueries_imp_fit
    (fun q hq => by
      rcases q with (((_ | _) | _) | _) | _ <;>
        { simp only [fig8QueryFit, sessSendMaxF8, sessQueryMaxF8] at hq ⊢; omega })
    h

theorem fig8DFQueryFit_imp_allGameQueriesFit {Pt : Type} [BitCodec Pt] {ℓ n : ℕ} {α : Type}
    {oa : OracleComp (unifSpec + Fig8DFG Pt ℓ) α} (h : AllGameQueries (fig8DFQueryFit ℓ n) oa) :
    AllGameQueriesFit (sessQueryMaxF8 ℓ n) oa :=
  allGameQueries_imp_fit
    (fun q hq => by
      rcases q with (((((_ | _) | _) | _) | _) | _) <;>
        { simp only [fig8DFQueryFit, sessSendMaxF8, sessQueryMaxF8] at hq ⊢; omega })
    h

/-- Equal-public-part invariant on `Fig8G` `.ch` queries (`m0.1 = m1.1`), emitted by `simFig8`
(`semSendHook`) and preserved by `challSim` (which emits no `.ch`) and `privRedB` (so duplicating
`mb.1` in `lBlank ℓ mb` preserves encoded bit-length with zero growth). -/
@[expose] def fig8EqualPubChall {Pt : Type} {ℓ : ℕ} : (Fig8G Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inr (_, m0, m1, _)))) => m0.1 = m1.1
  | _ => True

/-- Intermediate game-query bit-length & structural invariant bundle (`sess` is already covered by
`qbClasses.sess`, `f8` carries `fig8EqualPubChall`, `.tr`/`.ch`/`.enc` send queries carry the
`n`-independent `+ 2 ^ 16` progressive ladder `sessSendMax*`, receive/corrupt queries carry
`sessQueryMax*`, and all 5 intermediate games carry `natFieldsFit 60` `< 2 ^ 60` matching
`sharedWF_f8`/`sharedWF_df`'s `2 ^ 60` answer bound so downward query forwarding preserves
`< 2 ^ 60` and `+ 1` index arithmetic never overflows `2 ^ 64`). -/
@[expose] def queryFitClasses (Pt : Type) [BitCodec Pt] [Zero Pt] (ℓ n : ℕ) : Classes Pt ℓ where
  sess _ := True
  f8 X := AllGameQueries (fig8QueryFit ℓ n) X ∧
    AllGameQueries fig8EqualPubChall X ∧ (natFitClasses Pt ℓ 60).f8 X
  df X := AllGameQueries (fig8DFQueryFit ℓ n) X ∧ (natFitClasses Pt ℓ 60).df X
  fs X := AllGameQueries (fsQueryFit ℓ n) X ∧ (natFitClasses Pt ℓ 60).fs X
  pub X := AllGameQueries (pubQueryFit ℓ n) X ∧ (natFitClasses Pt ℓ 60).pub X
  slot X := AllGameQueries (slotQueryFit ℓ n) X ∧ (natFitClasses Pt ℓ 60).slot X
  prfFam _ := True

/-- **Full abstract adversary classes (`sessionClassesAbs`):** `qbClasses` ∩ `natFitClasses` ∩
`queryFitClasses`, bounding query counts, `.nat` leaves `< 2 ^ w`, AND encoded query bit-lengths
across all 6 games (`SessG`, `Fig8G`, `Fig8DFG`, `FsG`, `FsPubG`, `SlotG`). -/
@[expose] def sessionClassesAbs (Pt : Type) [BitCodec Pt] [Zero Pt] (ℓ w n q : ℕ) : Classes Pt ℓ :=
  Classes.inter (sessionClasses Pt ℓ w n q) (queryFitClasses Pt ℓ n)

theorem sessionClassesAbs_adv {Pt : Type} [BitCodec Pt] [Zero Pt] (ℓ w n q : ℕ)
    (X : SessAdv ℓ) (hq : MakesAtMostQueries X q) (hfit : AllGameQueriesFit n X) :
    (sessionClassesAbs Pt ℓ w n q).sess X :=
  ⟨sessionClasses_adv ℓ w n q X hq hfit, trivial⟩

theorem sessionClassesAbs_refuse {Pt : Type} [BitCodec Pt] [Zero Pt] (ℓ w n q : ℕ)
    (X : SessAdv ℓ) (h : (sessionClassesAbs Pt ℓ w n q).sess X) :
    (sessionClassesAbs Pt ℓ w n q).sess (refuseCorrB0 X) :=
  ⟨sessionClasses_refuse ℓ w n q X h.1, trivial⟩

/-- Strict `.nat`-leaf `< 2 ^ w` preservation across the 8 downstream reductions (`multiRed`,
`multiRedAuth`, `redFSAuth`, `redFSPriv`, `redFSPrivCoin`, `B_fs2`, `B_fs3`, `B_fs_u`; note the
6 self-loops/`pubRed` are already proved unconditionally in `SessPresNatFitProofs`, while `simFig8`
and `simDeliverForge` are proved after `clampAnsWF` in `SessPresSimClamped`). -/
structure SessPresNatFitStrict8 {Pt : Type} [Zero Pt] (ℓ w n qep q : ℕ)
    (M' : SessionMaps Pt ℓ) : Prop where
  multiRed : ∀ la X, (sessionClasses Pt ℓ w n q).pub X →
    (natFitClasses Pt ℓ w).slot (M'.fs.multiRed la X)
  multiRedAuth : ∀ la X, (sessionClasses Pt ℓ w n q).pub X →
    (natFitClasses Pt ℓ w).slot (M'.fs.multiRedAuth la X)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q + 1, ∀ stage la X, (sessionClasses Pt ℓ w n q).f8 X →
        (natFitClasses Pt ℓ w).fs (M'.fig8.redFSAuth stage la j tL t X)
  redFSPriv : ∀ i < (qep + 1) + 1, ∀ X, (sessionClasses Pt ℓ w n q).f8 X →
    (natFitClasses Pt ℓ w).fs (M'.fig8.redFSPriv i X)
  redFSPrivCoin : ∀ i < (qep + 1) + 1, ∀ X, (sessionClasses Pt ℓ w n q).f8 X →
    (natFitClasses Pt ℓ w).fs (M'.fig8.redFSPrivCoin i X)
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClasses Pt ℓ w n q).df X →
      (natFitClasses Pt ℓ w).fs (M'.B_fs stage la j (some (t - 2)) t X)
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClasses Pt ℓ w n q).df X →
      (natFitClasses Pt ℓ w).fs (M'.B_fs stage la j (some (t - 3)) t X)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q, ∀ stage la X, (sessionClasses Pt ℓ w n q).df X →
        (natFitClasses Pt ℓ w).fs (M'.B_fs_u stage la j tL par t X)

/-- Strict query-bit-length preservation across the 14 downstream reductions on `sessionClassesAbs`
inputs (`simFig8` and `simDeliverForge` are handled after `clampAnsWF` in `SessPresSimClamped`). -/
structure SessPresQueryFit14 {Pt : Type} [BitCodec Pt] [Zero Pt] (ℓ w n qep q : ℕ)
    (M' : SessionMaps Pt ℓ) : Prop where
  pubRed : ∀ X, (sessionClassesAbs Pt ℓ w n q).fs X →
    (queryFitClasses Pt ℓ n).pub (M'.fs.pubRed X)
  multiRed : ∀ la X, (sessionClassesAbs Pt ℓ w n q).pub X →
    (queryFitClasses Pt ℓ n).slot (M'.fs.multiRed la X)
  multiRedAuth : ∀ la X, (sessionClassesAbs Pt ℓ w n q).pub X →
    (queryFitClasses Pt ℓ n).slot (M'.fs.multiRedAuth la X)
  slotSaltRed : ∀ j < fsSlotCount (fsQ q), ∀ X, (sessionClassesAbs Pt ℓ w n q).slot X →
    (queryFitClasses Pt ℓ n).slot (M'.fs.slotSaltRed (slotToHybridHopIndex (fsQ q) j) X)
  slotWireRed : ∀ j < fsSlotCount (fsQ q), ∀ X, (sessionClassesAbs Pt ℓ w n q).slot X →
    (queryFitClasses Pt ℓ n).slot (M'.fs.slotWireRed (slotToHybridHopIndex (fsQ q) j) X)
  challSim : ∀ X, (sessionClassesAbs Pt ℓ w n q).f8 X →
    (queryFitClasses Pt ℓ n).f8 (M'.fig8.challSim X)
  privRedB : ∀ i < (qep + 1) + 1, ∀ X, (sessionClassesAbs Pt ℓ w n q).f8 X →
    (queryFitClasses Pt ℓ n).f8 (M'.fig8.privRedB i X)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q + 1, ∀ stage la X, (sessionClassesAbs Pt ℓ w n q).f8 X →
        (queryFitClasses Pt ℓ n).fs (M'.fig8.redFSAuth stage la j tL t X)
  redFSPriv : ∀ i < (qep + 1) + 1, ∀ X, (sessionClassesAbs Pt ℓ w n q).f8 X →
    (queryFitClasses Pt ℓ n).fs (M'.fig8.redFSPriv i X)
  redFSPrivCoin : ∀ i < (qep + 1) + 1, ∀ X, (sessionClassesAbs Pt ℓ w n q).f8 X →
    (queryFitClasses Pt ℓ n).fs (M'.fig8.redFSPrivCoin i X)
  challSimDF : ∀ X, (sessionClassesAbs Pt ℓ w n q).df X →
    (queryFitClasses Pt ℓ n).df (M'.challSimDF X)
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClassesAbs Pt ℓ w n q).df X →
      (queryFitClasses Pt ℓ n).fs (M'.B_fs stage la j (some (t - 2)) t X)
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClassesAbs Pt ℓ w n q).df X →
      (queryFitClasses Pt ℓ n).fs (M'.B_fs stage la j (some (t - 3)) t X)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q, ∀ stage la X, (sessionClassesAbs Pt ℓ w n q).df X →
        (queryFitClasses Pt ℓ n).fs (M'.B_fs_u stage la j tL par t X)

/-! ## 3. Shared cross-lane `WFits` components (`sharedWF_fs`, `sharedWF_f8`, `sharedWF_df`) -/

/-- Per-tag encoded answer bit-length ceiling on `FsG Pt ℓ` (agreed across `SC2`, `SC3`, `AR`:
`.tr | .ch` ciphertexts are `n`-independent `48 * ℓ + 2 ^ 25` so `s0.trans`/`encMsgs` entries never
scale with `n`, while `.dl | .ij` keep `2 * n` because `pubRedImpl` echoes adversarial `pubOf c` on
post-corruption `.inject`). -/
@[expose] def fsAnsCap (ℓ q n : ℕ) : FSAEADTag → ℕ
  | .cs => 2 ^ 12
  | .cr => 2 ^ 25 * (fsQ q + 1)
  | .tr | .ch => 48 * ℓ + 2 ^ 25
  | .dl | .ij => 2 * n + 48 * ℓ + 2 ^ 25

/-- Per-tag encoded answer bit-length ceiling on `Fig8G Pt ℓ` (`SC3` + `AR` `simFig8`; `.cr` uses
`2 ^ 28 * (q + 2)` so `redFS*`/`B_fs*` embed `fsAnsCap .cr ≤ 2 ^ 26 * q + 3 * 2 ^ 25` plus `≤ 25000 * q`
local skipped keys with plenty of margin, `.tr | .ch` is `n`-independent `48 * ℓ + 2 ^ 25 + 2 ^ 16`,
and `.dl | .ij` adds `+ 2 ^ 16` above `fsAnsCap` for prepending `BitCodec.encode hdr` /
`true :: BitCodec.encode t`). -/
@[expose] def fig8AnsCap (ℓ q n : ℕ) : SMTag → ℕ
  | .cr => 2 ^ 28 * (q + 2)
  | .tr | .ch => 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .dl | .ij => 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16

/-- Per-tag encoded answer bit-length ceiling on `Fig8DFG Pt ℓ` (default for `AR`, with `+ 2 ^ 16`
above `fsAnsCap`, `n`-independent `48 * ℓ + 2 ^ 25 + 2 ^ 16` on `.tr | .ch`, and `2 * n` retained on
`.dl | .ij | .df` since `deliverForgeE` echoes adversarial `lPubOf` on trivial epochs). -/
@[expose] def fig8DFAnsCap (ℓ q n : ℕ) : SMTagDF → ℕ
  | .cr => 2 ^ 28 * (q + 2)
  | .tr | .ch => 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .dl | .ij | .df => 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16

/-- Structural `.nat`-leaf upper bound `< B` across all DSL types, recursing into `.tbl` entries as
well as `.opt`/`.prod`/`.sum`/`.list` (bounding `rs.lastIndex` and `skippedKeys` `.1` inside
`PartyState.vR` on `.cr` answers so `+ 1` / `+ 25001` never overflows `2 ^ 64`). -/
@[expose] def NatLeavesLt {S : Sig} (B : ℕ) : (t : Ty S) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ => True
  | .nat, m => m < B
  | .opt _, none => True
  | .opt t, some a => NatLeavesLt B t a
  | .prod t u, v => NatLeavesLt B t v.1 ∧ NatLeavesLt B u v.2
  | .sum t _, .inl a => NatLeavesLt B t a
  | .sum _ u, .inr b => NatLeavesLt B u b
  | .list t, l => ∀ a ∈ l, NatLeavesLt B t a
  | .tbl t, f => ∀ k, NatLeavesLt B t (f k)

/-- **Shared cross-lane `WF.fs` invariant (`FsG Pt ℓ`):** `ValFitsW w` and `NatLeavesLt (2 ^ 58)` on
the decoded DSL value plus the per-tag `fsAnsCap ℓ q n` bit-length bound. -/
@[expose] def sharedWF_fs (Pt : Type) [BitCodec Pt] [SampleableType Pt] (ℓ w n q : ℕ)
    (t : (FsG Pt ℓ).Domain) (y : (FsG Pt ℓ).Range t) : Prop :=
  (∀ g x (h : t = fsHdrToQ ℓ Pt g x),
    ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod g) (fsHdrAnsBack ℓ Pt g x (h ▸ y))) ∧
  ((OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode y).length ≤
    fsAnsCap ℓ q n (fsHdrOfQ ℓ Pt t).1 ∧
  (∀ g x (h : t = fsHdrToQ ℓ Pt g x),
    NatLeavesLt (2 ^ 58) ((fsaeadHeaderIface ℓ Pt).cod g) (fsHdrAnsBack ℓ Pt g x (h ▸ y)))

/-- **Shared cross-lane `WF.f8` invariant (`Fig8G Pt ℓ`):** `ValFitsW w` and `NatLeavesLt (2 ^ 60)`
on the decoded DSL value, the per-tag `fig8AnsCap ℓ q n` bit-length bound, and lossless
`PartyState.vR` (`s.vR k = none` for `k > s.tcur`) on `.cr` answers. -/
@[expose] def sharedWF_f8 (Pt : Type) [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (t : (Fig8G Pt ℓ).Domain) (y : (Fig8G Pt ℓ).Range t) : Prop :=
  (∀ g x (h : t = fig8ToQ ℓ Pt g x),
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod g) (fig8AnsBack ℓ Pt g x (h ▸ y))) ∧
  ((OracleRangeCodec.codec (G := Fig8G Pt ℓ) t).encode y).length ≤
    fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 ∧
  (match t, y with
  | .inr _, some s => ∀ k > s.tcur, s.vR k = none
  | _, _ => True) ∧
  (∀ g x (h : t = fig8ToQ ℓ Pt g x),
    NatLeavesLt (2 ^ 60) ((fig8SmIface ℓ Pt).cod g) (fig8AnsBack ℓ Pt g x (h ▸ y)))

/-- Ready-to-use default `WF.df` invariant (`Fig8DFG Pt ℓ`) for `AR`'s `OuterDFSlice`. -/
@[expose] def sharedWF_df (Pt : Type) [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (t : (Fig8DFG Pt ℓ).Domain) (y : (Fig8DFG Pt ℓ).Range t) : Prop :=
  (∀ g x (h : t = fig8DFToQ ℓ Pt g x),
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod g) (fig8DFAnsBack ℓ Pt g x (h ▸ y))) ∧
  ((OracleRangeCodec.codec (G := Fig8DFG Pt ℓ) t).encode y).length ≤
    fig8DFAnsCap ℓ q n (fig8DFOfQ ℓ Pt t).1 ∧
  (match t, y with
  | .inl (.inr _), some s => ∀ k > s.tcur, s.vR k = none
  | _, _ => True) ∧
  (∀ g x (h : t = fig8DFToQ ℓ Pt g x),
    NatLeavesLt (2 ^ 60) ((fig8SmIfaceDF ℓ Pt).cod g) (fig8DFAnsBack ℓ Pt g x (h ▸ y)))

/-- Fallback `OracleRangeCodec.dflt t` (`none`) satisfies `sharedWF_fs` for every `t` (ready for
`advEqW_of_allGameQueries`). -/
theorem sharedWF_fs_dflt {Pt : Type} [BitCodec Pt] [SampleableType Pt] (ℓ w n q : ℕ)
    (t : (FsG Pt ℓ).Domain) :
    sharedWF_fs Pt ℓ w n q t (OracleRangeCodec.dflt (G := FsG Pt ℓ) t) := by
  refine ⟨fun g x h => by subst h; cases g <;> exact trivial, ?_,
    fun g x h => by subst h; cases g <;> exact trivial⟩
  rcases t with (((((⟨h, p, m⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h, c⟩) | ⟨h, c⟩) <;>
    { dsimp only [fsHdrOfQ, OracleRangeCodec.dflt, OracleRangeCodec.codec, fsAnsCap]
      change 1 ≤ _
      omega }

/-- Fallback `OracleRangeCodec.dflt t` (`none`) satisfies `sharedWF_f8` for every `t`. -/
theorem sharedWF_f8_dflt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    sharedWF_f8 Pt ℓ w n q t (OracleRangeCodec.dflt (G := Fig8G Pt ℓ) t) := by
  refine ⟨fun g x h => by subst h; cases g <;> exact trivial, ?_, ?_,
    fun g x h => by subst h; cases g <;> exact trivial⟩
  · rcases t with ((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;>
      { dsimp only [fig8OfQ, OracleRangeCodec.dflt, OracleRangeCodec.codec, fig8AnsCap]
        change 1 ≤ _
        omega }
  · rcases t with ((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;>
      exact trivial

/-- Fallback `OracleRangeCodec.dflt t` (`none`) satisfies `sharedWF_df` for every `t`. -/
theorem sharedWF_df_dflt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (t : (Fig8DFG Pt ℓ).Domain) :
    sharedWF_df Pt ℓ w n q t (OracleRangeCodec.dflt (G := Fig8DFG Pt ℓ) t) := by
  refine ⟨fun g x h => by subst h; cases g <;> exact trivial, ?_, ?_,
    fun g x h => by subst h; cases g <;> exact trivial⟩
  · rcases t with (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) |
        ⟨p, c1, c2⟩) <;>
      { dsimp only [fig8DFOfQ, OracleRangeCodec.dflt, OracleRangeCodec.codec, fig8DFAnsCap]
        change 1 ≤ _
        omega }
  · rcases t with (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) |
        ⟨p, c1, c2⟩) <;>
      exact trivial

/-! ## 4. `AdvEqW`-relaxed classes (`relaxClassesWF`), `SessionRAMLinkWAbs`, and `SessionLinkHolesAbs` -/

/-- Clamped `.nat`-leaf and query-bit-length preservation for `simFig8` and `simDeliverForge`:
because non-`WF` `.tr`/`.ch` challenger answers `some c_bad` with `c_bad.2.1 ≥ 2 ^ w` can be stored
in `sC.base.honest` and re-emitted on `.deliver`, strict `sessionClassesAbs.{f8, df}` holds after
clamping game answers to `WF_f8` / `WF_df` via `clampAnsWF` (`AdvEqW`-equivalent to `M'.sim* X`). -/
structure SessPresSimClamped {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (M' : SessionMaps Pt ℓ) : Prop where
  simFig8 : ∀ (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop),
    (∀ t y, WF_f8 t y → sharedWF_f8 Pt ℓ w n q t y) →
    ∀ X, (sessionClassesAbs Pt ℓ w n q).sess X →
      (natFitClasses Pt ℓ w).f8 (clampAnsWF WF_f8 (M'.simFig8 X)) ∧
        (queryFitClasses Pt ℓ n).f8 (clampAnsWF WF_f8 (M'.simFig8 X))
  simDeliverForge : ∀ (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop),
    (∀ t y, WF_df t y → sharedWF_df Pt ℓ w n q t y) →
    ∀ X, (sessionClassesAbs Pt ℓ w n q).sess X →
      (natFitClasses Pt ℓ w).df (clampAnsWF WF_df (M'.simDeliverForge X)) ∧
        (queryFitClasses Pt ℓ n).df (clampAnsWF WF_df (M'.simDeliverForge X))

/-- Relax all 5 intermediate game classes (`.f8`, `.df`, `.fs`, `.pub`, `.slot`) of a strict class
`K` up to `AdvEqW WF.*`, keeping `.sess` and `.prfFam` unchanged. -/
@[expose] def relaxClassesWF {Pt : Type} {ℓ : ℕ} (WF : WFits Pt ℓ) (K : Classes Pt ℓ) :
    Classes Pt ℓ where
  sess := K.sess
  f8 X := ∃ X', AdvEqW WF.f8 X X' ∧ K.f8 X'
  df X := ∃ X', AdvEqW WF.df X X' ∧ K.df X'
  fs X := ∃ X', AdvEqW WF.fs X X' ∧ K.fs X'
  pub X := ∃ X', AdvEqW WF.pub X X' ∧ K.pub X'
  slot X := ∃ X', AdvEqW WF.slot X X' ∧ K.slot X'
  prfFam := K.prfFam

/-- `OuterDF` 10-field congruence slice of `MapsCongr.SessCongrW` (owned by `AR`). -/
structure OuterDFCongrW {Pt : Type} {ℓ : ℕ} (WF : WFits Pt ℓ) (K : Classes Pt ℓ) (qep q : ℕ)
    (M : SessionMaps Pt ℓ) : Prop where
  challSimDF : ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
    AdvEqW WF.df (M.challSimDF X) (M.challSimDF X')
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
    AdvEq (M.B_cka (some (t - 2)) t X) (M.B_cka (some (t - 2)) t X')
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
    AdvEq (M.B_prng (some (t - 2)) t X) (M.B_prng (some (t - 2)) t X')
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ {X X'}, K.df X' →
    AdvEqW WF.df X X' →
      AdvEqW WF.fs (M.B_fs stage la j (some (t - 2)) t X) (M.B_fs stage la j (some (t - 2)) t X')
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
    AdvEq (M.B_cka (some (t - 3)) t X) (M.B_cka (some (t - 3)) t X')
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
    AdvEq (M.B_prng (some (t - 3)) t X) (M.B_prng (some (t - 3)) t X')
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ {X X'}, K.df X' →
    AdvEqW WF.df X X' →
      AdvEqW WF.fs (M.B_fs stage la j (some (t - 3)) t X) (M.B_fs stage la j (some (t - 3)) t X')
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, ∀ {X X'}, K.df X' →
    AdvEqW WF.df X X' → AdvEq (M.B_cka_u tL par X) (M.B_cka_u tL par X')
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
      AdvEq (M.B_prng_u tL par t X) (M.B_prng_u tL par t X')
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ {X X'}, K.df X' →
      AdvEqW WF.df X X' →
        AdvEqW WF.fs (M.B_fs_u stage la j tL par t X) (M.B_fs_u stage la j tL par t X')

/-- Pure-DSL intermediate `AdvEqW` congruence bundle (`FsCongrW` + `Fig8CongrW` + `OuterDFCongrW` on
`M_dsl`, without `spkLeakRedU` since `.sess`/`.prfFam` are unrelaxed). -/
structure DslInterCongrW {Pt : Type} {ℓ : ℕ} (WF : WFits Pt ℓ) (K : Classes Pt ℓ) (qep q : ℕ)
    (M' : SessionMaps Pt ℓ) : Prop where
  fs : FsCongrW WF K (min (2 * q) (q + 2)) M'.fs
  fig8 : Fig8CongrW WF K (qep + 1) q M'.fig8
  outerDF : OuterDFCongrW WF K qep q M'

/-- Lift `SessCongrW WF K` automatically to `SessCongrW WF (relaxClassesWF WF K)` via symmetry and
transitivity of `AdvEqW`, `AdvEq`, and `PrgEq`. -/
theorem sessCongrW_relaxClassesWF {Pt : Type} {ℓ qep q : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ}
    {M : SessionMaps Pt ℓ} (h : SessCongrW WF K qep q M) :
    SessCongrW WF (relaxClassesWF WF K) qep q M where
  fs := {
    pubRed := fun {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fs.pubRed hK (hXY.trans hY)).trans (h.fs.pubRed hK hY).symm
    prgRedZero := fun j hj {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fs.prgRedZero j hj hK (hXY.trans hY)).trans (h.fs.prgRedZero j hj hK hY).symm
    multiRed := fun la {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fs.multiRed la hK (hXY.trans hY)).trans (h.fs.multiRed la hK hY).symm
    slotSaltRed := fun j hj {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fs.slotSaltRed j hj hK (hXY.trans hY)).trans (h.fs.slotSaltRed j hj hK hY).symm
    lSaltRed := fun {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fs.lSaltRed hK (hXY.trans hY)).trans (h.fs.lSaltRed hK hY).symm
    slotWireRed := fun j hj {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fs.slotWireRed j hj hK (hXY.trans hY)).trans (h.fs.slotWireRed j hj hK hY).symm
    lWireRed := fun {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fs.lWireRed hK (hXY.trans hY)).trans (h.fs.lWireRed hK hY).symm
    prgRedAuth := fun j hj {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fs.prgRedAuth j hj hK (hXY.trans hY)).trans (h.fs.prgRedAuth j hj hK hY).symm
    multiRedAuth := fun la {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fs.multiRedAuth la hK (hXY.trans hY)).trans (h.fs.multiRedAuth la hK hY).symm }
  fig8 := {
    challSim := fun {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.challSim hK (hXY.trans hY)).trans (h.fig8.challSim hK hY).symm
    privRedB := fun i hi {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.privRedB i hi hK (hXY.trans hY)).trans (h.fig8.privRedB i hi hK hY).symm
    redCKAAuth := fun tL htL {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.redCKAAuth tL htL hK (hXY.trans hY)).trans (h.fig8.redCKAAuth tL htL hK hY).symm
    redPRNGAuth := fun tL htL t ht {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.redPRNGAuth tL htL t ht hK (hXY.trans hY)).trans
        (h.fig8.redPRNGAuth tL htL t ht hK hY).symm
    redFSAuth := fun tL htL t ht j hj st la {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.redFSAuth tL htL t ht j hj st la hK (hXY.trans hY)).trans
        (h.fig8.redFSAuth tL htL t ht j hj st la hK hY).symm
    redCKAPriv := fun i hi tL htL {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.redCKAPriv i hi tL htL hK (hXY.trans hY)).trans
        (h.fig8.redCKAPriv i hi tL htL hK hY).symm
    redCKAPrivU := fun i hi tL htL {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.redCKAPrivU i hi tL htL hK (hXY.trans hY)).trans
        (h.fig8.redCKAPrivU i hi tL htL hK hY).symm
    redPRNGPriv := fun i hi tL htL {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.redPRNGPriv i hi tL htL hK (hXY.trans hY)).trans
        (h.fig8.redPRNGPriv i hi tL htL hK hY).symm
    redFSPriv := fun i hi {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.redFSPriv i hi hK (hXY.trans hY)).trans (h.fig8.redFSPriv i hi hK hY).symm
    redFSPrivCoin := fun i hi {_ _} ⟨_, hY, hK⟩ hXY =>
      (h.fig8.redFSPrivCoin i hi hK (hXY.trans hY)).trans (h.fig8.redFSPrivCoin i hi hK hY).symm }
  spkLeakRedU := h.spkLeakRedU
  challSimDF := fun {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.challSimDF hK (hXY.trans hY)).trans (h.challSimDF hK hY).symm
  B_cka2 := fun t ht {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.B_cka2 t ht hK (hXY.trans hY)).trans (h.B_cka2 t ht hK hY).symm
  B_prng2 := fun t ht {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.B_prng2 t ht hK (hXY.trans hY)).trans (h.B_prng2 t ht hK hY).symm
  B_fs2 := fun t ht j hj st la {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.B_fs2 t ht j hj st la hK (hXY.trans hY)).trans (h.B_fs2 t ht j hj st la hK hY).symm
  B_cka3 := fun t ht {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.B_cka3 t ht hK (hXY.trans hY)).trans (h.B_cka3 t ht hK hY).symm
  B_prng3 := fun t ht {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.B_prng3 t ht hK (hXY.trans hY)).trans (h.B_prng3 t ht hK hY).symm
  B_fs3 := fun t ht j hj st la {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.B_fs3 t ht j hj st la hK (hXY.trans hY)).trans (h.B_fs3 t ht j hj st la hK hY).symm
  B_cka_u := fun tL htL par {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.B_cka_u tL htL par hK (hXY.trans hY)).trans (h.B_cka_u tL htL par hK hY).symm
  B_prng_u := fun tL htL par t ht {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.B_prng_u tL htL par t ht hK (hXY.trans hY)).trans
      (h.B_prng_u tL htL par t ht hK hY).symm
  B_fs_u := fun tL htL par t ht j hj st la {_ _} ⟨_, hY, hK⟩ hXY =>
    (h.B_fs_u tL htL par t ht j hj st la hK (hXY.trans hY)).trans
      (h.B_fs_u tL htL par t ht j hj st la hK hY).symm

/-- Lift `SessAgreeW WF K` to `SessAgreeW WF (relaxClassesWF WF K)` via the 3-step triangle
`M.op X =_W M.op X' =_W M'.op X' =_W M'.op X`. -/
theorem sessAgreeW_relaxClassesWF {Pt : Type} {ℓ qep q : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ}
    {M M' : SessionMaps Pt ℓ}
    (hCgM : SessCongrW WF K qep q M)
    (hCgDsl : DslInterCongrW WF K qep q M')
    (hAg : SessAgreeW WF K qep q M M') :
    SessAgreeW WF (relaxClassesWF WF K) qep q M M' where
  fs := {
    pubRed := fun _ ⟨X', hX, hK⟩ =>
      (hCgM.fs.pubRed hK hX).trans ((hAg.fs.pubRed X' hK).trans (hCgDsl.fs.pubRed hK hX).symm)
    prgRedZero := fun j hj _ ⟨X', hX, hK⟩ =>
      (hCgM.fs.prgRedZero j hj hK hX).trans
        ((hAg.fs.prgRedZero j hj X' hK).trans (hCgDsl.fs.prgRedZero j hj hK hX).symm)
    multiRed := fun la _ ⟨X', hX, hK⟩ =>
      (hCgM.fs.multiRed la hK hX).trans
        ((hAg.fs.multiRed la X' hK).trans (hCgDsl.fs.multiRed la hK hX).symm)
    slotSaltRed := fun j hj _ ⟨X', hX, hK⟩ =>
      (hCgM.fs.slotSaltRed j hj hK hX).trans
        ((hAg.fs.slotSaltRed j hj X' hK).trans (hCgDsl.fs.slotSaltRed j hj hK hX).symm)
    lSaltRed := fun _ ⟨X', hX, hK⟩ =>
      (hCgM.fs.lSaltRed hK hX).trans ((hAg.fs.lSaltRed X' hK).trans (hCgDsl.fs.lSaltRed hK hX).symm)
    slotWireRed := fun j hj _ ⟨X', hX, hK⟩ =>
      (hCgM.fs.slotWireRed j hj hK hX).trans
        ((hAg.fs.slotWireRed j hj X' hK).trans (hCgDsl.fs.slotWireRed j hj hK hX).symm)
    lWireRed := fun _ ⟨X', hX, hK⟩ =>
      (hCgM.fs.lWireRed hK hX).trans ((hAg.fs.lWireRed X' hK).trans (hCgDsl.fs.lWireRed hK hX).symm)
    prgRedAuth := fun j hj _ ⟨X', hX, hK⟩ =>
      (hCgM.fs.prgRedAuth j hj hK hX).trans
        ((hAg.fs.prgRedAuth j hj X' hK).trans (hCgDsl.fs.prgRedAuth j hj hK hX).symm)
    multiRedAuth := fun la _ ⟨X', hX, hK⟩ =>
      (hCgM.fs.multiRedAuth la hK hX).trans
        ((hAg.fs.multiRedAuth la X' hK).trans (hCgDsl.fs.multiRedAuth la hK hX).symm) }
  fig8 := {
    challSim := fun _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.challSim hK hX).trans
        ((hAg.fig8.challSim X' hK).trans (hCgDsl.fig8.challSim hK hX).symm)
    privRedB := fun i hi _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.privRedB i hi hK hX).trans
        ((hAg.fig8.privRedB i hi X' hK).trans (hCgDsl.fig8.privRedB i hi hK hX).symm)
    redCKAAuth := fun tL htL _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.redCKAAuth tL htL hK hX).trans
        ((hAg.fig8.redCKAAuth tL htL X' hK).trans (hCgDsl.fig8.redCKAAuth tL htL hK hX).symm)
    redPRNGAuth := fun tL htL t ht _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.redPRNGAuth tL htL t ht hK hX).trans
        ((hAg.fig8.redPRNGAuth tL htL t ht X' hK).trans
          (hCgDsl.fig8.redPRNGAuth tL htL t ht hK hX).symm)
    redFSAuth := fun tL htL t ht j hj st la _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.redFSAuth tL htL t ht j hj st la hK hX).trans
        ((hAg.fig8.redFSAuth tL htL t ht j hj st la X' hK).trans
          (hCgDsl.fig8.redFSAuth tL htL t ht j hj st la hK hX).symm)
    redCKAPriv := fun i hi tL htL _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.redCKAPriv i hi tL htL hK hX).trans
        ((hAg.fig8.redCKAPriv i hi tL htL X' hK).trans
          (hCgDsl.fig8.redCKAPriv i hi tL htL hK hX).symm)
    redCKAPrivU := fun i hi tL htL _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.redCKAPrivU i hi tL htL hK hX).trans
        ((hAg.fig8.redCKAPrivU i hi tL htL X' hK).trans
          (hCgDsl.fig8.redCKAPrivU i hi tL htL hK hX).symm)
    redPRNGPriv := fun i hi tL htL _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.redPRNGPriv i hi tL htL hK hX).trans
        ((hAg.fig8.redPRNGPriv i hi tL htL X' hK).trans
          (hCgDsl.fig8.redPRNGPriv i hi tL htL hK hX).symm)
    redFSPriv := fun i hi _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.redFSPriv i hi hK hX).trans
        ((hAg.fig8.redFSPriv i hi X' hK).trans (hCgDsl.fig8.redFSPriv i hi hK hX).symm)
    redFSPrivCoin := fun i hi _ ⟨X', hX, hK⟩ =>
      (hCgM.fig8.redFSPrivCoin i hi hK hX).trans
        ((hAg.fig8.redFSPrivCoin i hi X' hK).trans (hCgDsl.fig8.redFSPrivCoin i hi hK hX).symm) }
  spkLeakRed := hAg.spkLeakRed
  spkLeakRedU := hAg.spkLeakRedU
  hop2PrgRedK := hAg.hop2PrgRedK
  hop2PrfRedK := hAg.hop2PrfRedK
  simFig8 := hAg.simFig8
  simDeliverForge := hAg.simDeliverForge
  epoch0Red := hAg.epoch0Red
  uniformStartRed := hAg.uniformStartRed
  challSimDF := fun _ ⟨X', hX, hK⟩ =>
    (hCgM.challSimDF hK hX).trans ((hAg.challSimDF X' hK).trans (hCgDsl.outerDF.challSimDF hK hX).symm)
  B_cka2 := fun t ht _ ⟨X', hX, hK⟩ =>
    (hCgM.B_cka2 t ht hK hX).trans ((hAg.B_cka2 t ht X' hK).trans (hCgDsl.outerDF.B_cka2 t ht hK hX).symm)
  B_prng2 := fun t ht _ ⟨X', hX, hK⟩ =>
    (hCgM.B_prng2 t ht hK hX).trans
      ((hAg.B_prng2 t ht X' hK).trans (hCgDsl.outerDF.B_prng2 t ht hK hX).symm)
  B_fs2 := fun t ht j hj st la _ ⟨X', hX, hK⟩ =>
    (hCgM.B_fs2 t ht j hj st la hK hX).trans
      ((hAg.B_fs2 t ht j hj st la X' hK).trans (hCgDsl.outerDF.B_fs2 t ht j hj st la hK hX).symm)
  B_cka3 := fun t ht _ ⟨X', hX, hK⟩ =>
    (hCgM.B_cka3 t ht hK hX).trans ((hAg.B_cka3 t ht X' hK).trans (hCgDsl.outerDF.B_cka3 t ht hK hX).symm)
  B_prng3 := fun t ht _ ⟨X', hX, hK⟩ =>
    (hCgM.B_prng3 t ht hK hX).trans
      ((hAg.B_prng3 t ht X' hK).trans (hCgDsl.outerDF.B_prng3 t ht hK hX).symm)
  B_fs3 := fun t ht j hj st la _ ⟨X', hX, hK⟩ =>
    (hCgM.B_fs3 t ht j hj st la hK hX).trans
      ((hAg.B_fs3 t ht j hj st la X' hK).trans (hCgDsl.outerDF.B_fs3 t ht j hj st la hK hX).symm)
  B_cka_u := fun tL htL par _ ⟨X', hX, hK⟩ =>
    (hCgM.B_cka_u tL htL par hK hX).trans
      ((hAg.B_cka_u tL htL par X' hK).trans (hCgDsl.outerDF.B_cka_u tL htL par hK hX).symm)
  B_prng_u := fun tL htL par t ht _ ⟨X', hX, hK⟩ =>
    (hCgM.B_prng_u tL htL par t ht hK hX).trans
      ((hAg.B_prng_u tL htL par t ht X' hK).trans
        (hCgDsl.outerDF.B_prng_u tL htL par t ht hK hX).symm)
  B_fs_u := fun tL htL par t ht j hj st la _ ⟨X', hX, hK⟩ =>
    (hCgM.B_fs_u tL htL par t ht j hj st la hK hX).trans
      ((hAg.B_fs_u tL htL par t ht j hj st la X' hK).trans
        (hCgDsl.outerDF.B_fs_u tL htL par t ht j hj st la hK hX).symm)

/-- Assemble `SessPres (relaxClassesWF WF (sessionClassesAbs Pt ℓ w n q))` on `dslMaps` from
`SessPresNatFitStrict8`, `SessPresQueryFit14`, `SessPresSimClamped`, and `DslInterCongrW`. -/
theorem sessPres_relaxClassesWF_clamped {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ} {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {WF : WFits Pt ℓ}
    (hWF_f8 : ∀ t y, WF.f8 t y → sharedWF_f8 Pt ℓ w n q t y)
    (hWF_df : ∀ t y, WF.df t y → sharedWF_df Pt ℓ w n q t y)
    (hCgDsl : DslInterCongrW WF (sessionClassesAbs Pt ℓ w n q) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)))
    (hN8 : SessPresNatFitStrict8 ℓ w n qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)))
    (hQF14 : SessPresQueryFit14 ℓ w n qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)))
    (hSim : SessPresSimClamped ℓ w n q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))) :
    SessPres (relaxClassesWF WF (sessionClassesAbs Pt ℓ w n q)) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)) := by
  let M' := dslMaps q
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
  have hQ := qbClasses_sessPres ℓ n C K idA idB Dh encPt encT decT qep q
  refine
    { fs := {
        pubRed := fun _ ⟨X', hX, hK⟩ =>
          ⟨M'.fs.pubRed X', hCgDsl.fs.pubRed hK hX,
            ⟨⟨hQ.fs.pubRed X' hK.1.1, by
              dsimp only [M', dslMaps, fsDslMaps]
              rw [v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q]
              exact fsPubRed_pres_natFit C encT (idsOf idA idB) (fsQ q) X' hK.1.2⟩,
             hQF14.pubRed X' hK⟩⟩
        multiRed := fun la _ ⟨X', hX, hK⟩ =>
          ⟨M'.fs.multiRed la X', hCgDsl.fs.multiRed la hK hX,
            ⟨⟨hQ.fs.multiRed la X' hK.1.1, hN8.multiRed la X' hK.1⟩,
             hQF14.multiRed la X' hK⟩⟩
        multiRedAuth := fun la _ ⟨X', hX, hK⟩ =>
          ⟨M'.fs.multiRedAuth la X', hCgDsl.fs.multiRedAuth la hK hX,
            ⟨⟨hQ.fs.multiRedAuth la X' hK.1.1, hN8.multiRedAuth la X' hK.1⟩,
             hQF14.multiRedAuth la X' hK⟩⟩
        slotSaltRed := fun j hj _ ⟨X', hX, hK⟩ =>
          ⟨M'.fs.slotSaltRed (slotToHybridHopIndex (fsQ q) j) X',
            hCgDsl.fs.slotSaltRed j hj hK hX,
            ⟨⟨hQ.fs.slotSaltRed j hj X' hK.1.1, by
              dsimp only [M', dslMaps, fsDslMaps]
              rw [v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q]
              exact fsSlotSaltRed_pres_natFit C encT (idsOf idA idB) (fsQ q)
                (slotToHybridHopIndex (fsQ q) j) X' hK.1.2⟩,
             hQF14.slotSaltRed j hj X' hK⟩⟩
        slotWireRed := fun j hj _ ⟨X', hX, hK⟩ =>
          ⟨M'.fs.slotWireRed (slotToHybridHopIndex (fsQ q) j) X',
            hCgDsl.fs.slotWireRed j hj hK hX,
            ⟨⟨hQ.fs.slotWireRed j hj X' hK.1.1, by
              dsimp only [M', dslMaps, fsDslMaps]
              rw [v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q]
              exact fsSlotWireRed_pres_natFit C encT (idsOf idA idB) (fsQ q)
                (slotToHybridHopIndex (fsQ q) j) X' hK.1.2⟩,
             hQF14.slotWireRed j hj X' hK⟩⟩ }
      fig8 := {
        challSim := fun _ ⟨X', hX, hK⟩ =>
          ⟨M'.fig8.challSim X', hCgDsl.fig8.challSim hK hX,
            ⟨⟨hQ.fig8.challSim X' hK.1.1,
              fig8ChallSim_pres_natFit C K idA idB Dh encPt encT decT 0 qep q X' hK.1.1 hK.1.2⟩,
             hQF14.challSim X' hK⟩⟩
        privRedB := fun i hi _ ⟨X', hX, hK⟩ =>
          ⟨M'.fig8.privRedB i X', hCgDsl.fig8.privRedB i hi hK hX,
            ⟨⟨hQ.fig8.privRedB i hi X' hK.1.1,
              fig8PrivRedB_pres_natFit C K idA idB Dh encPt encT decT 0 qep q i X' hK.1.1 hK.1.2⟩,
             hQF14.privRedB i hi X' hK⟩⟩
        redFSAuth := fun tL htL t ht j hj st la _ ⟨X', hX, hK⟩ =>
          ⟨M'.fig8.redFSAuth st la j tL t X',
            hCgDsl.fig8.redFSAuth tL htL t ht j hj st la hK hX,
            ⟨⟨hQ.fig8.redFSAuth tL htL t ht j hj st la X' hK.1.1,
              hN8.redFSAuth tL htL t ht j hj st la X' hK.1⟩,
             hQF14.redFSAuth tL htL t ht j hj st la X' hK⟩⟩
        redFSPriv := fun i hi _ ⟨X', hX, hK⟩ =>
          ⟨M'.fig8.redFSPriv i X', hCgDsl.fig8.redFSPriv i hi hK hX,
            ⟨⟨hQ.fig8.redFSPriv i hi X' hK.1.1, hN8.redFSPriv i hi X' hK.1⟩,
             hQF14.redFSPriv i hi X' hK⟩⟩
        redFSPrivCoin := fun i hi _ ⟨X', hX, hK⟩ =>
          ⟨M'.fig8.redFSPrivCoin i X', hCgDsl.fig8.redFSPrivCoin i hi hK hX,
            ⟨⟨hQ.fig8.redFSPrivCoin i hi X' hK.1.1, hN8.redFSPrivCoin i hi X' hK.1⟩,
             hQF14.redFSPrivCoin i hi X' hK⟩⟩ }
      spkLeakRed := fun X hK => ⟨⟨hQ.spkLeakRed X hK.1.1, trivial⟩, trivial⟩
      simFig8 := fun X hK =>
        let hCl := hSim.simFig8 WF.f8 hWF_f8 X hK
        ⟨clampAnsWF WF.f8 (M'.simFig8 X), advEqW_clampAnsWF WF.f8 (M'.simFig8 X),
          ⟨⟨isQueryBoundP_clampAnsWF WF.f8 (fun _ h => by cases h)
              (hQ.simFig8 X hK.1.1 : IsQueryBoundP _ _ _), hCl.1⟩, hCl.2⟩⟩
      simDeliverForge := fun X hK =>
        let hCl := hSim.simDeliverForge WF.df hWF_df X hK
        ⟨clampAnsWF WF.df (M'.simDeliverForge X), advEqW_clampAnsWF WF.df (M'.simDeliverForge X),
          ⟨⟨isQueryBoundP_clampAnsWF WF.df (fun _ h => by cases h)
              (hQ.simDeliverForge X hK.1.1), hCl.1⟩, hCl.2⟩⟩
      challSimDF := fun _ ⟨X', hX, hK⟩ =>
        ⟨M'.challSimDF X', hCgDsl.outerDF.challSimDF hK hX,
          ⟨⟨hQ.challSimDF X' hK.1.1,
            outerChallSimDF_pres_natFit C K idA idB Dh encPt encT decT 0 qep q X' hK.1.1 hK.1.2⟩,
           hQF14.challSimDF X' hK⟩⟩
      B_fs2 := fun t ht j hj st la _ ⟨X', hX, hK⟩ =>
        ⟨M'.B_fs st la j (some (t - 2)) t X',
          hCgDsl.outerDF.B_fs2 t ht j hj st la hK hX,
          ⟨⟨hQ.B_fs2 t ht j hj st la X' hK.1.1, hN8.B_fs2 t ht j hj st la X' hK.1⟩,
           hQF14.B_fs2 t ht j hj st la X' hK⟩⟩
      B_fs3 := fun t ht j hj st la _ ⟨X', hX, hK⟩ =>
        ⟨M'.B_fs st la j (some (t - 3)) t X',
          hCgDsl.outerDF.B_fs3 t ht j hj st la hK hX,
          ⟨⟨hQ.B_fs3 t ht j hj st la X' hK.1.1, hN8.B_fs3 t ht j hj st la X' hK.1⟩,
           hQF14.B_fs3 t ht j hj st la X' hK⟩⟩
      B_fs_u := fun tL htL par t ht j hj st la _ ⟨X', hX, hK⟩ =>
        ⟨M'.B_fs_u st la j tL par t X',
          hCgDsl.outerDF.B_fs_u tL htL par t ht j hj st la hK hX,
          ⟨⟨hQ.B_fs_u tL htL par t ht j hj st la X' hK.1.1,
            hN8.B_fs_u tL htL par t ht j hj st la X' hK.1⟩,
           hQF14.B_fs_u tL htL par t ht j hj st la X' hK⟩⟩ }

/-- **Abstract no-`.ok` Session word-RAM link bundle (`SessionRAMLinkWAbs`):**
drops the dead/false uniform-`n` `.ok` (`SessionRAMRedsOK`) obligation and threads `ℓ < 10 ^ 6`,
`2 * (q + 1) + 25002 < 2 ^ 32`, and `RAMWidthOK` into `wire`, `congr`, `agree`, and `pres` (shared
across Bridge 2 `SessionSecureAbstract`, Bridge 3 `ModelSecureAbstract`, and Bridge 4 `Cli`). -/
structure SessionRAMLinkWAbs {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ w n : ℕ)
    (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (D : SessionRAMFamily Pt)
    (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ) : Prop where
  wire : ∀ (C : Crypto) (qep q : ℕ), ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    ∀ t y, wireGameFit (lWire C protoSignalCodec ℓ) t y → (WF C qep q).wire t y
  congr : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessCongrW (WF C qep q) (Kc C qep q) qep q
        ((D C K idA idB Dh encPt encT decT 0 qep q).toMaps (Pt := Pt) (ℓ := ℓ)
          ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep)
  agree : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    Function.Injective encT →
    ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessAgreeW (WF C qep q) (Kc C qep q) qep q
        ((D C K idA idB Dh encPt encT decT 0 qep q).toMaps (Pt := Pt) (ℓ := ℓ)
          ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep)
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
          qep q))
  pres : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
    SessPres (Kc C qep q) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  refuse : ∀ (C : Crypto) (qep q : ℕ) X, (Kc C qep q).sess X → (Kc C qep q).sess (refuseCorrB0 X)
  adv : ∀ (C : Crypto) (qep q : ℕ) (X : SessAdv ℓ),
    MakesAtMostQueries X q → AllGameQueriesFit n X → (Kc C qep q).sess X

/-- **Concrete `compileSessionFamily` holes for `SessionRAMLinkWAbs` (`w = 64` & unbounded `n` safe):**
omits `boundHoles`, operates on strict `sessionClassesAbs` for all per-slice compiler/congruence
holes, and uses `clampAnsWF` + `relaxClassesWF` for `simFig8` and `simDeliverForge`. -/
structure SessionLinkHolesAbs {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  PF : SessionFamilyParams ℓ Pt w (pos_of_ramWordWindow hWin)
  WF : Crypto → ℕ → ℕ → WFits Pt ℓ
  WF_f8_sub : ∀ C qep q t y, (WF C qep q).f8 t y → sharedWF_f8 Pt ℓ w n q t y
  WF_df_sub : ∀ C qep q t y, (WF C qep q).df t y → sharedWF_df Pt ℓ w n q t y
  wireFit : ∀ C qep q, ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    ∀ t y, wireGameFit (lWire C protoSignalCodec ℓ) t y → (WF C qep q).wire t y
  congrW : ∀ C K idA idB Dh encPt encT decT qep q,
    ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessCongrW (WF C qep q) (sessionClassesAbs Pt ℓ w n q) qep q
        ((compileSessionReds (pos_of_ramWordWindow hWin) C K idA idB Dh encPt encT decT 0 qep q
          (PF C K idA idB Dh encPt encT decT 0 qep q)).toMaps
          (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q qep)
  congrW_dsl : ∀ C K idA idB Dh encPt encT decT qep q,
    ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      DslInterCongrW (WF C qep q) (sessionClassesAbs Pt ℓ w n q) qep q
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  simHoles : ∀ C K idA idB Dh encPt encT decT qep q,
    ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessionSimHoles (pos_of_ramWordWindow hWin) (WF C qep q) C K idA idB Dh encPt encT decT qep q
        (sessionClassesAbs Pt ℓ w n q) (PF C K idA idB Dh encPt encT decT 0 qep q)
  natFitPres8 : ∀ C K idA idB Dh encPt encT decT qep q,
    ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessPresNatFitStrict8 ℓ w n qep q
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  queryFitPres14 : ∀ C K idA idB Dh encPt encT decT qep q,
    ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessPresQueryFit14 ℓ w n qep q
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  simClampedPres : ∀ C K idA idB Dh encPt encT decT qep q,
    ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessPresSimClamped ℓ w n q
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))

/-- **Slice 1 (`SC4`): `Spk` + `OuterCoin` (6 reductions).**
Touches zero `WF` fields; `SessCongrW.spkLeakRedU` is discharged automatically via
`ToMapsCongr.sessCongr_of_toMaps`. -/
structure SpkOuterCoinSlice {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  spk : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → SpkRedParams ℓ Pt C K Dh encPt encT decT lam
  outerCoin : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam
  sim_spk : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        SpkSimHoles (pos_of_ramWordWindow hWin) q
          (sessionClassesAbs Pt ℓ w n q).sess (sessionClassesAbs Pt ℓ w n q).prfFam
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).spk
          (spk C K idA idB Dh encPt encT decT 0 qep q)
  sim_outerCoin : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        OuterCoinSimHoles (pos_of_ramWordWindow hWin) q
          (sessionClassesAbs Pt ℓ w n q).sess
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
          (outerCoin C K idA idB Dh encPt encT decT 0 qep q)

/-- **Slice 2 (`SC2`): `Fs` (9 reductions: 5 1-stage + 4 2-stage).**
Owns internal `WF_pub` and `WF_slot` and produces `sharedWF_fs` at `WF.wire := wireGameFit lWire`. -/
structure FsSlice {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  fs : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → FsCompileCodeR ℓ Pt C encT w (pos_of_ramWordWindow hWin)
  WF_pub : Crypto → ℕ → ℕ → ∀ t : (FsPubG Pt ℓ).Domain, (FsPubG Pt ℓ).Range t → Prop
  WF_slot : Crypto → ℕ → ℕ → ∀ t : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range t → Prop
  sim_fs : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
      (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
      C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf : WFits Pt ℓ :=
          { f8 := WF_f8
            df := WF_df
            fs := sharedWF_fs Pt ℓ w n q
            pub := WF_pub C qep q
            slot := WF_slot C qep q
            wire := wireGameFit (lWire C protoSignalCodec ℓ) }
        FsInstSimRW (idOf := idsOf idA idB)
          (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
          wf w (pos_of_ramWordWindow hWin) (fsQ q)
          (fs C K idA idB Dh encPt encT decT 0 qep q)
          (sessionClassesAbs Pt ℓ w n q).fs
          (sessionClassesAbs Pt ℓ w n q).pub
          (sessionClassesAbs Pt ℓ w n q).slot
  congr_fs : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
      (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
      C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf : WFits Pt ℓ :=
          { f8 := WF_f8
            df := WF_df
            fs := sharedWF_fs Pt ℓ w n q
            pub := WF_pub C qep q
            slot := WF_slot C qep q
            wire := wireGameFit (lWire C protoSignalCodec ℓ) }
        let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
        FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2))
          ((compileFsRAMRedsR ℓ Pt C encT w (pos_of_ramWordWindow hWin)
            (fs C K idA idB Dh encPt encT decT 0 qep q) R.fs).toMaps
            (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w (fsQ q) (qep + 1)) ∧
        FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2))
          (dslMaps q R).fs

/-- **Slice 3 (`SC3`): `Fig8` (10 reductions).**
Uses `sharedWF_f8` and `sharedWF_fs` (independent of `WF.df`, `WF.pub`, `WF.slot`, `WF.wire`). -/
structure Fig8Slice {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  fig8 : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → Fig8RedParams ℓ Pt C K Dh encPt encT decT lam
  sim_fig8 : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (wf : Crypto → ℕ → ℕ → WFits Pt ℓ),
      (∀ C qep q, (wf C qep q).f8 = sharedWF_f8 Pt ℓ w n q ∧
        (wf C qep q).fs = sharedWF_fs Pt ℓ w n q) →
      ∀ C K idA idB Dh encPt encT decT qep q,
        ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
        RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
          let _ := hWin
          Fig8UnliftSimHoles (wf C qep q) w q (qep + 1) (sessionClassesAbs Pt ℓ w n q).f8
            (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).fig8
            (fig8 C K idA idB Dh encPt encT decT 0 qep q)
  congr_fig8 : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (wf : Crypto → ℕ → ℕ → WFits Pt ℓ),
      (∀ C qep q, (wf C qep q).f8 = sharedWF_f8 Pt ℓ w n q ∧
        (wf C qep q).fs = sharedWF_fs Pt ℓ w n q) →
      ∀ C K idA idB Dh encPt encT decT qep q,
        ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
        RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
          let _ := hWin
          let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
          Fig8CongrW (wf C qep q) (sessionClassesAbs Pt ℓ w n q) (qep + 1) q
            ((compileFig8Reds w R.fig8 (fig8 C K idA idB Dh encPt encT decT 0 qep q)).toMaps
              (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q (qep + 1)) ∧
          Fig8CongrW (wf C qep q) (sessionClassesAbs Pt ℓ w n q) (qep + 1) q
            (dslMaps q R).fig8

/-- **Slice 4 (`AR`): `OuterDF` (`simFig8`, `simDeliverForge`, `challSimDF`, `B_*` — 9 families).**
Owns internal `WF_df` (e.g. `sharedWF_df`) and consumes `sharedWF_f8` and `sharedWF_fs`. -/
structure OuterDFSlice {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  outerDF : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam
  WF_df : Crypto → ℕ → ℕ → ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop
  WF_df_sub : ∀ C qep q t y, WF_df C qep q t y → sharedWF_df Pt ℓ w n q t y
  sim_outerDF : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (wf : Crypto → ℕ → ℕ → WFits Pt ℓ),
      (∀ C qep q, (wf C qep q).f8 = sharedWF_f8 Pt ℓ w n q ∧
        (wf C qep q).df = WF_df C qep q ∧
        (wf C qep q).fs = sharedWF_fs Pt ℓ w n q) →
      ∀ C K idA idB Dh encPt encT decT qep q,
        ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
        RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
          let _ := hWin
          OuterDFUnliftSimHoles (wf C qep q) w qep q
            (sessionClassesAbs Pt ℓ w n q).sess (sessionClassesAbs Pt ℓ w n q).df
            (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
            (outerDF C K idA idB Dh encPt encT decT 0 qep q)
  congr_outerDF : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (wf : Crypto → ℕ → ℕ → WFits Pt ℓ) (PF : SessionFamilyParams ℓ Pt w (pos_of_ramWordWindow hWin)),
      (∀ C K idA idB Dh encPt encT decT lam qep q,
        (PF C K idA idB Dh encPt encT decT lam qep q).outerDF =
          outerDF C K idA idB Dh encPt encT decT lam qep q) →
      (∀ C qep q, (wf C qep q).df = WF_df C qep q ∧
        (wf C qep q).fs = sharedWF_fs Pt ℓ w n q) →
      ∀ C K idA idB Dh encPt encT decT qep q,
        ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
        RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
          OuterDFCongrW (wf C qep q) (sessionClassesAbs Pt ℓ w n q) qep q
            ((compileSessionReds (pos_of_ramWordWindow hWin) C K idA idB Dh encPt encT decT 0 qep q
              (PF C K idA idB Dh encPt encT decT 0 qep q)).toMaps
              (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q qep) ∧
          OuterDFCongrW (wf C qep q) (sessionClassesAbs Pt ℓ w n q) qep q
            (dslMaps q
              (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))

end Computational.Proofs.WordRAM.Session.LinkSlices
